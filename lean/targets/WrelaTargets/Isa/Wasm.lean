/-
  WrelaTargets.Isa.Wasm: Tier 0B formal model of the `wasm_int` WebAssembly
  integer-only subset.

  Includes:
  1. Strict canonical binary decoder (`decodeModule`) & encoder (`encodeModule`)
     with canonical LEB128 (rejecting overlong encodings, non-canonical sign bits,
     trailing bytes, out-of-order/unsupported sections, floats, SIMD, atomics,
     `memory.grow`, tables, `call_indirect`, imports, start section, shared memory).
  2. Full `wasm_int` instruction set (102 instructions across control, locals,
     scalar loads/stores, `memory.size`, i32/i64 arithmetic, comparisons, bitops,
     shifts/rotates, and conversions/sign-extensions).
  3. Complete Wasm stack & control validator (`validateModule`) with polymorphic
     unreachable stack typing, alignment bounds, label/local/func/memory/export
     checks, and bounded memory/local/call-stack limits.
  4. Single authoritative small-step execution semantics (`stepWasmObs` /
     `execModuleObs`) with versioned cost model (`WasmCostVec`) and derived
     observation trace (`WasmObsEvent`), plus observation-erased `execModule`.
  5. Proved encoding/validation, determinism, fuel-monotonicity, trap/edge-case,
     observation-erasure, and cost-monotonicity/additivity laws.
-/

namespace WrelaTargets.Isa.Wasm

/-! ## 1. Profile Constants, Types, Cost Model & Observation Model -/

/-- WebAssembly linear memory page size in bytes (64 KiB). -/
def WASM_PAGE_SIZE : Nat := 65536

/-- Maximum permitted linear memory pages in `wasm_int` (64 MiB = 1024 pages). -/
def MAX_WASM_PAGES : Nat := 1024

/-- Maximum call-stack depth enforced by `wasm_int`. -/
def MAX_CALL_DEPTH : Nat := 256

/-- Maximum locals per function (parameters + declared locals). -/
def MAX_LOCALS : Nat := 4096

/-- Version identifier for the `wasm_int` cost model. -/
def WASM_COST_MODEL_VERSION : Nat := 1

/-- Version identifier for the `wasm_int` observation model. -/
def WASM_OBS_MODEL_VERSION : Nat := 1

/-- `wasm_int` value types: strictly 32-bit and 64-bit integers. -/
inductive ValType where
  | i32
  | i64
  deriving DecidableEq, BEq, Repr

/-- Runtime values in `wasm_int`. -/
inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  deriving DecidableEq, BEq, Repr

def Val.typeOf : Val → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64

def Val.default : ValType → Val
  | .i32 => .i32 0#32
  | .i64 => .i64 0#64

/-- Structured block result type in `wasm_int` (0 or 1 integer result). -/
inductive BlockType where
  | empty
  | val (t : ValType)
  deriving DecidableEq, BEq, Repr

def BlockType.resultTypes : BlockType → List ValType
  | .empty => []
  | .val t => [t]

def BlockType.arity : BlockType → Nat
  | .empty => 0
  | .val _ => 1

/-- Function signature `(params) -> (results)`. -/
structure FuncType where
  params  : List ValType
  results : List ValType
  deriving DecidableEq, BEq, Repr

/-- Memory immediate: `align` is log2(alignment), `offset` is static byte offset. -/
structure MemArg where
  align  : Nat
  offset : Nat
  deriving DecidableEq, BEq, Repr

/-- Non-shared bounded memory limits (`minPages <= maxPages <= MAX_WASM_PAGES`). -/
structure MemLimits where
  minPages : Nat
  maxPages : Nat
  deriving DecidableEq, BEq, Repr

/-- Export target descriptor (only functions and memory 0 in `wasm_int`). -/
inductive ExportDesc where
  | func (idx : Nat)
  | mem  (idx : Nat)
  deriving DecidableEq, BEq, Repr

def ExportDesc.index : ExportDesc → Nat
  | .func i => i
  | .mem  i => i

/-- Named module export. -/
structure Export where
  name : String
  desc : ExportDesc
  deriving DecidableEq, BEq, Repr

/-- Run-length encoded local variable declaration `(count, valtype)`. -/
structure LocalDecl where
  count : Nat
  ty    : ValType
  deriving DecidableEq, BEq, Repr

/-- Complete `wasm_int` instruction AST (102 instructions). -/
inductive Instr where
  -- Control (11)
  | unreachable
  | nop
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | if_ (bt : BlockType) (thenBody : List Instr) (elseBody : Option (List Instr))
  | br (label : Nat)
  | br_if (label : Nat)
  | return_
  | call (funcIdx : Nat)
  | drop
  | select
  -- Locals (3)
  | local_get (idx : Nat)
  | local_set (idx : Nat)
  | local_tee (idx : Nat)
  -- Memory (20)
  | i32_load (m : MemArg)
  | i64_load (m : MemArg)
  | i32_load8_s (m : MemArg)
  | i32_load8_u (m : MemArg)
  | i32_load16_s (m : MemArg)
  | i32_load16_u (m : MemArg)
  | i64_load8_s (m : MemArg)
  | i64_load8_u (m : MemArg)
  | i64_load16_s (m : MemArg)
  | i64_load16_u (m : MemArg)
  | i64_load32_s (m : MemArg)
  | i64_load32_u (m : MemArg)
  | i32_store (m : MemArg)
  | i64_store (m : MemArg)
  | i32_store8 (m : MemArg)
  | i32_store16 (m : MemArg)
  | i64_store8 (m : MemArg)
  | i64_store16 (m : MemArg)
  | i64_store32 (m : MemArg)
  | memory_size
  -- Constants (2)
  | i32_const (v : BitVec 32)
  | i64_const (v : BitVec 64)
  -- i32 comparisons (11)
  | i32_eqz
  | i32_eq
  | i32_ne
  | i32_lt_s
  | i32_lt_u
  | i32_gt_s
  | i32_gt_u
  | i32_le_s
  | i32_le_u
  | i32_ge_s
  | i32_ge_u
  -- i64 comparisons (11)
  | i64_eqz
  | i64_eq
  | i64_ne
  | i64_lt_s
  | i64_lt_u
  | i64_gt_s
  | i64_gt_u
  | i64_le_s
  | i64_le_u
  | i64_ge_s
  | i64_ge_u
  -- i32 arithmetic & bitops (18)
  | i32_clz
  | i32_ctz
  | i32_popcnt
  | i32_add
  | i32_sub
  | i32_mul
  | i32_div_s
  | i32_div_u
  | i32_rem_s
  | i32_rem_u
  | i32_and
  | i32_or
  | i32_xor
  | i32_shl
  | i32_shr_s
  | i32_shr_u
  | i32_rotl
  | i32_rotr
  -- i64 arithmetic & bitops (18)
  | i64_clz
  | i64_ctz
  | i64_popcnt
  | i64_add
  | i64_sub
  | i64_mul
  | i64_div_s
  | i64_div_u
  | i64_rem_s
  | i64_rem_u
  | i64_and
  | i64_or
  | i64_xor
  | i64_shl
  | i64_shr_s
  | i64_shr_u
  | i64_rotl
  | i64_rotr
  -- Conversions & sign-extensions (8)
  | i32_wrap_i64
  | i64_extend_i32_s
  | i64_extend_i32_u
  | i32_extend8_s
  | i32_extend16_s
  | i64_extend8_s
  | i64_extend16_s
  | i64_extend32_s
  deriving BEq, Repr

/-- Function code body: declared locals plus instruction sequence. -/
structure FuncBody where
  locals : List LocalDecl
  body   : List Instr
  deriving BEq, Repr

/-- `wasm_int` module AST (strictly import-free, table-free, global-free, start-free, data-free). -/
structure WasmModule where
  types   : List FuncType
  funcs   : List Nat
  memory  : Option MemLimits
  exports : List Export
  codes   : List FuncBody
  deriving BEq, Repr

/-- Versioned Wasm resource cost vector (distinct from RV64 instruction counts). -/
structure WasmCostVec where
  alu    : Nat := 0
  mem    : Nat := 0
  branch : Nat := 0
  mulDiv : Nat := 0
  call   : Nat := 0
  deriving DecidableEq, BEq, Repr

def WasmCostVec.zero : WasmCostVec := {}

def WasmCostVec.add (a b : WasmCostVec) : WasmCostVec :=
  { alu    := a.alu + b.alu
    mem    := a.mem + b.mem
    branch := a.branch + b.branch
    mulDiv := a.mulDiv + b.mulDiv
    call   := a.call + b.call }

def WasmCostVec.total (c : WasmCostVec) : Nat :=
  c.alu + c.mem + c.branch + c.mulDiv + c.call

def WasmCostVec.le (a b : WasmCostVec) : Prop :=
  a.alu ≤ b.alu ∧ a.mem ≤ b.mem ∧ a.branch ≤ b.branch ∧
  a.mulDiv ≤ b.mulDiv ∧ a.call ≤ b.call

/-- Runtime trap classification in `wasm_int`. -/
inductive TrapKind where
  | unreachable
  | intDivByZero
  | intOverflow
  | memOutOfBounds
  | callStackExhausted
  | invalidState
  deriving DecidableEq, BEq, Repr

/-- Wasm-level observation events emitted by the authoritative execution semantics. -/
inductive WasmObsEvent where
  | branch (taken : Bool)
  | br (depth : Nat)
  | call (funcIdx : Nat)
  | ret
  | memLoad (ea : Nat) (width : Nat)
  | memStore (ea : Nat) (width : Nat)
  | divRem32 (isSigned : Bool) (isRem : Bool) (lhs rhs : BitVec 32)
  | divRem64 (isSigned : Bool) (isRem : Bool) (lhs rhs : BitVec 64)
  | trap (kind : TrapKind)
  | halt (cost : WasmCostVec)
  deriving DecidableEq, BEq, Repr

/-- Decoder errors with explicit rejection categories for `wasm_int`. -/
inductive DecodeErr where
  | badMagic
  | badVersion
  | truncated
  | trailingBytes
  | overlongLeb
  | nonCanonicalLeb
  | lebOverflow
  | outOfOrderSection (id : UInt8)
  | forbiddenImportSection
  | forbiddenTableSection
  | forbiddenGlobalSection
  | forbiddenStartSection
  | forbiddenElemSection
  | forbiddenDataSection
  | unsupportedSection (id : UInt8)
  | sectionSizeMismatch
  | bodySizeMismatch
  | invalidFuncTypeTag (b : UInt8)
  | invalidValType (b : UInt8)
  | invalidBlockType (b : UInt8)
  | invalidExportKind (b : UInt8)
  | invalidLimitsFlags (b : UInt8)
  | sharedMemoryForbidden
  | unboundedMemoryForbidden
  | memory64Forbidden
  | multiMemoryForbidden
  | invalidMemIdx (b : UInt8)
  | floatForbidden (op : UInt8)
  | simdForbidden
  | atomicsForbidden
  | memoryGrowForbidden
  | callIndirectForbidden
  | unsupportedOpcode (op : UInt8)
  | unexpectedElse
  | unterminatedBlock
  | invalidUtf8
  deriving DecidableEq, BEq, Repr

/-- Static validator errors. -/
inductive ValidateErr where
  | funcCodeCountMismatch
  | invalidTypeIdx (idx : Nat)
  | invalidFuncIdx (idx : Nat)
  | invalidMemIdx (idx : Nat)
  | noMemory
  | memoryMinExceedsMax (minP maxP : Nat)
  | memoryExceedsLimit (maxP : Nat)
  | duplicateExport (name : String)
  | tooManyLocals (count : Nat)
  | invalidLocalIdx (idx : Nat)
  | invalidLabel (depth : Nat)
  | badAlignment (align naturalAlign : Nat)
  | stackUnderflow
  | stackHeightMismatch (expected actual : Nat)
  | typeMismatch (expected actual : ValType)
  | ifWithoutElseHasResult
  | internalCtrlUnderflow
  deriving DecidableEq, BEq, Repr

/-! ## 2. Canonical LEB128 Encoding & Decoding -/

/-- Canonical unsigned 32-bit LEB128 encoder (1 to 5 bytes for `n < 2^32`). -/
def encodeU32LebGo (fuel : Nat) (n : Nat) : List UInt8 :=
  match fuel with
  | 0 => [UInt8.ofNat (n % 128)]
  | fuel' + 1 =>
    if n < 128 then
      [UInt8.ofNat n]
    else
      UInt8.ofNat ((n % 128) + 128) :: encodeU32LebGo fuel' (n / 128)

def encodeU32Leb (n : Nat) : List UInt8 :=
  encodeU32LebGo 4 n

/-- Strict canonical unsigned 32-bit LEB128 decoder:
    rejects overlong encodings (trailing `0x00` for step > 0), >5 bytes, and upper-bit overflow. -/
def decodeU32LebAux (step : Nat) (acc : Nat) (bs : List UInt8) :
    Except DecodeErr (Nat × List UInt8) :=
  match bs with
  | [] => .error .truncated
  | b :: rest =>
    let bn := b.toNat
    if step ≥ 4 then
      if bn ≥ 128 then
        .error .lebOverflow
      else if bn == 0 then
        .error .overlongLeb
      else if bn ≥ 16 then
        .error .nonCanonicalLeb
      else
        .ok (acc + bn * (2 ^ 28), rest)
    else
      if bn < 128 then
        if step > 0 && bn == 0 then
          .error .overlongLeb
        else
          .ok (acc + bn * (2 ^ (7 * step)), rest)
      else
        decodeU32LebAux (step + 1) (acc + (bn - 128) * (2 ^ (7 * step))) rest
termination_by 5 - step

def decodeU32Leb (bs : List UInt8) : Except DecodeErr (Nat × List UInt8) :=
  decodeU32LebAux 0 0 bs

/-- Canonical signed LEB128 encoder using exact Euclidean division by 128. -/
def encodeSignedLebGo (fuel : Nat) (val : Int) : List UInt8 :=
  let b := (val.emod 128).toNat
  let q := val.ediv 128
  match fuel with
  | 0 => [UInt8.ofNat b]
  | fuel' + 1 =>
    if (q == 0 && b < 64) || (q == -1 && b ≥ 64) then
      [UInt8.ofNat b]
    else
      UInt8.ofNat (b + 128) :: encodeSignedLebGo fuel' q

def encodeI32Leb (v : BitVec 32) : List UInt8 :=
  encodeSignedLebGo 4 v.toInt

def encodeI64Leb (v : BitVec 64) : List UInt8 :=
  encodeSignedLebGo 9 v.toInt

/-- Strict canonical signed 32-bit LEB128 decoder (1 to 5 bytes). -/
def decodeI32LebAux (step : Nat) (acc : Int) (prevSign : Bool) (bs : List UInt8) :
    Except DecodeErr (BitVec 32 × List UInt8) :=
  match bs with
  | [] => .error .truncated
  | b :: rest =>
    let bn := b.toNat
    let shiftPow : Int := Int.ofNat (2 ^ (7 * step))
    if step ≥ 4 then
      if bn ≥ 128 then
        .error .lebOverflow
      else if (bn == 0 && !prevSign) || (bn == 127 && prevSign) then
        .error .overlongLeb
      else if bn < 8 then
        .ok (BitVec.ofInt 32 (acc + Int.ofNat bn * shiftPow), rest)
      else if bn ≥ 120 then
        .ok (BitVec.ofInt 32 (acc + (Int.ofNat bn - 128) * shiftPow), rest)
      else
        .error .nonCanonicalLeb
    else
      if bn < 128 then
        if step > 0 && ((bn == 0 && !prevSign) || (bn == 127 && prevSign)) then
          .error .overlongLeb
        else
          let contrib : Int := if bn < 64 then Int.ofNat bn else Int.ofNat bn - 128
          .ok (BitVec.ofInt 32 (acc + contrib * shiftPow), rest)
      else
        let low := bn - 128
        decodeI32LebAux (step + 1) (acc + Int.ofNat low * shiftPow) (low ≥ 64) rest
termination_by 5 - step

def decodeI32Leb (bs : List UInt8) : Except DecodeErr (BitVec 32 × List UInt8) :=
  decodeI32LebAux 0 0 false bs

/-- Strict canonical signed 64-bit LEB128 decoder (1 to 10 bytes). -/
def decodeI64LebAux (step : Nat) (acc : Int) (prevSign : Bool) (bs : List UInt8) :
    Except DecodeErr (BitVec 64 × List UInt8) :=
  match bs with
  | [] => .error .truncated
  | b :: rest =>
    let bn := b.toNat
    let shiftPow : Int := Int.ofNat (2 ^ (7 * step))
    if step ≥ 9 then
      if bn ≥ 128 then
        .error .lebOverflow
      else if (bn == 0 && !prevSign) || (bn == 127 && prevSign) then
        .error .overlongLeb
      else if bn == 0 then
        .ok (BitVec.ofInt 64 acc, rest)
      else if bn == 127 then
        .ok (BitVec.ofInt 64 (acc - shiftPow), rest)
      else
        .error .nonCanonicalLeb
    else
      if bn < 128 then
        if step > 0 && ((bn == 0 && !prevSign) || (bn == 127 && prevSign)) then
          .error .overlongLeb
        else
          let contrib : Int := if bn < 64 then Int.ofNat bn else Int.ofNat bn - 128
          .ok (BitVec.ofInt 64 (acc + contrib * shiftPow), rest)
      else
        let low := bn - 128
        decodeI64LebAux (step + 1) (acc + Int.ofNat low * shiftPow) (low ≥ 64) rest
termination_by 10 - step

def decodeI64Leb (bs : List UInt8) : Except DecodeErr (BitVec 64 × List UInt8) :=
  decodeI64LebAux 0 0 false bs

/-! ## 3. Canonical Binary Encoder (`encodeModule`) -/

def WASM_MAGIC : List UInt8 := [0x00, 0x61, 0x73, 0x6D]
def WASM_VERSION : List UInt8 := [0x01, 0x00, 0x00, 0x00]

def encodeValType : ValType → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E

def encodeBlockType : BlockType → UInt8
  | .empty => 0x40
  | .val t => encodeValType t

def encodeMemArg (m : MemArg) : List UInt8 :=
  encodeU32Leb m.align ++ encodeU32Leb m.offset

def encodeName (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList
  encodeU32Leb bs.length ++ bs

def encodeVec {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeU32Leb xs.length ++ xs.flatMap enc

def encodeFuncType (ft : FuncType) : List UInt8 :=
  [0x60] ++ encodeVec (fun t => [encodeValType t]) ft.params ++
            encodeVec (fun t => [encodeValType t]) ft.results

def encodeMemLimits (lim : MemLimits) : List UInt8 :=
  [0x01] ++ encodeU32Leb lim.minPages ++ encodeU32Leb lim.maxPages

def encodeExport (e : Export) : List UInt8 :=
  let (kindByte, idx) :=
    match e.desc with
    | .func i => ((0x00 : UInt8), i)
    | .mem  i => ((0x02 : UInt8), i)
  encodeName e.name ++ [kindByte] ++ encodeU32Leb idx

def encodeLocalDecl (d : LocalDecl) : List UInt8 :=
  encodeU32Leb d.count ++ [encodeValType d.ty]

mutual
def encodeInstr : Instr → List UInt8
  | .unreachable => [0x00]
  | .nop => [0x01]
  | .block bt body => [0x02, encodeBlockType bt] ++ encodeInstrs body ++ [0x0B]
  | .loop bt body => [0x03, encodeBlockType bt] ++ encodeInstrs body ++ [0x0B]
  | .if_ bt thenBody none => [0x04, encodeBlockType bt] ++ encodeInstrs thenBody ++ [0x0B]
  | .if_ bt thenBody (some elseBody) =>
    [0x04, encodeBlockType bt] ++ encodeInstrs thenBody ++ [0x05] ++ encodeInstrs elseBody ++ [0x0B]
  | .br l => [0x0C] ++ encodeU32Leb l
  | .br_if l => [0x0D] ++ encodeU32Leb l
  | .return_ => [0x0F]
  | .call idx => [0x10] ++ encodeU32Leb idx
  | .drop => [0x1A]
  | .select => [0x1B]
  | .local_get idx => [0x20] ++ encodeU32Leb idx
  | .local_set idx => [0x21] ++ encodeU32Leb idx
  | .local_tee idx => [0x22] ++ encodeU32Leb idx
  | .i32_load m => [0x28] ++ encodeMemArg m
  | .i64_load m => [0x29] ++ encodeMemArg m
  | .i32_load8_s m => [0x2C] ++ encodeMemArg m
  | .i32_load8_u m => [0x2D] ++ encodeMemArg m
  | .i32_load16_s m => [0x2E] ++ encodeMemArg m
  | .i32_load16_u m => [0x2F] ++ encodeMemArg m
  | .i64_load8_s m => [0x30] ++ encodeMemArg m
  | .i64_load8_u m => [0x31] ++ encodeMemArg m
  | .i64_load16_s m => [0x32] ++ encodeMemArg m
  | .i64_load16_u m => [0x33] ++ encodeMemArg m
  | .i64_load32_s m => [0x34] ++ encodeMemArg m
  | .i64_load32_u m => [0x35] ++ encodeMemArg m
  | .i32_store m => [0x36] ++ encodeMemArg m
  | .i64_store m => [0x37] ++ encodeMemArg m
  | .i32_store8 m => [0x3A] ++ encodeMemArg m
  | .i32_store16 m => [0x3B] ++ encodeMemArg m
  | .i64_store8 m => [0x3C] ++ encodeMemArg m
  | .i64_store16 m => [0x3D] ++ encodeMemArg m
  | .i64_store32 m => [0x3E] ++ encodeMemArg m
  | .memory_size => [0x3F, 0x00]
  | .i32_const v => [0x41] ++ encodeI32Leb v
  | .i64_const v => [0x42] ++ encodeI64Leb v
  | .i32_eqz => [0x45]
  | .i32_eq => [0x46]
  | .i32_ne => [0x47]
  | .i32_lt_s => [0x48]
  | .i32_lt_u => [0x49]
  | .i32_gt_s => [0x4A]
  | .i32_gt_u => [0x4B]
  | .i32_le_s => [0x4C]
  | .i32_le_u => [0x4D]
  | .i32_ge_s => [0x4E]
  | .i32_ge_u => [0x4F]
  | .i64_eqz => [0x50]
  | .i64_eq => [0x51]
  | .i64_ne => [0x52]
  | .i64_lt_s => [0x53]
  | .i64_lt_u => [0x54]
  | .i64_gt_s => [0x55]
  | .i64_gt_u => [0x56]
  | .i64_le_s => [0x57]
  | .i64_le_u => [0x58]
  | .i64_ge_s => [0x59]
  | .i64_ge_u => [0x5A]
  | .i32_clz => [0x67]
  | .i32_ctz => [0x68]
  | .i32_popcnt => [0x69]
  | .i32_add => [0x6A]
  | .i32_sub => [0x6B]
  | .i32_mul => [0x6C]
  | .i32_div_s => [0x6D]
  | .i32_div_u => [0x6E]
  | .i32_rem_s => [0x6F]
  | .i32_rem_u => [0x70]
  | .i32_and => [0x71]
  | .i32_or => [0x72]
  | .i32_xor => [0x73]
  | .i32_shl => [0x74]
  | .i32_shr_s => [0x75]
  | .i32_shr_u => [0x76]
  | .i32_rotl => [0x77]
  | .i32_rotr => [0x78]
  | .i64_clz => [0x79]
  | .i64_ctz => [0x7A]
  | .i64_popcnt => [0x7B]
  | .i64_add => [0x7C]
  | .i64_sub => [0x7D]
  | .i64_mul => [0x7E]
  | .i64_div_s => [0x7F]
  | .i64_div_u => [0x80]
  | .i64_rem_s => [0x81]
  | .i64_rem_u => [0x82]
  | .i64_and => [0x83]
  | .i64_or => [0x84]
  | .i64_xor => [0x85]
  | .i64_shl => [0x86]
  | .i64_shr_s => [0x87]
  | .i64_shr_u => [0x88]
  | .i64_rotl => [0x89]
  | .i64_rotr => [0x8A]
  | .i32_wrap_i64 => [0xA7]
  | .i64_extend_i32_s => [0xAC]
  | .i64_extend_i32_u => [0xAD]
  | .i32_extend8_s => [0xC0]
  | .i32_extend16_s => [0xC1]
  | .i64_extend8_s => [0xC2]
  | .i64_extend16_s => [0xC3]
  | .i64_extend32_s => [0xC4]

def encodeInstrs : List Instr → List UInt8
  | [] => []
  | i :: rest => encodeInstr i ++ encodeInstrs rest
end

def encodeFuncBodyPayload (fb : FuncBody) : List UInt8 :=
  encodeVec encodeLocalDecl fb.locals ++ encodeInstrs fb.body ++ [0x0B]

def encodeFuncBody (fb : FuncBody) : List UInt8 :=
  let payload := encodeFuncBodyPayload fb
  encodeU32Leb payload.length ++ payload

def encodeSection (secId : UInt8) (payload : List UInt8) : List UInt8 :=
  [secId] ++ encodeU32Leb payload.length ++ payload

def encodeTypeSec (m : WasmModule) : List UInt8 :=
  if m.types.isEmpty then [] else encodeSection 1 (encodeVec encodeFuncType m.types)

def encodeFuncSec (m : WasmModule) : List UInt8 :=
  if m.funcs.isEmpty then [] else encodeSection 3 (encodeVec encodeU32Leb m.funcs)

def encodeMemSec (m : WasmModule) : List UInt8 :=
  match m.memory with
  | none => []
  | some lim => encodeSection 5 (encodeVec encodeMemLimits [lim])

def encodeExportSec (m : WasmModule) : List UInt8 :=
  if m.exports.isEmpty then [] else encodeSection 7 (encodeVec encodeExport m.exports)

def encodeCodeSec (m : WasmModule) : List UInt8 :=
  if m.codes.isEmpty then [] else encodeSection 10 (encodeVec encodeFuncBody m.codes)

def encodeModule (m : WasmModule) : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
    encodeTypeSec m ++ encodeFuncSec m ++ encodeMemSec m ++ encodeExportSec m ++ encodeCodeSec m

/-! ## 4. Strict Canonical Binary Decoder (`decodeModule`) -/

def takeExact (n : Nat) (bs : List UInt8) : Except DecodeErr (List UInt8 × List UInt8) :=
  if bs.length < n then
    .error .truncated
  else
    .ok (bs.take n, bs.drop n)

def decodeValType : List UInt8 → Except DecodeErr (ValType × List UInt8)
  | [] => .error .truncated
  | 0x7F :: rest => .ok (.i32, rest)
  | 0x7E :: rest => .ok (.i64, rest)
  | 0x7D :: _ => .error (.floatForbidden 0x7D)
  | 0x7C :: _ => .error (.floatForbidden 0x7C)
  | 0x7B :: _ => .error .simdForbidden
  | b :: _ => .error (.invalidValType b)

def decodeBlockType : List UInt8 → Except DecodeErr (BlockType × List UInt8)
  | [] => .error .truncated
  | 0x40 :: rest => .ok (.empty, rest)
  | 0x7F :: rest => .ok (.val .i32, rest)
  | 0x7E :: rest => .ok (.val .i64, rest)
  | 0x7D :: _ => .error (.floatForbidden 0x7D)
  | 0x7C :: _ => .error (.floatForbidden 0x7C)
  | 0x7B :: _ => .error .simdForbidden
  | b :: _ => .error (.invalidBlockType b)

def decodeMemArg (bs : List UInt8) : Except DecodeErr (MemArg × List UInt8) := do
  let (align, r1) ← decodeU32Leb bs
  let (offset, r2) ← decodeU32Leb r1
  return ({ align := align, offset := offset }, r2)

def decodeVecN {α : Type} (dec : List UInt8 → Except DecodeErr (α × List UInt8)) :
    Nat → List UInt8 → Except DecodeErr (List α × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, r1) ← dec bs
    let (xs, r2) ← decodeVecN dec n r1
    return (x :: xs, r2)

def decodeVec {α : Type} (dec : List UInt8 → Except DecodeErr (α × List UInt8))
    (bs : List UInt8) : Except DecodeErr (List α × List UInt8) := do
  let (count, r1) ← decodeU32Leb bs
  decodeVecN dec count r1

def decodeName (bs : List UInt8) : Except DecodeErr (String × List UInt8) := do
  let (len, r1) ← decodeU32Leb bs
  let (nameBytes, r2) ← takeExact len r1
  match String.fromUTF8? (ByteArray.mk nameBytes.toArray) with
  | some s => return (s, r2)
  | none   => .error .invalidUtf8

def decodeFuncType : List UInt8 → Except DecodeErr (FuncType × List UInt8)
  | [] => .error .truncated
  | 0x60 :: r0 => do
    let (params, r1) ← decodeVec decodeValType r0
    let (results, r2) ← decodeVec decodeValType r1
    return ({ params := params, results := results }, r2)
  | b :: _ => .error (.invalidFuncTypeTag b)

def decodeMemLimits : List UInt8 → Except DecodeErr (MemLimits × List UInt8)
  | [] => .error .truncated
  | flags :: r0 =>
    if (flags &&& 0x02) != 0 then
      .error .sharedMemoryForbidden
    else if (flags &&& 0x04) != 0 then
      .error .memory64Forbidden
    else if flags == 0x00 then
      .error .unboundedMemoryForbidden
    else if flags != 0x01 then
      .error (.invalidLimitsFlags flags)
    else do
      let (minP, r1) ← decodeU32Leb r0
      let (maxP, r2) ← decodeU32Leb r1
      return ({ minPages := minP, maxPages := maxP }, r2)

def decodeExport (bs : List UInt8) : Except DecodeErr (Export × List UInt8) := do
  let (name, r1) ← decodeName bs
  match r1 with
  | [] => .error .truncated
  | 0x00 :: r2 =>
    let (idx, r3) ← decodeU32Leb r2
    return ({ name := name, desc := .func idx }, r3)
  | 0x02 :: r2 =>
    let (idx, r3) ← decodeU32Leb r2
    return ({ name := name, desc := .mem idx }, r3)
  | b :: _ => .error (.invalidExportKind b)

def decodeLocalDecl (bs : List UInt8) : Except DecodeErr (LocalDecl × List UInt8) := do
  let (cnt, r1) ← decodeU32Leb bs
  let (ty, r2) ← decodeValType r1
  return ({ count := cnt, ty := ty }, r2)

/-- Classify explicitly forbidden float opcodes in `wasm_int`. -/
def isFloatOpcode (op : UInt8) : Bool :=
  op == 0x43 || op == 0x44 ||
  (0x5B ≤ op && op ≤ 0x66) ||
  (0x8B ≤ op && op ≤ 0xA6) ||
  (0xA8 ≤ op && op ≤ 0xAB) ||
  (0xAE ≤ op && op ≤ 0xBF) ||
  op == 0x2A || op == 0x2B || op == 0x38 || op == 0x39

/-- Decode a single non-structured instruction (everything except `block`, `loop`, `if`, `else`, `end`). -/
def decodeSimpleInstr (op : UInt8) (rest : List UInt8) :
    Except DecodeErr (Instr × List UInt8) :=
  match op with
  | 0x00 => .ok (.unreachable, rest)
  | 0x01 => .ok (.nop, rest)
  | 0x0C => do let (l, r) ← decodeU32Leb rest; return (.br l, r)
  | 0x0D => do let (l, r) ← decodeU32Leb rest; return (.br_if l, r)
  | 0x0F => .ok (.return_, rest)
  | 0x10 => do let (x, r) ← decodeU32Leb rest; return (.call x, r)
  | 0x11 => .error .callIndirectForbidden
  | 0x1A => .ok (.drop, rest)
  | 0x1B => .ok (.select, rest)
  | 0x20 => do let (x, r) ← decodeU32Leb rest; return (.local_get x, r)
  | 0x21 => do let (x, r) ← decodeU32Leb rest; return (.local_set x, r)
  | 0x22 => do let (x, r) ← decodeU32Leb rest; return (.local_tee x, r)
  | 0x28 => do let (m, r) ← decodeMemArg rest; return (.i32_load m, r)
  | 0x29 => do let (m, r) ← decodeMemArg rest; return (.i64_load m, r)
  | 0x2C => do let (m, r) ← decodeMemArg rest; return (.i32_load8_s m, r)
  | 0x2D => do let (m, r) ← decodeMemArg rest; return (.i32_load8_u m, r)
  | 0x2E => do let (m, r) ← decodeMemArg rest; return (.i32_load16_s m, r)
  | 0x2F => do let (m, r) ← decodeMemArg rest; return (.i32_load16_u m, r)
  | 0x30 => do let (m, r) ← decodeMemArg rest; return (.i64_load8_s m, r)
  | 0x31 => do let (m, r) ← decodeMemArg rest; return (.i64_load8_u m, r)
  | 0x32 => do let (m, r) ← decodeMemArg rest; return (.i64_load16_s m, r)
  | 0x33 => do let (m, r) ← decodeMemArg rest; return (.i64_load16_u m, r)
  | 0x34 => do let (m, r) ← decodeMemArg rest; return (.i64_load32_s m, r)
  | 0x35 => do let (m, r) ← decodeMemArg rest; return (.i64_load32_u m, r)
  | 0x36 => do let (m, r) ← decodeMemArg rest; return (.i32_store m, r)
  | 0x37 => do let (m, r) ← decodeMemArg rest; return (.i64_store m, r)
  | 0x3A => do let (m, r) ← decodeMemArg rest; return (.i32_store8 m, r)
  | 0x3B => do let (m, r) ← decodeMemArg rest; return (.i32_store16 m, r)
  | 0x3C => do let (m, r) ← decodeMemArg rest; return (.i64_store8 m, r)
  | 0x3D => do let (m, r) ← decodeMemArg rest; return (.i64_store16 m, r)
  | 0x3E => do let (m, r) ← decodeMemArg rest; return (.i64_store32 m, r)
  | 0x3F =>
    match rest with
    | [] => .error .truncated
    | 0x00 :: r => .ok (.memory_size, r)
    | b :: _ => .error (.invalidMemIdx b)
  | 0x40 => .error .memoryGrowForbidden
  | 0x41 => do let (v, r) ← decodeI32Leb rest; return (.i32_const v, r)
  | 0x42 => do let (v, r) ← decodeI64Leb rest; return (.i64_const v, r)
  | 0x45 => .ok (.i32_eqz, rest)
  | 0x46 => .ok (.i32_eq, rest)
  | 0x47 => .ok (.i32_ne, rest)
  | 0x48 => .ok (.i32_lt_s, rest)
  | 0x49 => .ok (.i32_lt_u, rest)
  | 0x4A => .ok (.i32_gt_s, rest)
  | 0x4B => .ok (.i32_gt_u, rest)
  | 0x4C => .ok (.i32_le_s, rest)
  | 0x4D => .ok (.i32_le_u, rest)
  | 0x4E => .ok (.i32_ge_s, rest)
  | 0x4F => .ok (.i32_ge_u, rest)
  | 0x50 => .ok (.i64_eqz, rest)
  | 0x51 => .ok (.i64_eq, rest)
  | 0x52 => .ok (.i64_ne, rest)
  | 0x53 => .ok (.i64_lt_s, rest)
  | 0x54 => .ok (.i64_lt_u, rest)
  | 0x55 => .ok (.i64_gt_s, rest)
  | 0x56 => .ok (.i64_gt_u, rest)
  | 0x57 => .ok (.i64_le_s, rest)
  | 0x58 => .ok (.i64_le_u, rest)
  | 0x59 => .ok (.i64_ge_s, rest)
  | 0x5A => .ok (.i64_ge_u, rest)
  | 0x67 => .ok (.i32_clz, rest)
  | 0x68 => .ok (.i32_ctz, rest)
  | 0x69 => .ok (.i32_popcnt, rest)
  | 0x6A => .ok (.i32_add, rest)
  | 0x6B => .ok (.i32_sub, rest)
  | 0x6C => .ok (.i32_mul, rest)
  | 0x6D => .ok (.i32_div_s, rest)
  | 0x6E => .ok (.i32_div_u, rest)
  | 0x6F => .ok (.i32_rem_s, rest)
  | 0x70 => .ok (.i32_rem_u, rest)
  | 0x71 => .ok (.i32_and, rest)
  | 0x72 => .ok (.i32_or, rest)
  | 0x73 => .ok (.i32_xor, rest)
  | 0x74 => .ok (.i32_shl, rest)
  | 0x75 => .ok (.i32_shr_s, rest)
  | 0x76 => .ok (.i32_shr_u, rest)
  | 0x77 => .ok (.i32_rotl, rest)
  | 0x78 => .ok (.i32_rotr, rest)
  | 0x79 => .ok (.i64_clz, rest)
  | 0x7A => .ok (.i64_ctz, rest)
  | 0x7B => .ok (.i64_popcnt, rest)
  | 0x7C => .ok (.i64_add, rest)
  | 0x7D => .ok (.i64_sub, rest)
  | 0x7E => .ok (.i64_mul, rest)
  | 0x7F => .ok (.i64_div_s, rest)
  | 0x80 => .ok (.i64_div_u, rest)
  | 0x81 => .ok (.i64_rem_s, rest)
  | 0x82 => .ok (.i64_rem_u, rest)
  | 0x83 => .ok (.i64_and, rest)
  | 0x84 => .ok (.i64_or, rest)
  | 0x85 => .ok (.i64_xor, rest)
  | 0x86 => .ok (.i64_shl, rest)
  | 0x87 => .ok (.i64_shr_s, rest)
  | 0x88 => .ok (.i64_shr_u, rest)
  | 0x89 => .ok (.i64_rotl, rest)
  | 0x8A => .ok (.i64_rotr, rest)
  | 0xA7 => .ok (.i32_wrap_i64, rest)
  | 0xAC => .ok (.i64_extend_i32_s, rest)
  | 0xAD => .ok (.i64_extend_i32_u, rest)
  | 0xC0 => .ok (.i32_extend8_s, rest)
  | 0xC1 => .ok (.i32_extend16_s, rest)
  | 0xC2 => .ok (.i64_extend8_s, rest)
  | 0xC3 => .ok (.i64_extend16_s, rest)
  | 0xC4 => .ok (.i64_extend32_s, rest)
  | 0xFD => .error .simdForbidden
  | 0xFE => .error .atomicsForbidden
  | other =>
    if isFloatOpcode other then .error (.floatForbidden other)
    else .error (.unsupportedOpcode other)

/-- Decode an instruction sequence terminated by `0x0B` (`end`) or, if `allowElse`, `0x05` (`else`).
    Returns `(instrs, endedWithElse, remainingBytes)`. Structurally recursive on `fuel`. -/
def decodeInstrs (fuel : Nat) (allowElse : Bool) (bs : List UInt8) :
    Except DecodeErr (List Instr × Bool × List UInt8) :=
  match fuel with
  | 0 => .error .unterminatedBlock
  | fuel' + 1 =>
    match bs with
    | [] => .error .unterminatedBlock
    | 0x0B :: rest => .ok ([], false, rest)
    | 0x05 :: rest =>
      if allowElse then .ok ([], true, rest) else .error .unexpectedElse
    | 0x02 :: rest => do
      let (bt, r1) ← decodeBlockType rest
      let (body, _, r2) ← decodeInstrs fuel' false r1
      let (more, endedElse, r3) ← decodeInstrs fuel' allowElse r2
      return (.block bt body :: more, endedElse, r3)
    | 0x03 :: rest => do
      let (bt, r1) ← decodeBlockType rest
      let (body, _, r2) ← decodeInstrs fuel' false r1
      let (more, endedElse, r3) ← decodeInstrs fuel' allowElse r2
      return (.loop bt body :: more, endedElse, r3)
    | 0x04 :: rest => do
      let (bt, r1) ← decodeBlockType rest
      let (thenBody, hasElse, r2) ← decodeInstrs fuel' true r1
      let (elseOpt, r3) : Option (List Instr) × List UInt8 ←
        if hasElse then do
          let (eb, _, rElse) ← decodeInstrs fuel' false r2
          pure (some eb, rElse)
        else
          pure (none, r2)
      let (more, endedElse, r4) ← decodeInstrs fuel' allowElse r3
      return (.if_ bt thenBody elseOpt :: more, endedElse, r4)
    | op :: rest => do
      let (ins, r1) ← decodeSimpleInstr op rest
      let (more, endedElse, r2) ← decodeInstrs fuel' allowElse r1
      return (ins :: more, endedElse, r2)

def decodeFuncBody (bs : List UInt8) : Except DecodeErr (FuncBody × List UInt8) := do
  let (bodySize, r1) ← decodeU32Leb bs
  let (bodyBytes, r2) ← takeExact bodySize r1
  let (locals, rLoc) ← decodeVec decodeLocalDecl bodyBytes
  let (instrs, _, rEnd) ← decodeInstrs rLoc.length false rLoc
  if !rEnd.isEmpty then
    .error .bodySizeMismatch
  else
    return ({ locals := locals, body := instrs }, r2)

/-- Section decoder loop with strict ascending section IDs (`prevId < secId`). -/
def decodeSections (fuel : Nat) (prevId : Nat) (m : WasmModule) (bs : List UInt8) :
    Except DecodeErr WasmModule :=
  match bs with
  | [] => .ok m
  | secId :: r0 =>
    match fuel with
    | 0 => .error .trailingBytes
    | fuel' + 1 =>
      match secId with
      | 2 => .error .forbiddenImportSection
      | 4 => .error .forbiddenTableSection
      | 6 => .error .forbiddenGlobalSection
      | 8 => .error .forbiddenStartSection
      | 9 => .error .forbiddenElemSection
      | 11 => .error .forbiddenDataSection
      | 12 => .error .forbiddenDataSection
      | 1 | 3 | 5 | 7 | 10 =>
        if secId.toNat ≤ prevId then
          .error (.outOfOrderSection secId)
        else do
          let (secLen, r1) ← decodeU32Leb r0
          let (payload, rRest) ← takeExact secLen r1
          let m' ←
            match secId with
            | 1 => do
              let (ts, rem) ← decodeVec decodeFuncType payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with types := ts }
            | 3 => do
              let (fs, rem) ← decodeVec decodeU32Leb payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with funcs := fs }
            | 5 => do
              let (ms, rem) ← decodeVec decodeMemLimits payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else
                match ms with
                | [] => .ok { m with memory := none }
                | [lim] => .ok { m with memory := some lim }
                | _ => .error .multiMemoryForbidden
            | 7 => do
              let (es, rem) ← decodeVec decodeExport payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with exports := es }
            | _ => do -- secId == 10
              let (cs, rem) ← decodeVec decodeFuncBody payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with codes := cs }
          decodeSections fuel' secId.toNat m' rRest
      | other => .error (.unsupportedSection other)

def decodeModule (bs : List UInt8) : Except DecodeErr WasmModule :=
  if bs.length < 8 then
    .error .truncated
  else if bs.take 4 != WASM_MAGIC then
    .error .badMagic
  else if (bs.drop 4).take 4 != WASM_VERSION then
    .error .badVersion
  else
    let rest := bs.drop 8
    decodeSections 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] } rest

/-! ## 5. Typed Stack & Control Validator (`validateModule`) -/

inductive CtrlKind where
  | func
  | block
  | loop
  | if_
  deriving DecidableEq, BEq, Repr

structure CtrlFrame where
  kind        : CtrlKind
  endTypes    : List ValType
  height      : Nat
  unreachable : Bool
  deriving DecidableEq, BEq, Repr

def CtrlFrame.labelTypes (f : CtrlFrame) : List ValType :=
  match f.kind with
  | .loop => []
  | _     => f.endTypes

structure ValState where
  vals  : List (Option ValType)
  ctrls : List CtrlFrame
  deriving DecidableEq, BEq, Repr

def ValState.pushVal (st : ValState) (t : Option ValType) : ValState :=
  { st with vals := t :: st.vals }

def ValState.pushVals (st : ValState) (ts : List ValType) : ValState :=
  ts.foldl (fun s t => s.pushVal (some t)) st

def ValState.popVal (st : ValState) : Except ValidateErr (Option ValType × ValState) :=
  match st.ctrls with
  | [] => .error .internalCtrlUnderflow
  | frame :: _ =>
    if st.vals.length == frame.height then
      if frame.unreachable then .ok (none, st)
      else .error .stackUnderflow
    else
      match st.vals with
      | [] => .error .stackUnderflow
      | t :: rest => .ok (t, { st with vals := rest })

def ValState.popValExpect (st : ValState) (expect : Option ValType) :
    Except ValidateErr (Option ValType × ValState) := do
  let (actual, st1) ← st.popVal
  match actual, expect with
  | none, _ => return (expect, st1)
  | _, none => return (actual, st1)
  | some a, some e =>
    if a == e then return (some a, st1)
    else .error (.typeMismatch e a)

def ValState.popVals (st : ValState) (ts : List ValType) : Except ValidateErr ValState :=
  ts.reverse.foldlM (fun s t => do
    let (_, s') ← s.popValExpect (some t)
    return s') st

def ValState.markUnreachable (st : ValState) : Except ValidateErr ValState :=
  match st.ctrls with
  | [] => .error .internalCtrlUnderflow
  | frame :: rest =>
    let dropCount := st.vals.length - frame.height
    .ok { vals := st.vals.drop dropCount
          ctrls := { frame with unreachable := true } :: rest }

def ValState.pushCtrl (st : ValState) (kind : CtrlKind) (endTypes : List ValType) : ValState :=
  { st with ctrls := { kind := kind, endTypes := endTypes, height := st.vals.length, unreachable := false } :: st.ctrls }

def ValState.popCtrl (st : ValState) : Except ValidateErr (CtrlFrame × ValState) :=
  match st.ctrls with
  | [] => .error .internalCtrlUnderflow
  | frame :: rest => do
    let st1 ← st.popVals frame.endTypes
    if st1.vals.length != frame.height then
      .error (.stackHeightMismatch frame.height st1.vals.length)
    else
      return (frame, { st1 with ctrls := rest })

def checkMemOp (m : WasmModule) (memarg : MemArg) (natAlign : Nat) : Except ValidateErr Unit :=
  if !m.memory.isSome then
    .error .noMemory
  else if memarg.align > natAlign then
    .error (.badAlignment memarg.align natAlign)
  else
    .ok ()

def funcTypeOf? (m : WasmModule) (fidx : Nat) : Option FuncType :=
  match m.funcs[fidx]? with
  | none => none
  | some tidx => m.types[tidx]?

def validateBinOp (st : ValState) (a b r : ValType) : Except ValidateErr ValState := do
  let (_, s1) ← st.popValExpect (some b)
  let (_, s2) ← s1.popValExpect (some a)
  return s2.pushVal (some r)

def validateUnOp (st : ValState) (a r : ValType) : Except ValidateErr ValState := do
  let (_, s1) ← st.popValExpect (some a)
  return s1.pushVal (some r)

def validateLoad (m : WasmModule) (st : ValState) (ma : MemArg) (natAlign : Nat) (res : ValType) :
    Except ValidateErr ValState := do
  checkMemOp m ma natAlign
  let (_, s1) ← st.popValExpect (some .i32)
  return s1.pushVal (some res)

def validateStore (m : WasmModule) (st : ValState) (ma : MemArg) (natAlign : Nat) (valTy : ValType) :
    Except ValidateErr ValState := do
  checkMemOp m ma natAlign
  let (_, s1) ← st.popValExpect (some valTy)
  let (_, s2) ← s1.popValExpect (some .i32)
  return s2

mutual
def validateInstr (m : WasmModule) (locals : Array ValType) (st : ValState) :
    Instr → Except ValidateErr ValState
  | .unreachable => st.markUnreachable
  | .nop => .ok st
  | .block bt body => do
    let s1 := st.pushCtrl .block bt.resultTypes
    let s2 ← validateInstrs m locals s1 body
    let (fr, s3) ← s2.popCtrl
    return s3.pushVals fr.endTypes
  | .loop bt body => do
    let s1 := st.pushCtrl .loop bt.resultTypes
    let s2 ← validateInstrs m locals s1 body
    let (fr, s3) ← s2.popCtrl
    return s3.pushVals fr.endTypes
  | .if_ bt thenBody elseOpt => do
    let (_, s0) ← st.popValExpect (some .i32)
    let s1 := s0.pushCtrl .if_ bt.resultTypes
    let s2 ← validateInstrs m locals s1 thenBody
    let (fr, s3) ← s2.popCtrl
    match elseOpt with
    | none =>
      if !fr.endTypes.isEmpty then .error .ifWithoutElseHasResult
      else return s3
    | some elseBody =>
      let sElse0 := s3.pushCtrl .if_ bt.resultTypes
      let sElse1 ← validateInstrs m locals sElse0 elseBody
      let (fr2, sElse2) ← sElse1.popCtrl
      return sElse2.pushVals fr2.endTypes
  | .br l =>
    match st.ctrls[l]? with
    | none => .error (.invalidLabel l)
    | some fr => do
      let s1 ← st.popVals fr.labelTypes
      s1.markUnreachable
  | .br_if l =>
    match st.ctrls[l]? with
    | none => .error (.invalidLabel l)
    | some fr => do
      let (_, s1) ← st.popValExpect (some .i32)
      let s2 ← s1.popVals fr.labelTypes
      return s2.pushVals fr.labelTypes
  | .return_ =>
    match st.ctrls.getLast? with
    | none => .error .internalCtrlUnderflow
    | some funcFr => do
      let s1 ← st.popVals funcFr.endTypes
      s1.markUnreachable
  | .call fidx =>
    match funcTypeOf? m fidx with
    | none => .error (.invalidFuncIdx fidx)
    | some fty => do
      let s1 ← st.popVals fty.params
      return s1.pushVals fty.results
  | .drop => do
    let (_, s1) ← st.popVal
    return s1
  | .select => do
    let (_, s1) ← st.popValExpect (some .i32)
    let (t1, s2) ← s1.popVal
    let (t2, s3) ← s2.popValExpect t1
    return s3.pushVal t2
  | .local_get idx =>
    match locals[idx]? with
    | none => .error (.invalidLocalIdx idx)
    | some ty => .ok (st.pushVal (some ty))
  | .local_set idx =>
    match locals[idx]? with
    | none => .error (.invalidLocalIdx idx)
    | some ty => do
      let (_, s1) ← st.popValExpect (some ty)
      return s1
  | .local_tee idx =>
    match locals[idx]? with
    | none => .error (.invalidLocalIdx idx)
    | some ty => do
      let (_, s1) ← st.popValExpect (some ty)
      return s1.pushVal (some ty)
  | .i32_load ma => validateLoad m st ma 2 .i32
  | .i64_load ma => validateLoad m st ma 3 .i64
  | .i32_load8_s ma => validateLoad m st ma 0 .i32
  | .i32_load8_u ma => validateLoad m st ma 0 .i32
  | .i32_load16_s ma => validateLoad m st ma 1 .i32
  | .i32_load16_u ma => validateLoad m st ma 1 .i32
  | .i64_load8_s ma => validateLoad m st ma 0 .i64
  | .i64_load8_u ma => validateLoad m st ma 0 .i64
  | .i64_load16_s ma => validateLoad m st ma 1 .i64
  | .i64_load16_u ma => validateLoad m st ma 1 .i64
  | .i64_load32_s ma => validateLoad m st ma 2 .i64
  | .i64_load32_u ma => validateLoad m st ma 2 .i64
  | .i32_store ma => validateStore m st ma 2 .i32
  | .i64_store ma => validateStore m st ma 3 .i64
  | .i32_store8 ma => validateStore m st ma 0 .i32
  | .i32_store16 ma => validateStore m st ma 1 .i32
  | .i64_store8 ma => validateStore m st ma 0 .i64
  | .i64_store16 ma => validateStore m st ma 1 .i64
  | .i64_store32 ma => validateStore m st ma 2 .i64
  | .memory_size =>
    if m.memory.isSome then .ok (st.pushVal (some .i32)) else .error .noMemory
  | .i32_const _ => .ok (st.pushVal (some .i32))
  | .i64_const _ => .ok (st.pushVal (some .i64))
  | .i32_eqz => validateUnOp st .i32 .i32
  | .i32_eq | .i32_ne | .i32_lt_s | .i32_lt_u | .i32_gt_s | .i32_gt_u
  | .i32_le_s | .i32_le_u | .i32_ge_s | .i32_ge_u => validateBinOp st .i32 .i32 .i32
  | .i64_eqz => validateUnOp st .i64 .i32
  | .i64_eq | .i64_ne | .i64_lt_s | .i64_lt_u | .i64_gt_s | .i64_gt_u
  | .i64_le_s | .i64_le_u | .i64_ge_s | .i64_ge_u => validateBinOp st .i64 .i64 .i32
  | .i32_clz | .i32_ctz | .i32_popcnt => validateUnOp st .i32 .i32
  | .i32_add | .i32_sub | .i32_mul | .i32_div_s | .i32_div_u | .i32_rem_s | .i32_rem_u
  | .i32_and | .i32_or | .i32_xor | .i32_shl | .i32_shr_s | .i32_shr_u | .i32_rotl | .i32_rotr =>
    validateBinOp st .i32 .i32 .i32
  | .i64_clz | .i64_ctz | .i64_popcnt => validateUnOp st .i64 .i64
  | .i64_add | .i64_sub | .i64_mul | .i64_div_s | .i64_div_u | .i64_rem_s | .i64_rem_u
  | .i64_and | .i64_or | .i64_xor | .i64_shl | .i64_shr_s | .i64_shr_u | .i64_rotl | .i64_rotr =>
    validateBinOp st .i64 .i64 .i64
  | .i32_wrap_i64 => validateUnOp st .i64 .i32
  | .i64_extend_i32_s | .i64_extend_i32_u => validateUnOp st .i32 .i64
  | .i32_extend8_s | .i32_extend16_s => validateUnOp st .i32 .i32
  | .i64_extend8_s | .i64_extend16_s | .i64_extend32_s => validateUnOp st .i64 .i64

def validateInstrs (m : WasmModule) (locals : Array ValType) (st : ValState) :
    List Instr → Except ValidateErr ValState
  | [] => .ok st
  | i :: rest => do
    let s1 ← validateInstr m locals st i
    validateInstrs m locals s1 rest
end

def expandLocalTypes (params : List ValType) (decls : List LocalDecl) :
    Except ValidateErr (Array ValType) := do
  let totalDecls := decls.foldl (fun acc d => acc + d.count) 0
  let total := params.length + totalDecls
  if total > MAX_LOCALS then
    .error (.tooManyLocals total)
  else
    let extra := decls.flatMap (fun d => List.replicate d.count d.ty)
    return (params ++ extra).toArray

def validateFunc (m : WasmModule) (tidx : Nat) (fb : FuncBody) : Except ValidateErr Unit :=
  match m.types[tidx]? with
  | none => .error (.invalidTypeIdx tidx)
  | some fty => do
    let locals ← expandLocalTypes fty.params fb.locals
    let st0 : ValState :=
      { vals := [], ctrls := [{ kind := .func, endTypes := fty.results, height := 0, unreachable := false }] }
    let st1 ← validateInstrs m locals st0 fb.body
    let _ ← st1.popCtrl
    return ()

def checkUniqueExports (seen : List String) : List Export → Except ValidateErr Unit
  | [] => .ok ()
  | e :: rest =>
    if seen.contains e.name then .error (.duplicateExport e.name)
    else checkUniqueExports (e.name :: seen) rest

def validateExport (m : WasmModule) (e : Export) : Except ValidateErr Unit :=
  match e.desc with
  | .func idx =>
    if idx < m.funcs.length then .ok () else .error (.invalidFuncIdx idx)
  | .mem idx =>
    if idx == 0 && m.memory.isSome then .ok ()
    else if !m.memory.isSome then .error .noMemory
    else .error (.invalidMemIdx idx)

def validateFuncList (m : WasmModule) : List Nat → List FuncBody → Except ValidateErr Unit
  | [], [] => .ok ()
  | t :: ts, b :: bs => do
    validateFunc m t b
    validateFuncList m ts bs
  | _, _ => .error .funcCodeCountMismatch

/-- Witnessed validated `wasm_int` module. -/
structure ValidatedModule where
  mod : WasmModule
  deriving BEq, Repr

def validateModule (m : WasmModule) : Except ValidateErr ValidatedModule := do
  if m.funcs.length != m.codes.length then
    .error .funcCodeCountMismatch
  else do
    for tidx in m.funcs do
      if tidx ≥ m.types.length then
        .error (.invalidTypeIdx tidx)
    match m.memory with
    | none => pure ()
    | some lim =>
      if lim.minPages > lim.maxPages then
        .error (.memoryMinExceedsMax lim.minPages lim.maxPages)
      else if lim.maxPages > MAX_WASM_PAGES then
        .error (.memoryExceedsLimit lim.maxPages)
      else
        pure ()
    checkUniqueExports [] m.exports
    for e in m.exports do
      validateExport m e
    validateFuncList m m.funcs m.codes
    return { mod := m }

/-! ## 6. Exact Wasm Bit-Vector Arithmetic & Linear Memory -/

def INT32_MIN_BV : BitVec 32 := 0x80000000#32
def NEG1_32_BV   : BitVec 32 := 0xFFFFFFFF#32
def INT64_MIN_BV : BitVec 64 := 0x8000000000000000#64
def NEG1_64_BV   : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

def bvClzGo {w : Nat} (x : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => if x.getLsbD k then 0 else 1 + bvClzGo x k

def bvClz {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofNat w (bvClzGo x w)

def bvCtzGo {w : Nat} (x : BitVec w) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, idx => if x.getLsbD idx then 0 else 1 + bvCtzGo x rem (idx + 1)

def bvCtz {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofNat w (bvCtzGo x w 0)

def bvPopcntGo {w : Nat} (x : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => (if x.getLsbD k then 1 else 0) + bvPopcntGo x k

def bvPopcnt {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofNat w (bvPopcntGo x w)

def bvRotl {w : Nat} (a b : BitVec w) : BitVec w :=
  if w == 0 then a
  else
    let k := b.toNat % w
    if k == 0 then a
    else (a <<< k) ||| (BitVec.ushiftRight a (w - k))

def bvRotr {w : Nat} (a b : BitVec w) : BitVec w :=
  if w == 0 then a
  else
    let k := b.toNat % w
    if k == 0 then a
    else (BitVec.ushiftRight a k) ||| (a <<< (w - k))

def wasmDivU32 (a b : BitVec 32) : Except TrapKind (BitVec 32) :=
  if b == 0#32 then .error .intDivByZero
  else .ok (BitVec.ofNat 32 (a.toNat / b.toNat))

def wasmRemU32 (a b : BitVec 32) : Except TrapKind (BitVec 32) :=
  if b == 0#32 then .error .intDivByZero
  else .ok (BitVec.ofNat 32 (a.toNat % b.toNat))

def wasmDivS32 (a b : BitVec 32) : Except TrapKind (BitVec 32) :=
  if b == 0#32 then .error .intDivByZero
  else if a == INT32_MIN_BV && b == NEG1_32_BV then .error .intOverflow
  else .ok (BitVec.ofInt 32 (a.toInt.tdiv b.toInt))

def wasmRemS32 (a b : BitVec 32) : Except TrapKind (BitVec 32) :=
  if b == 0#32 then .error .intDivByZero
  else if a == INT32_MIN_BV && b == NEG1_32_BV then .ok 0#32
  else .ok (BitVec.ofInt 32 (a.toInt.tmod b.toInt))

def wasmDivU64 (a b : BitVec 64) : Except TrapKind (BitVec 64) :=
  if b == 0#64 then .error .intDivByZero
  else .ok (BitVec.ofNat 64 (a.toNat / b.toNat))

def wasmRemU64 (a b : BitVec 64) : Except TrapKind (BitVec 64) :=
  if b == 0#64 then .error .intDivByZero
  else .ok (BitVec.ofNat 64 (a.toNat % b.toNat))

def wasmDivS64 (a b : BitVec 64) : Except TrapKind (BitVec 64) :=
  if b == 0#64 then .error .intDivByZero
  else if a == INT64_MIN_BV && b == NEG1_64_BV then .error .intOverflow
  else .ok (BitVec.ofInt 64 (a.toInt.tdiv b.toInt))

def wasmRemS64 (a b : BitVec 64) : Except TrapKind (BitVec 64) :=
  if b == 0#64 then .error .intDivByZero
  else if a == INT64_MIN_BV && b == NEG1_64_BV then .ok 0#64
  else .ok (BitVec.ofInt 64 (a.toInt.tmod b.toInt))

/-- Little-endian linear memory with exact page count and byte storage. -/
structure WasmMem where
  pages : Nat
  bytes : Array UInt8
  deriving DecidableEq, BEq, Repr

def WasmMem.byteLen (m : WasmMem) : Nat := m.bytes.size

def WasmMem.empty (pages : Nat) : WasmMem :=
  { pages := pages, bytes := Array.replicate (pages * WASM_PAGE_SIZE) 0 }

def WasmMem.forModule (m : WasmModule) : WasmMem :=
  match m.memory with
  | none => WasmMem.empty 0
  | some lim => WasmMem.empty lim.minPages

def WasmMem.loadBytesNat (m : WasmMem) (ea : Nat) (w : Nat) : Except TrapKind Nat :=
  if ea + w ≤ m.bytes.size then
    let rec go (i : Nat) (acc : Nat) : Nat :=
      match i with
      | 0 => acc
      | i' + 1 =>
        let b := (m.bytes.getD (ea + i') 0).toNat
        go i' (acc * 256 + b)
    .ok (go w 0)
  else
    .error .memOutOfBounds

def WasmMem.storeBytesNat (m : WasmMem) (ea : Nat) (w : Nat) (v : Nat) : Except TrapKind WasmMem :=
  if ea + w ≤ m.bytes.size then
    let rec go (i : Nat) (remVal : Nat) (arr : Array UInt8) : Array UInt8 :=
      if i < w then
        let b := UInt8.ofNat (remVal % 256)
        go (i + 1) (remVal / 256) (arr.set! (ea + i) b)
      else
        arr
    termination_by w - i
    .ok { m with bytes := go 0 v m.bytes }
  else
    .error .memOutOfBounds

/-! ## 7. Single Authoritative Execution Semantics with Derived Observations -/

inductive LabelKind where
  | func
  | block
  | loop (body : List Instr)
  | if_
  deriving BEq, Repr

structure LabelFrame where
  kind        : LabelKind
  arity       : Nat
  resultArity : Nat
  vals        : List Val
  rest        : List Instr
  deriving BEq, Repr

structure CallFrame where
  locals      : Array Val
  resultArity : Nat
  labels      : List LabelFrame
  deriving BEq, Repr

structure ExecState where
  mem    : WasmMem
  cost   : WasmCostVec
  frames : List CallFrame
  deriving BEq, Repr

inductive StepOutcome where
  | cont (st : ExecState) (obs : List WasmObsEvent)
  | halt (vals : List Val) (mem : WasmMem) (cost : WasmCostVec) (obs : List WasmObsEvent)
  | trap (kind : TrapKind) (mem : WasmMem) (cost : WasmCostVec) (obs : List WasmObsEvent)
  deriving BEq, Repr

def StepOutcome.finalCost : StepOutcome → WasmCostVec
  | .cont st _ => st.cost
  | .halt _ _ c _ => c
  | .trap _ _ c _ => c

inductive ExecOutcomeObs where
  | ok (vals : List Val) (mem : WasmMem) (cost : WasmCostVec) (obs : List WasmObsEvent)
  | trap (kind : TrapKind) (mem : WasmMem) (cost : WasmCostVec) (obs : List WasmObsEvent)
  | outOfFuel (mem : WasmMem) (cost : WasmCostVec) (obs : List WasmObsEvent)
  deriving DecidableEq, BEq, Repr

inductive ExecOutcome where
  | ok (vals : List Val) (mem : WasmMem) (cost : WasmCostVec)
  | trap (kind : TrapKind) (mem : WasmMem) (cost : WasmCostVec)
  | outOfFuel (mem : WasmMem) (cost : WasmCostVec)
  deriving DecidableEq, BEq, Repr

/-- Erase observations from an observed execution outcome. -/
def eraseObs : ExecOutcomeObs → ExecOutcome
  | .ok vals mem cost _ => .ok vals mem cost
  | .trap kind mem cost _ => .trap kind mem cost
  | .outOfFuel mem cost _ => .outOfFuel mem cost

def ExecOutcomeObs.finalCost : ExecOutcomeObs → WasmCostVec
  | .ok _ _ c _ => c
  | .trap _ _ c _ => c
  | .outOfFuel _ c _ => c

def ExecOutcome.finalCost : ExecOutcome → WasmCostVec
  | .ok _ _ c => c
  | .trap _ _ c => c
  | .outOfFuel _ c => c

/-- Deliver `carry` (top-first) out of the current `CallFrame` to its caller or halt. -/
def finishCallFrame (mem : WasmMem) (cost : WasmCostVec) (carry : List Val)
    (callerFrames : List CallFrame) (preObs : List WasmObsEvent) : StepOutcome :=
  match callerFrames with
  | [] =>
    .halt carry.reverse mem cost (preObs ++ [.ret, .halt cost])
  | caller :: outerCallers =>
    match caller.labels with
    | [] => .trap .invalidState mem cost (preObs ++ [.trap .invalidState])
    | cl :: restCl =>
      let caller' := { caller with labels := { cl with vals := carry ++ cl.vals } :: restCl }
      .cont { mem := mem, cost := cost, frames := caller' :: outerCallers } (preObs ++ [.ret])

/-- Execute a structured branch to label depth `l` within the current `CallFrame`. -/
def execBranch (l : Nat) (curVals : List Val) (labels : List LabelFrame)
    (cf : CallFrame) (callerFrames : List CallFrame) (mem : WasmMem) (cost : WasmCostVec)
    (preObs : List WasmObsEvent) : StepOutcome :=
  match labels[l]? with
  | none => .trap .invalidState mem cost (preObs ++ [.trap .invalidState])
  | some target =>
    if curVals.length < target.arity then
      .trap .invalidState mem cost (preObs ++ [.trap .invalidState])
    else
      let carry := curVals.take target.arity
      let afterTarget := labels.drop (l + 1)
      match target.kind with
      | .loop loopBody =>
        let restarted : LabelFrame := { target with vals := carry, rest := loopBody }
        let cf' := { cf with labels := restarted :: afterTarget }
        .cont { mem := mem, cost := cost, frames := cf' :: callerFrames } (preObs ++ [.br l])
      | .block | .if_ =>
        match afterTarget with
        | [] =>
          finishCallFrame mem cost carry callerFrames (preObs ++ [.br l])
        | parent :: restParents =>
          let parent' := { parent with vals := carry ++ parent.vals }
          let cf' := { cf with labels := parent' :: restParents }
          .cont { mem := mem, cost := cost, frames := cf' :: callerFrames } (preObs ++ [.br l])
      | .func =>
        finishCallFrame mem cost carry callerFrames (preObs ++ [.br l])

def boolToI32 (b : Bool) : Val := .i32 (if b then 1#32 else 0#32)

def stepWithTrap (kind : TrapKind) (mem : WasmMem) (cost : WasmCostVec)
    (preObs : List WasmObsEvent := []) : StepOutcome :=
  .trap kind mem cost (preObs ++ [.trap kind])

def updateTopLabel (cf : CallFrame) (restLabels : List LabelFrame) (lf' : LabelFrame)
    (callerFrames : List CallFrame) (mem : WasmMem) (cost : WasmCostVec)
    (obs : List WasmObsEvent := []) : StepOutcome :=
  .cont { mem := mem, cost := cost, frames := { cf with labels := lf' :: restLabels } :: callerFrames } obs

/-- Execute a scalar memory load with exact `Nat` effective address (no 32-bit wraparound). -/
def execLoad (mem : WasmMem) (cost : WasmCostVec) (cf : CallFrame) (lf : LabelFrame)
    (restLabels : List LabelFrame) (callerFrames : List CallFrame) (restInstrs : List Instr)
    (ma : MemArg) (width : Nat) (convert : Nat → Val) : StepOutcome :=
  match lf.vals with
  | .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1 }
    let obs := [WasmObsEvent.memLoad ea width]
    match mem.loadBytesNat ea width with
    | .ok raw =>
      updateTopLabel cf restLabels { lf with vals := convert raw :: vs, rest := restInstrs }
        callerFrames mem cost' obs
    | .error tk =>
      stepWithTrap tk mem cost' obs
  | _ => stepWithTrap .invalidState mem cost

/-- Execute a scalar memory store with exact `Nat` effective address (no 32-bit wraparound). -/
def execStore32 (mem : WasmMem) (cost : WasmCostVec) (cf : CallFrame) (lf : LabelFrame)
    (restLabels : List LabelFrame) (callerFrames : List CallFrame) (restInstrs : List Instr)
    (ma : MemArg) (width : Nat) : StepOutcome :=
  match lf.vals with
  | .i32 val :: .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1 }
    let obs := [WasmObsEvent.memStore ea width]
    match mem.storeBytesNat ea width val.toNat with
    | .ok mem' =>
      updateTopLabel cf restLabels { lf with vals := vs, rest := restInstrs }
        callerFrames mem' cost' obs
    | .error tk =>
      stepWithTrap tk mem cost' obs
  | _ => stepWithTrap .invalidState mem cost

def execStore64 (mem : WasmMem) (cost : WasmCostVec) (cf : CallFrame) (lf : LabelFrame)
    (restLabels : List LabelFrame) (callerFrames : List CallFrame) (restInstrs : List Instr)
    (ma : MemArg) (width : Nat) : StepOutcome :=
  match lf.vals with
  | .i64 val :: .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1 }
    let obs := [WasmObsEvent.memStore ea width]
    match mem.storeBytesNat ea width val.toNat with
    | .ok mem' =>
      updateTopLabel cf restLabels { lf with vals := vs, rest := restInstrs }
        callerFrames mem' cost' obs
    | .error tk =>
      stepWithTrap tk mem cost' obs
  | _ => stepWithTrap .invalidState mem cost

/-- Single authoritative small-step transition producing next state, cost, and observations. -/
def stepWasmObs (m : WasmModule) (st : ExecState) : StepOutcome :=
  match st.frames with
  | [] => stepWithTrap .invalidState st.mem st.cost
  | cf :: callerFrames =>
    match cf.labels with
    | [] => stepWithTrap .invalidState st.mem st.cost
    | lf :: restLabels =>
      match lf.rest with
      | [] =>
        -- End of current label/block/function
        if lf.vals.length < lf.resultArity then
          stepWithTrap .invalidState st.mem st.cost
        else
          let carry := lf.vals.take lf.resultArity
          match restLabels with
          | [] => finishCallFrame st.mem st.cost carry callerFrames []
          | parent :: moreLabels =>
            let parent' := { parent with vals := carry ++ parent.vals }
            .cont { st with frames := { cf with labels := parent' :: moreLabels } :: callerFrames } []
      | ins :: restInstrs =>
        let contVal (v : Val) (vs : List Val) (dc : WasmCostVec) (obs : List WasmObsEvent := []) :=
          updateTopLabel cf restLabels { lf with vals := v :: vs, rest := restInstrs }
            callerFrames st.mem (st.cost.add dc) obs
        let contStack (vs : List Val) (dc : WasmCostVec) (obs : List WasmObsEvent := []) :=
          updateTopLabel cf restLabels { lf with vals := vs, rest := restInstrs }
            callerFrames st.mem (st.cost.add dc) obs
        match ins with
        | .unreachable =>
          stepWithTrap .unreachable st.mem (st.cost.add { branch := 1 })
        | .nop =>
          contStack lf.vals { alu := 1 }
        | .block bt body =>
          let inner : LabelFrame :=
            { kind := .block, arity := bt.arity, resultArity := bt.arity, vals := [], rest := body }
          let outer : LabelFrame := { lf with rest := restInstrs }
          .cont { st with
                  cost := st.cost.add { branch := 1 }
                  frames := { cf with labels := inner :: outer :: restLabels } :: callerFrames } []
        | .loop bt body =>
          let inner : LabelFrame :=
            { kind := .loop body, arity := 0, resultArity := bt.arity, vals := [], rest := body }
          let outer : LabelFrame := { lf with rest := restInstrs }
          .cont { st with
                  cost := st.cost.add { branch := 1 }
                  frames := { cf with labels := inner :: outer :: restLabels } :: callerFrames } []
        | .if_ bt thenBody elseOpt =>
          match lf.vals with
          | .i32 c :: vs =>
            let taken := c != 0#32
            let chosen := if taken then thenBody else elseOpt.getD []
            let inner : LabelFrame :=
              { kind := .if_, arity := bt.arity, resultArity := bt.arity, vals := [], rest := chosen }
            let outer : LabelFrame := { lf with vals := vs, rest := restInstrs }
            .cont { st with
                    cost := st.cost.add { branch := 1 }
                    frames := { cf with labels := inner :: outer :: restLabels } :: callerFrames }
              [.branch taken]
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .br l =>
          let labels' := { lf with rest := restInstrs } :: restLabels
          execBranch l lf.vals labels' cf callerFrames st.mem (st.cost.add { branch := 1 }) []
        | .br_if l =>
          match lf.vals with
          | .i32 c :: vs =>
            let taken := c != 0#32
            let cost' := st.cost.add { branch := 1 }
            if taken then
              let labels' := { lf with vals := vs, rest := restInstrs } :: restLabels
              execBranch l vs labels' cf callerFrames st.mem cost' [.branch true]
            else
              updateTopLabel cf restLabels { lf with vals := vs, rest := restInstrs }
                callerFrames st.mem cost' [.branch false]
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .return_ =>
          if lf.vals.length < cf.resultArity then
            stepWithTrap .invalidState st.mem st.cost
          else
            let carry := lf.vals.take cf.resultArity
            finishCallFrame st.mem (st.cost.add { branch := 1 }) carry callerFrames []
        | .call fidx =>
          if st.frames.length ≥ MAX_CALL_DEPTH then
            stepWithTrap .callStackExhausted st.mem (st.cost.add { call := 1 })
          else
            match funcTypeOf? m fidx, m.codes[fidx]? with
            | some fty, some fb =>
              let arity := fty.params.length
              if lf.vals.length < arity then
                stepWithTrap .invalidState st.mem st.cost
              else
                let args := (lf.vals.take arity).reverse
                let restVals := lf.vals.drop arity
                let defaultLocs := fb.locals.flatMap (fun d => List.replicate d.count (Val.default d.ty))
                let calleeLocals := (args ++ defaultLocs).toArray
                let resArity := fty.results.length
                let calleeFrame : CallFrame :=
                  { locals := calleeLocals
                    resultArity := resArity
                    labels := [{ kind := .func, arity := resArity, resultArity := resArity,
                                 vals := [], rest := fb.body }] }
                let caller' : CallFrame :=
                  { cf with labels := { lf with vals := restVals, rest := restInstrs } :: restLabels }
                .cont { st with
                        cost := st.cost.add { call := 1 }
                        frames := calleeFrame :: caller' :: callerFrames } [.call fidx]
            | _, _ => stepWithTrap .invalidState st.mem st.cost
        | .drop =>
          match lf.vals with
          | _ :: vs => contStack vs { alu := 1 }
          | [] => stepWithTrap .invalidState st.mem st.cost
        | .select =>
          match lf.vals with
          | .i32 c :: v2 :: v1 :: vs =>
            let chosen := if c != 0#32 then v1 else v2
            contVal chosen vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .local_get idx =>
          match cf.locals[idx]? with
          | some v => contVal v lf.vals { alu := 1 }
          | none => stepWithTrap .invalidState st.mem st.cost
        | .local_set idx =>
          match lf.vals with
          | v :: vs =>
            if idx < cf.locals.size then
              let cf' := { cf with locals := cf.locals.set! idx v,
                                   labels := { lf with vals := vs, rest := restInstrs } :: restLabels }
              .cont { st with cost := st.cost.add { alu := 1 }, frames := cf' :: callerFrames } []
            else
              stepWithTrap .invalidState st.mem st.cost
          | [] => stepWithTrap .invalidState st.mem st.cost
        | .local_tee idx =>
          match lf.vals with
          | v :: vs =>
            if idx < cf.locals.size then
              let cf' := { cf with locals := cf.locals.set! idx v,
                                   labels := { lf with vals := v :: vs, rest := restInstrs } :: restLabels }
              .cont { st with cost := st.cost.add { alu := 1 }, frames := cf' :: callerFrames } []
            else
              stepWithTrap .invalidState st.mem st.cost
          | [] => stepWithTrap .invalidState st.mem st.cost
        -- Memory loads
        | .i32_load ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4 (fun raw => .i32 (BitVec.ofNat 32 raw))
        | .i64_load ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 8 (fun raw => .i64 (BitVec.ofNat 64 raw))
        | .i32_load8_s ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i32 (BitVec.signExtend 32 (BitVec.ofNat 8 raw)))
        | .i32_load8_u ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i32 (BitVec.ofNat 32 raw))
        | .i32_load16_s ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i32 (BitVec.signExtend 32 (BitVec.ofNat 16 raw)))
        | .i32_load16_u ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i32 (BitVec.ofNat 32 raw))
        | .i64_load8_s ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 8 raw)))
        | .i64_load8_u ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i64 (BitVec.ofNat 64 raw))
        | .i64_load16_s ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 16 raw)))
        | .i64_load16_u ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i64 (BitVec.ofNat 64 raw))
        | .i64_load32_s ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
            (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 32 raw)))
        | .i64_load32_u ma =>
          execLoad st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
            (fun raw => .i64 (BitVec.ofNat 64 raw))
        -- Memory stores
        | .i32_store ma => execStore32 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
        | .i64_store ma => execStore64 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 8
        | .i32_store8 ma => execStore32 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
        | .i32_store16 ma => execStore32 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
        | .i64_store8 ma => execStore64 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
        | .i64_store16 ma => execStore64 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
        | .i64_store32 ma => execStore64 st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
        | .memory_size =>
          contVal (.i32 (BitVec.ofNat 32 st.mem.pages)) lf.vals { mem := 1 }
        -- Constants
        | .i32_const v => contVal (.i32 v) lf.vals { alu := 1 }
        | .i64_const v => contVal (.i64 v) lf.vals { alu := 1 }
        -- i32 comparisons
        | .i32_eqz =>
          match lf.vals with
          | .i32 a :: vs => contVal (boolToI32 (a == 0#32)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_eq =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (a == b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_ne =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (a != b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_lt_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toInt < b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_lt_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toNat < b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_gt_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toInt > b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_gt_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toNat > b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_le_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toInt ≤ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_le_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toNat ≤ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_ge_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toInt ≥ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_ge_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32 (decide (a.toNat ≥ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        -- i64 comparisons
        | .i64_eqz =>
          match lf.vals with
          | .i64 a :: vs => contVal (boolToI32 (a == 0#64)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_eq =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (a == b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_ne =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (a != b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_lt_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toInt < b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_lt_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toNat < b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_gt_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toInt > b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_gt_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toNat > b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_le_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toInt ≤ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_le_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toNat ≤ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_ge_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toInt ≥ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_ge_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32 (decide (a.toNat ≥ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        -- i32 unary & binary ops
        | .i32_clz =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (bvClz a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_ctz =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (bvCtz a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_popcnt =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (bvPopcnt a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_add =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a + b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_sub =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a - b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_mul =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a * b)) vs { mulDiv := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_div_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmObsEvent.divRem32 true false a b]
            match wasmDivS32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_div_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmObsEvent.divRem32 false false a b]
            match wasmDivU32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_rem_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmObsEvent.divRem32 true true a b]
            match wasmRemS32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_rem_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmObsEvent.divRem32 false true a b]
            match wasmRemU32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_and =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a &&& b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_or =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a ||| b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_xor =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a ^^^ b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_shl =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (BitVec.shiftLeft a (b.toNat % 32))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_shr_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (BitVec.sshiftRight a (b.toNat % 32))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_shr_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (BitVec.ushiftRight a (b.toNat % 32))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_rotl =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (bvRotl a b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_rotr =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (bvRotr a b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        -- i64 unary & binary ops
        | .i64_clz =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (bvClz a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_ctz =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (bvCtz a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_popcnt =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (bvPopcnt a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_add =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a + b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_sub =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a - b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_mul =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a * b)) vs { mulDiv := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_div_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmObsEvent.divRem64 true false a b]
            match wasmDivS64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_div_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmObsEvent.divRem64 false false a b]
            match wasmDivU64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_rem_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmObsEvent.divRem64 true true a b]
            match wasmRemS64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_rem_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmObsEvent.divRem64 false true a b]
            match wasmRemU64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrap tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_and =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a &&& b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_or =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a ||| b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_xor =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a ^^^ b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_shl =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (BitVec.shiftLeft a (b.toNat % 64))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_shr_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (BitVec.sshiftRight a (b.toNat % 64))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_shr_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (BitVec.ushiftRight a (b.toNat % 64))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_rotl =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (bvRotl a b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_rotr =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (bvRotr a b)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        -- Conversions & sign-extensions
        | .i32_wrap_i64 =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i32 (BitVec.ofNat 32 a.toNat)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_extend_i32_s =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i64 (BitVec.signExtend 64 a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_extend_i32_u =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i64 (BitVec.zeroExtend 64 a)) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_extend8_s =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (BitVec.signExtend 32 (BitVec.truncate 8 a))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i32_extend16_s =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (BitVec.signExtend 32 (BitVec.truncate 16 a))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_extend8_s =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (BitVec.signExtend 64 (BitVec.truncate 8 a))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_extend16_s =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (BitVec.signExtend 64 (BitVec.truncate 16 a))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost
        | .i64_extend32_s =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (BitVec.signExtend 64 (BitVec.truncate 32 a))) vs { alu := 1 }
          | _ => stepWithTrap .invalidState st.mem st.cost

/-- Bounded fuel-driven observed execution loop (accumulates observations in reverse for O(n) runtime). -/
def runWasmObsAux (m : WasmModule) (fuel : Nat) (st : ExecState) (revObs : List WasmObsEvent) :
    ExecOutcomeObs :=
  match fuel with
  | 0 => .outOfFuel st.mem st.cost revObs.reverse
  | fuel' + 1 =>
    match stepWasmObs m st with
    | .cont st' evs => runWasmObsAux m fuel' st' (evs.reverse ++ revObs)
    | .halt vals mem cost evs => .ok vals mem cost (evs.reverse ++ revObs).reverse
    | .trap kind mem cost evs => .trap kind mem cost (evs.reverse ++ revObs).reverse

def runWasmObs (m : WasmModule) (fuel : Nat) (st : ExecState) : ExecOutcomeObs :=
  runWasmObsAux m fuel st []

/-- Find exported function index by exact name. -/
def findExportedFunc (m : WasmModule) (name : String) : Option Nat :=
  match m.exports.find? (fun e => e.name == name) with
  | some { desc := .func idx, .. } => some idx
  | _ => none

/-- Build initial execution state for calling function `fidx` with typed `args` and `initMem`. -/
def initExecState (m : WasmModule) (fidx : Nat) (args : List Val) (initMem : WasmMem) :
    Option ExecState :=
  match funcTypeOf? m fidx, m.codes[fidx]? with
  | some fty, some fb =>
    if args.map Val.typeOf == fty.params then
      let defaultLocs := fb.locals.flatMap (fun d => List.replicate d.count (Val.default d.ty))
      let resArity := fty.results.length
      some
        { mem := initMem
          cost := WasmCostVec.zero
          frames :=
            [{ locals := (args ++ defaultLocs).toArray
               resultArity := resArity
               labels := [{ kind := .func, arity := resArity, resultArity := resArity,
                            vals := [], rest := fb.body }] }] }
    else
      none
  | _, _ => none

/-- Execute an exported function on `m` with observations and cost tracking. -/
def execModuleObs (m : WasmModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) : ExecOutcomeObs :=
  match findExportedFunc m exportName with
  | none => .trap .invalidState initMem WasmCostVec.zero [.trap .invalidState]
  | some fidx =>
    match initExecState m fidx args initMem with
    | none => .trap .invalidState initMem WasmCostVec.zero [.trap .invalidState]
    | some st0 => runWasmObs m fuel st0

/-- Ordinary execution semantics derived by erasing observations from `execModuleObs`. -/
def execModule (m : WasmModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) : ExecOutcome :=
  eraseObs (execModuleObs m exportName args initMem fuel)

/-! ## 8. Proved Mathematical Laws -/

/-! ### 8.1 Cost Model Laws -/

theorem cost_zero_left (c : WasmCostVec) : WasmCostVec.zero.add c = c := by
  cases c
  simp [WasmCostVec.zero, WasmCostVec.add]

theorem cost_zero_right (c : WasmCostVec) : c.add WasmCostVec.zero = c := by
  cases c
  simp [WasmCostVec.zero, WasmCostVec.add]

theorem cost_add_assoc (a b c : WasmCostVec) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [WasmCostVec.add, Nat.add_assoc]

theorem WasmCostVec.le_refl (c : WasmCostVec) : c.le c :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem WasmCostVec.le_trans {a b c : WasmCostVec} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1,
   Nat.le_trans hab.2.2.2.2 hbc.2.2.2.2⟩

theorem WasmCostVec.le_add_right (a b : WasmCostVec) : a.le (a.add b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
   Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem finishCallFrame_cost_mono {mem : WasmMem} {c0 c : WasmCostVec}
    {carry : List Val} {callers : List CallFrame} {preObs : List WasmObsEvent}
    (hle : c0.le c) :
    c0.le (finishCallFrame mem c carry callers preObs).finalCost := by
  cases callers with
  | nil => exact hle
  | cons caller outer =>
    unfold finishCallFrame
    dsimp only
    cases caller.labels with
    | nil => exact hle
    | cons cl restCl => exact hle

private theorem execBranch_cost_mono {l : Nat} {curVals : List Val} {labels : List LabelFrame}
    {cf : CallFrame} {callers : List CallFrame} {mem : WasmMem} {c0 c : WasmCostVec}
    {preObs : List WasmObsEvent} (hle : c0.le c) :
    c0.le (execBranch l curVals labels cf callers mem c preObs).finalCost := by
  unfold execBranch
  cases labels[l]? with
  | none => exact hle
  | some target =>
    dsimp only
    split
    · exact hle
    · cases target.kind with
      | loop _ => exact hle
      | block =>
        dsimp only
        cases labels.drop (l + 1) with
        | nil => exact finishCallFrame_cost_mono hle
        | cons _ _ => exact hle
      | if_ =>
        dsimp only
        cases labels.drop (l + 1) with
        | nil => exact finishCallFrame_cost_mono hle
        | cons _ _ => exact hle
      | func => exact finishCallFrame_cost_mono hle

private theorem execLoad_cost_mono {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callers : List CallFrame}
    {restInstrs : List Instr} {ma : MemArg} {w : Nat} {conv : Nat → Val} :
    cost.le (execLoad mem cost cf lf restLabels callers restInstrs ma w conv).finalCost := by
  unfold execLoad
  cases lf.vals with
  | nil => exact WasmCostVec.le_refl cost
  | cons v vs =>
    dsimp only
    cases v with
    | i64 _ => exact WasmCostVec.le_refl cost
    | i32 addr =>
      dsimp only
      cases mem.loadBytesNat (addr.toNat + ma.offset) w with
      | ok _ => exact WasmCostVec.le_add_right cost _
      | error _ => exact WasmCostVec.le_add_right cost _

private theorem execStore32_cost_mono {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callers : List CallFrame}
    {restInstrs : List Instr} {ma : MemArg} {w : Nat} :
    cost.le (execStore32 mem cost cf lf restLabels callers restInstrs ma w).finalCost := by
  unfold execStore32
  cases lf.vals with
  | nil => exact WasmCostVec.le_refl cost
  | cons v1 r1 =>
    dsimp only
    cases v1 with
    | i64 _ => exact WasmCostVec.le_refl cost
    | i32 val =>
      cases r1 with
      | nil => exact WasmCostVec.le_refl cost
      | cons v2 r2 =>
        cases v2 with
        | i64 _ => exact WasmCostVec.le_refl cost
        | i32 addr =>
          dsimp only
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
          | ok _ => exact WasmCostVec.le_add_right cost _
          | error _ => exact WasmCostVec.le_add_right cost _

private theorem execStore64_cost_mono {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callers : List CallFrame}
    {restInstrs : List Instr} {ma : MemArg} {w : Nat} :
    cost.le (execStore64 mem cost cf lf restLabels callers restInstrs ma w).finalCost := by
  unfold execStore64
  cases lf.vals with
  | nil => exact WasmCostVec.le_refl cost
  | cons v1 r1 =>
    dsimp only
    cases v1 with
    | i32 _ => exact WasmCostVec.le_refl cost
    | i64 val =>
      cases r1 with
      | nil => exact WasmCostVec.le_refl cost
      | cons v2 r2 =>
        cases v2 with
        | i64 _ => exact WasmCostVec.le_refl cost
        | i32 addr =>
          dsimp only
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
          | ok _ => exact WasmCostVec.le_add_right cost _
          | error _ => exact WasmCostVec.le_add_right cost _

/-- Single-step cost monotonicity: every transition leaves cost >= pre-step cost. -/
theorem stepWasmObs_cost_mono (m : WasmModule) (st : ExecState) :
    st.cost.le (stepWasmObs m st).finalCost := by
  unfold stepWasmObs
  cases hfr : st.frames with
  | nil => exact WasmCostVec.le_refl _
  | cons cf callers =>
    dsimp only
    cases hlb : cf.labels with
    | nil => exact WasmCostVec.le_refl _
    | cons lf restLabels =>
      dsimp only
      cases hrest : lf.rest with
      | nil =>
        dsimp only
        split
        · exact WasmCostVec.le_refl _
        · cases restLabels with
          | nil => exact finishCallFrame_cost_mono (WasmCostVec.le_refl _)
          | cons _ _ => exact WasmCostVec.le_refl _
      | cons ins restInstrs =>
        dsimp only
        cases ins with
        | unreachable | nop | block _ _ | loop _ _ | memory_size | i32_const _ | i64_const _ =>
          exact WasmCostVec.le_add_right _ _
        | if_ _ _ _ =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v _ => dsimp only; cases v <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | br _ => exact execBranch_cost_mono (WasmCostVec.le_add_right _ _)
        | br_if _ =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v _ =>
            dsimp only
            cases v with
            | i64 _ => exact WasmCostVec.le_refl _
            | i32 c =>
              dsimp only
              split
              · exact execBranch_cost_mono (WasmCostVec.le_add_right _ _)
              · exact WasmCostVec.le_add_right _ _
        | return_ =>
          dsimp only
          split
          · exact WasmCostVec.le_refl _
          · exact finishCallFrame_cost_mono (WasmCostVec.le_add_right _ _)
        | call fidx =>
          dsimp only
          split
          · exact WasmCostVec.le_add_right _ _
          · cases funcTypeOf? m fidx <;> cases m.codes[fidx]? <;> dsimp only
            all_goals first
              | exact WasmCostVec.le_refl _
              | (split <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _)
        | drop =>
          cases lf.vals <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | select =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ => exact WasmCostVec.le_refl _
            | i32 _ =>
              cases r1 with
              | nil => exact WasmCostVec.le_refl _
              | cons _ r2 =>
                cases r2 <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | local_get idx =>
          dsimp only
          cases cf.locals[idx]? <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | local_set idx =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons _ _ =>
            dsimp only; split <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | local_tee idx =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons _ _ =>
            dsimp only; split <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
        | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
          exact execLoad_cost_mono
        | i32_store _ | i32_store8 _ | i32_store16 _ => exact execStore32_cost_mono
        | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ => exact execStore64_cost_mono
        | i32_eqz | i32_clz | i32_ctz | i32_popcnt | i64_extend_i32_s | i64_extend_i32_u
        | i32_extend8_s | i32_extend16_s =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v _ => dsimp only; cases v <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | i64_eqz | i64_clz | i64_ctz | i64_popcnt | i32_wrap_i64
        | i64_extend8_s | i64_extend16_s | i64_extend32_s =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v _ => dsimp only; cases v <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
        | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
        | i32_add | i32_sub | i32_mul | i32_and | i32_or | i32_xor
        | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ => exact WasmCostVec.le_refl _
            | i32 _ =>
              cases r1 with
              | nil => exact WasmCostVec.le_refl _
              | cons v2 _ => cases v2 <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ => exact WasmCostVec.le_refl _
            | i32 b =>
              cases r1 with
              | nil => exact WasmCostVec.le_refl _
              | cons v2 _ =>
                cases v2 with
                | i64 _ => exact WasmCostVec.le_refl _
                | i32 a =>
                  dsimp only
                  first
                    | (cases wasmDivS32 a b <;> exact WasmCostVec.le_add_right _ _)
                    | (cases wasmDivU32 a b <;> exact WasmCostVec.le_add_right _ _)
                    | (cases wasmRemS32 a b <;> exact WasmCostVec.le_add_right _ _)
                    | (cases wasmRemU32 a b <;> exact WasmCostVec.le_add_right _ _)
        | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
        | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
        | i64_add | i64_sub | i64_mul | i64_and | i64_or | i64_xor
        | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i32 _ => exact WasmCostVec.le_refl _
            | i64 _ =>
              cases r1 with
              | nil => exact WasmCostVec.le_refl _
              | cons v2 _ => cases v2 <;> first | exact WasmCostVec.le_refl _ | exact WasmCostVec.le_add_right _ _
        | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u =>
          cases lf.vals with
          | nil => exact WasmCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i32 _ => exact WasmCostVec.le_refl _
            | i64 b =>
              cases r1 with
              | nil => exact WasmCostVec.le_refl _
              | cons v2 _ =>
                cases v2 with
                | i32 _ => exact WasmCostVec.le_refl _
                | i64 a =>
                  dsimp only
                  first
                    | (cases wasmDivS64 a b <;> exact WasmCostVec.le_add_right _ _)
                    | (cases wasmDivU64 a b <;> exact WasmCostVec.le_add_right _ _)
                    | (cases wasmRemS64 a b <;> exact WasmCostVec.le_add_right _ _)
                    | (cases wasmRemU64 a b <;> exact WasmCostVec.le_add_right _ _)

/-- Multi-step cost monotonicity: final execution cost is always >= initial state cost. -/
theorem cost_monotone (m : WasmModule) (fuel : Nat) (st : ExecState) (revObs : List WasmObsEvent) :
    st.cost.le (runWasmObsAux m fuel st revObs).finalCost := by
  induction fuel generalizing st revObs with
  | zero => exact WasmCostVec.le_refl st.cost
  | succ fuel' ih =>
    unfold runWasmObsAux
    have hstep := stepWasmObs_cost_mono m st
    cases h : stepWasmObs m st with
    | cont st' evs =>
      rw [h] at hstep
      exact WasmCostVec.le_trans hstep (ih st' (evs.reverse ++ revObs))
    | halt vals mem cost evs =>
      rw [h] at hstep
      exact hstep
    | trap kind mem cost evs =>
      rw [h] at hstep
      exact hstep

/-! ### 8.2 Observation Erasure, Independence & Fuel Monotonicity Laws -/

/-- Erasing observations from `execModuleObs` yields the exact ordinary execution `execModule`. -/
theorem eraseObs_execModuleObs_eq_execModule (m : WasmModule) (exportName : String)
    (args : List Val) (initMem : WasmMem) (fuel : Nat) :
    eraseObs (execModuleObs m exportName args initMem fuel) =
      execModule m exportName args initMem fuel := rfl

/-- Observation independence: accumulated observation history NEVER influences control,
    values, memory, traps, or costs. -/
theorem runWasmObsAux_obs_independent (m : WasmModule) (fuel : Nat) (st : ExecState)
    (obs1 obs2 : List WasmObsEvent) :
    eraseObs (runWasmObsAux m fuel st obs1) = eraseObs (runWasmObsAux m fuel st obs2) := by
  induction fuel generalizing st obs1 obs2 with
  | zero => rfl
  | succ fuel' ih =>
    unfold runWasmObsAux
    cases stepWasmObs m st with
    | cont st' evs =>
      exact ih st' (evs.reverse ++ obs1) (evs.reverse ++ obs2)
    | halt _ _ _ _ => rfl
    | trap _ _ _ _ => rfl

/-- Determinism of `execModuleObs` (and hence `execModule`). -/
theorem execModuleObs_deterministic (m : WasmModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) {r1 r2 : ExecOutcomeObs}
    (h1 : execModuleObs m exportName args initMem fuel = r1)
    (h2 : execModuleObs m exportName args initMem fuel = r2) : r1 = r2 := by
  rw [← h1, ← h2]

/-- Fuel monotonicity for observed execution (`ok` outcomes). -/
theorem runWasmObsAux_fuel_mono_ok (m : WasmModule) (k k' : Nat) (st : ExecState)
    (revObs : List WasmObsEvent) (vals : List Val) (mem : WasmMem) (cost : WasmCostVec)
    (tr : List WasmObsEvent) (hle : k ≤ k')
    (hok : runWasmObsAux m k st revObs = .ok vals mem cost tr) :
    runWasmObsAux m k' st revObs = .ok vals mem cost tr := by
  induction k generalizing k' st revObs with
  | zero =>
    simp [runWasmObsAux] at hok
  | succ n ih =>
    cases k' with
    | zero => omega
    | succ n' =>
      unfold runWasmObsAux at hok ⊢
      cases hstep : stepWasmObs m st with
      | cont st' evs =>
        rw [hstep] at hok
        exact ih n' st' (evs.reverse ++ revObs) (Nat.le_of_succ_le_succ hle) hok
      | halt _ _ _ _ =>
        rw [hstep] at hok
        exact hok
      | trap _ _ _ _ =>
        rw [hstep] at hok
        cases hok

/-- Fuel monotonicity for observed execution (`trap` outcomes). -/
theorem runWasmObsAux_fuel_mono_trap (m : WasmModule) (k k' : Nat) (st : ExecState)
    (revObs : List WasmObsEvent) (kind : TrapKind) (mem : WasmMem) (cost : WasmCostVec)
    (tr : List WasmObsEvent) (hle : k ≤ k')
    (htrap : runWasmObsAux m k st revObs = .trap kind mem cost tr) :
    runWasmObsAux m k' st revObs = .trap kind mem cost tr := by
  induction k generalizing k' st revObs with
  | zero =>
    simp [runWasmObsAux] at htrap
  | succ n ih =>
    cases k' with
    | zero => omega
    | succ n' =>
      unfold runWasmObsAux at htrap ⊢
      cases hstep : stepWasmObs m st with
      | cont st' evs =>
        rw [hstep] at htrap
        exact ih n' st' (evs.reverse ++ revObs) (Nat.le_of_succ_le_succ hle) htrap
      | halt _ _ _ _ =>
        rw [hstep] at htrap
        cases htrap
      | trap _ _ _ _ =>
        rw [hstep] at htrap
        exact htrap

/-- Top-level fuel monotonicity for `execModule`: halting (`ok` or `trap`) at fuel `k`
    yields the exact same outcome at any `k' >= k`. -/
theorem execModule_fuel_mono (m : WasmModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) {k k' : Nat} (hle : k ≤ k') :
    (∀ vals mem cost,
      execModule m exportName args initMem k = .ok vals mem cost →
      execModule m exportName args initMem k' = .ok vals mem cost) ∧
    (∀ kind mem cost,
      execModule m exportName args initMem k = .trap kind mem cost →
      execModule m exportName args initMem k' = .trap kind mem cost) := by
  constructor
  · intro vals mem cost hok
    unfold execModule execModuleObs at hok ⊢
    cases hfind : findExportedFunc m exportName with
    | none => rw [hfind] at hok; simp [eraseObs] at hok
    | some fidx =>
      rw [hfind] at hok
      dsimp only at hok ⊢
      cases hinit : initExecState m fidx args initMem with
      | none => rw [hinit] at hok; simp [eraseObs] at hok
      | some st0 =>
        rw [hinit] at hok
        dsimp only at hok ⊢
        cases hrun : runWasmObs m k st0 with
        | ok vs mm cc tr =>
          rw [hrun] at hok; simp [eraseObs] at hok
          rcases hok with ⟨rfl, rfl, rfl⟩
          have h' := runWasmObsAux_fuel_mono_ok m k k' st0 [] vs mm cc tr hle hrun
          simp [runWasmObs, h', eraseObs]
        | trap _ _ _ _ => rw [hrun] at hok; simp [eraseObs] at hok
        | outOfFuel _ _ _ => rw [hrun] at hok; simp [eraseObs] at hok
  · intro kind mem cost htrap
    unfold execModule execModuleObs at htrap ⊢
    cases hfind : findExportedFunc m exportName with
    | none => rw [hfind] at htrap; exact htrap
    | some fidx =>
      rw [hfind] at htrap
      dsimp only at htrap ⊢
      cases hinit : initExecState m fidx args initMem with
      | none => rw [hinit] at htrap; exact htrap
      | some st0 =>
        rw [hinit] at htrap
        dsimp only at htrap ⊢
        cases hrun : runWasmObs m k st0 with
        | ok _ _ _ _ => rw [hrun] at htrap; simp [eraseObs] at htrap
        | trap tk mm cc tr =>
          rw [hrun] at htrap; simp [eraseObs] at htrap
          rcases htrap with ⟨rfl, rfl, rfl⟩
          have h' := runWasmObsAux_fuel_mono_trap m k k' st0 [] tk mm cc tr hle hrun
          simp [runWasmObs, h', eraseObs]
        | outOfFuel _ _ _ => rw [hrun] at htrap; simp [eraseObs] at htrap

/-! ### 8.3 Trap & Edge-Case Arithmetic / Memory Laws -/

theorem exec_div_zero_traps (a32 : BitVec 32) (a64 : BitVec 64) :
    wasmDivS32 a32 0#32 = .error .intDivByZero ∧
    wasmDivU32 a32 0#32 = .error .intDivByZero ∧
    wasmRemS32 a32 0#32 = .error .intDivByZero ∧
    wasmRemU32 a32 0#32 = .error .intDivByZero ∧
    wasmDivS64 a64 0#64 = .error .intDivByZero ∧
    wasmDivU64 a64 0#64 = .error .intDivByZero ∧
    wasmRemS64 a64 0#64 = .error .intDivByZero ∧
    wasmRemU64 a64 0#64 = .error .intDivByZero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [wasmDivS32, wasmDivU32, wasmRemS32, wasmRemU32,
                   wasmDivS64, wasmDivU64, wasmRemS64, wasmRemU64]

theorem exec_i32_div_s_min_neg1_traps :
    wasmDivS32 INT32_MIN_BV NEG1_32_BV = .error .intOverflow := rfl

theorem exec_i32_rem_s_min_neg1_zero :
    wasmRemS32 INT32_MIN_BV NEG1_32_BV = .ok 0#32 := rfl

theorem exec_i64_div_s_min_neg1_traps :
    wasmDivS64 INT64_MIN_BV NEG1_64_BV = .error .intOverflow := rfl

theorem exec_i64_rem_s_min_neg1_zero :
    wasmRemS64 INT64_MIN_BV NEG1_64_BV = .ok 0#64 := rfl

theorem exec_oob_load_traps (mem : WasmMem) (addr : BitVec 32) (ma : MemArg) (w : Nat)
    (hoob : mem.byteLen < addr.toNat + ma.offset + w) :
    mem.loadBytesNat (addr.toNat + ma.offset) w = .error .memOutOfBounds := by
  unfold WasmMem.loadBytesNat WasmMem.byteLen at *
  have hnot : ¬ (addr.toNat + ma.offset + w ≤ mem.bytes.size) := by omega
  simp [hnot]

theorem exec_oob_store_traps (mem : WasmMem) (addr : BitVec 32) (ma : MemArg) (w v : Nat)
    (hoob : mem.byteLen < addr.toNat + ma.offset + w) :
    mem.storeBytesNat (addr.toNat + ma.offset) w v = .error .memOutOfBounds := by
  unfold WasmMem.storeBytesNat WasmMem.byteLen at *
  have hnot : ¬ (addr.toNat + ma.offset + w ≤ mem.bytes.size) := by omega
  simp [hnot]

/-! ### 8.4 Canonical LEB128 & Binary Module Round-Trip Laws -/

private theorem uint8_ofNat_toNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem decodeU32LebAux_encodeU32LebGo :
    ∀ (step : Nat) (acc n : Nat) (rest : List UInt8),
      step ≤ 4 →
      n < 2 ^ (32 - 7 * step) →
      (step = 0 ∨ n > 0) →
      decodeU32LebAux step acc (encodeU32LebGo (4 - step) n ++ rest) =
        .ok (acc + n * 2 ^ (7 * step), rest) := by
  intro step
  -- Prove by explicit finite case split on step ∈ {0,1,2,3,4} (reverse order so recursive calls use prior cases)
  have h4 : ∀ acc n rest, n < 16 → n > 0 →
      decodeU32LebAux 4 acc (encodeU32LebGo 0 n ++ rest) = .ok (acc + n * 2 ^ 28, rest) := by
    intro acc n rest hlt hpos
    unfold encodeU32LebGo
    simp only [List.cons_append, List.nil_append]
    rw [decodeU32LebAux.eq_def]
    have hmod : n % 128 = n := Nat.mod_eq_of_lt (by omega)
    have hbyte : (UInt8.ofNat (n % 128)).toNat = n := by rw [hmod]; exact uint8_ofNat_toNat_lt (by omega)
    simp only [hbyte]
    have h1 : ¬ (n ≥ 128) := by omega
    have h2 : ¬ (n == 0) = true := by simp; omega
    have h3 : ¬ (n ≥ 16) := by omega
    simp [h1, h2, h3]
  have h3 : ∀ acc n rest, n < 2 ^ 11 → n > 0 →
      decodeU32LebAux 3 acc (encodeU32LebGo 1 n ++ rest) = .ok (acc + n * 2 ^ 21, rest) := by
    intro acc n rest hlt hpos
    unfold encodeU32LebGo
    by_cases hsmall : n < 128
    · simp only [hsmall, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeU32LebAux.eq_def]
      have hbyte : (UInt8.ofNat n).toNat = n := uint8_ofNat_toNat_lt (by omega)
      simp [hbyte, hsmall, Nat.ne_of_gt hpos]
    · simp only [hsmall, ↓reduceIte, List.cons_append]
      rw [decodeU32LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := uint8_ofNat_toNat_lt (by omega)
      have hge : ¬ (n % 128 + 128 < 128) := by omega
      simp only [hbyte, hge, ↓reduceIte, Nat.add_sub_cancel]
      have hrec := h4 (acc + n % 128 * 2 ^ 21) (n / 128) rest (by omega) (by omega)
      rw [hrec]
      have hval : acc + n % 128 * 2 ^ 21 + n / 128 * 2 ^ 28 = acc + n * 2 ^ 21 := by omega
      rw [hval]; rfl
  have h2 : ∀ acc n rest, n < 2 ^ 18 → n > 0 →
      decodeU32LebAux 2 acc (encodeU32LebGo 2 n ++ rest) = .ok (acc + n * 2 ^ 14, rest) := by
    intro acc n rest hlt hpos
    unfold encodeU32LebGo
    by_cases hsmall : n < 128
    · simp only [hsmall, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeU32LebAux.eq_def]
      have hbyte : (UInt8.ofNat n).toNat = n := uint8_ofNat_toNat_lt (by omega)
      simp [hbyte, hsmall, Nat.ne_of_gt hpos]
    · simp only [hsmall, ↓reduceIte, List.cons_append]
      rw [decodeU32LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := uint8_ofNat_toNat_lt (by omega)
      have hge : ¬ (n % 128 + 128 < 128) := by omega
      simp only [hbyte, hge, ↓reduceIte, Nat.add_sub_cancel]
      have hrec := h3 (acc + n % 128 * 2 ^ 14) (n / 128) rest (by omega) (by omega)
      rw [hrec]
      have hval : acc + n % 128 * 2 ^ 14 + n / 128 * 2 ^ 21 = acc + n * 2 ^ 14 := by omega
      rw [hval]; rfl
  have h1 : ∀ acc n rest, n < 2 ^ 25 → n > 0 →
      decodeU32LebAux 1 acc (encodeU32LebGo 3 n ++ rest) = .ok (acc + n * 2 ^ 7, rest) := by
    intro acc n rest hlt hpos
    unfold encodeU32LebGo
    by_cases hsmall : n < 128
    · simp only [hsmall, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeU32LebAux.eq_def]
      have hbyte : (UInt8.ofNat n).toNat = n := uint8_ofNat_toNat_lt (by omega)
      simp [hbyte, hsmall, Nat.ne_of_gt hpos]
    · simp only [hsmall, ↓reduceIte, List.cons_append]
      rw [decodeU32LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := uint8_ofNat_toNat_lt (by omega)
      have hge : ¬ (n % 128 + 128 < 128) := by omega
      simp only [hbyte, hge, ↓reduceIte, Nat.add_sub_cancel]
      have hrec := h2 (acc + n % 128 * 2 ^ 7) (n / 128) rest (by omega) (by omega)
      rw [hrec]
      have hval : acc + n % 128 * 2 ^ 7 + n / 128 * 2 ^ 14 = acc + n * 2 ^ 7 := by omega
      rw [hval]; rfl
  intro acc n rest hstep hlt hpos
  match step with
  | 0 =>
    change decodeU32LebAux 0 acc (encodeU32LebGo 4 n ++ rest) = .ok (acc + n * 1, rest)
    unfold encodeU32LebGo
    by_cases hsmall : n < 128
    · simp only [hsmall, ↓reduceIte, List.cons_append, List.nil_append]
      rw [decodeU32LebAux.eq_def]
      have hbyte : (UInt8.ofNat n).toNat = n := uint8_ofNat_toNat_lt (by omega)
      simp [hbyte, hsmall]
    · simp only [hsmall, ↓reduceIte, List.cons_append]
      rw [decodeU32LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := uint8_ofNat_toNat_lt (by omega)
      have hge : ¬ (n % 128 + 128 < 128) := by omega
      simp only [hbyte, hge, ↓reduceIte, Nat.add_sub_cancel]
      have hrec := h1 (acc + n % 128 * 1) (n / 128) rest (by omega) (by omega)
      rw [hrec]
      have hval : acc + n % 128 * 1 + n / 128 * 2 ^ 7 = acc + n * 1 := by omega
      rw [hval]; rfl
  | 1 => exact h1 acc n rest hlt (by rcases hpos with h | h <;> omega)
  | 2 => exact h2 acc n rest hlt (by rcases hpos with h | h <;> omega)
  | 3 => exact h3 acc n rest hlt (by rcases hpos with h | h <;> omega)
  | 4 => exact h4 acc n rest hlt (by rcases hpos with h | h <;> omega)
  | _ + 5 => omega

/-- Canonical unsigned 32-bit LEB128 round-trip theorem. -/
theorem decodeU32Leb_encodeU32Leb (n : Nat) (h : n < 2 ^ 32) (rest : List UInt8) :
    decodeU32Leb (encodeU32Leb n ++ rest) = .ok (n, rest) := by
  unfold decodeU32Leb encodeU32Leb
  have hr := decodeU32LebAux_encodeU32LebGo 0 0 n rest (by omega) h (Or.inl rfl)
  simpa using hr

/-- General inductive helper for canonical signed LEB128 round-trip (`i32`: `maxStep=4, W=32`; `i64`: `maxStep=9, W=64`). -/
private theorem int_ediv_emod_128 (x : Int) :
    x = 128 * (x.ediv 128) + ((x.emod 128).toNat : Int) := by
  have hmod_nonneg : 0 ≤ x.emod 128 := Int.emod_nonneg x (by omega)
  have hconv : ((x.emod 128).toNat : Int) = x.emod 128 := Int.toNat_of_nonneg hmod_nonneg
  rw [hconv]
  have h : x.emod 128 + 128 * x.ediv 128 = x := Int.emod_add_mul_ediv x 128
  omega

private theorem int_emod_128_lt (x : Int) : (x.emod 128).toNat < 128 := by
  have h1 : 0 ≤ x.emod 128 := Int.emod_nonneg x (by omega)
  have h2 : x.emod 128 < 128 := Int.emod_lt_of_pos x (by omega)
  omega

private theorem int_pow_add7 (m : Nat) : (2 ^ (m + 7) : Int) = 128 * (2 ^ m : Int) := by
  have h1 : (2 : Int) ^ (m + 7) = (2 : Int) ^ m * (2 : Int) ^ 7 := Int.pow_add 2 m 7
  have h2 : (2 : Int) ^ 7 = 128 := rfl
  rw [h1, h2, Int.mul_comm]

private theorem int_ofNat_pow_add7 (m : Nat) :
    Int.ofNat (2 ^ (m + 7)) = 128 * Int.ofNat (2 ^ m) := by
  have hnat : 2 ^ (m + 7) = 128 * 2 ^ m := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hnat]
  change ((128 * 2 ^ m : Nat) : Int) = (128 : Int) * ((2 ^ m : Nat) : Int)
  exact Int.natCast_mul 128 (2 ^ m)

private theorem decodeI32LebAux_encodeSignedLebGo (step : Nat) (hstep : step ≤ 4) :
    ∀ (acc val : Int) (prevSign : Bool) (rest : List UInt8),
      -(2 ^ (31 - 7 * step) : Int) ≤ val →
      val < (2 ^ (31 - 7 * step) : Int) →
      (step = 0 ∨ (prevSign = false ∧ val ≠ 0) ∨ (prevSign = true ∧ val ≠ -1)) →
      decodeI32LebAux step acc prevSign (encodeSignedLebGo (4 - step) val ++ rest) =
        .ok (BitVec.ofInt 32 (acc + val * Int.ofNat (2 ^ (7 * step))), rest) := by
  obtain ⟨k, hk⟩ : ∃ k, 4 - step = k := ⟨4 - step, rfl⟩
  induction k generalizing step with
  | zero =>
    have h4 : step = 4 := by omega
    subst h4
    intro acc val prevSign rest hlo hhi hcanon
    have hlist : encodeSignedLebGo 0 val ++ rest = UInt8.ofNat (val.emod 128).toNat :: rest := rfl
    rw [hlist, decodeI32LebAux.eq_def]
    dsimp only
    have hmod_lt := int_emod_128_lt val
    have hbyte : (UInt8.ofNat (val.emod 128).toNat).toNat = (val.emod 128).toNat :=
      uint8_ofNat_toNat_lt (by omega)
    simp only [hbyte]
    have hdecomp := int_ediv_emod_128 val
    generalize hb : (val.emod 128).toNat = b at hmod_lt hdecomp ⊢
    generalize hq : val.ediv 128 = q at hdecomp
    have hbn_lt_128 : ¬ (b ≥ 128) := by omega
    have hrange : (-8 : Int) ≤ val ∧ val < 8 := by omega
    have hcases : (val ≥ 0 ∧ b < 8 ∧ (b : Int) = val) ∨
                  (val < 0 ∧ b ≥ 120 ∧ (b : Int) - 128 = val) := by
      omega
    rcases hcases with ⟨hv0, hbn, heq⟩ | ⟨hv0, hbn, heq⟩
    · have hno_ov : ¬ ((b == 0 && !prevSign) || (b == 127 && prevSign)) = true := by
        rcases hcanon with h | ⟨hp, hne⟩ | ⟨hp, hne⟩
        · omega
        · simp only [hp, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false, beq_iff_eq]; omega
        · simp only [hp, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or, beq_iff_eq]; omega
      simp only [hbn_lt_128, hno_ov, hbn, ↓reduceIte, Bool.false_eq_true]
      change Except.ok (BitVec.ofInt 32 (acc + (b : Int) * Int.ofNat (2 ^ 28)), rest) =
             Except.ok (BitVec.ofInt 32 (acc + val * Int.ofNat (2 ^ 28)), rest)
      rw [heq]
    · have hno_ov : ¬ ((b == 0 && !prevSign) || (b == 127 && prevSign)) = true := by
        rcases hcanon with h | ⟨hp, hne⟩ | ⟨hp, hne⟩
        · omega
        · simp only [hp, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false, beq_iff_eq]; omega
        · simp only [hp, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or, beq_iff_eq]; omega
      have hnot8 : ¬ (b < 8) := by omega
      simp only [hbn_lt_128, hno_ov, hnot8, hbn, ↓reduceIte, Bool.false_eq_true]
      change Except.ok (BitVec.ofInt 32 (acc + ((b : Int) - 128) * Int.ofNat (2 ^ 28)), rest) =
             Except.ok (BitVec.ofInt 32 (acc + val * Int.ofNat (2 ^ 28)), rest)
      rw [heq]
  | succ k' ih =>
    intro acc val prevSign rest hlo hhi hcanon
    have hstep_lt : step < 4 := by omega
    have h4sub : 4 - step = k' + 1 := hk
    rw [h4sub]
    have hdecomp := int_ediv_emod_128 val
    have hblt := int_emod_128_lt val
    generalize hb : (val.emod 128).toNat = b at hdecomp hblt
    generalize hq : val.ediv 128 = q at hdecomp
    by_cases hterm : ((q == 0 && decide (b < 64)) || (q == -1 && decide (b ≥ 64))) = true
    · have hlist : encodeSignedLebGo (k' + 1) val ++ rest = UInt8.ofNat b :: rest := by
        conv => lhs; unfold encodeSignedLebGo
        dsimp only
        rw [hb, hq]
        simp [hterm]
      rw [hlist, decodeI32LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat b).toNat = b := uint8_ofNat_toNat_lt (by omega)
      have hge4 : ¬ (step ≥ 4) := by omega
      have hno_ov : ¬ (step > 0 && ((b == 0 && !prevSign) || (b == 127 && prevSign))) = true := by
        rcases hcanon with h | ⟨hp, hne⟩ | ⟨hp, hne⟩
        · subst h; simp
        · simp only [hp, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
                     Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          intro ⟨_, hb0⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
          rcases hterm with ⟨hq0, _⟩ | ⟨hqm1, _⟩ <;> omega
        · simp only [hp, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or,
                     Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          intro ⟨_, hb127⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
          rcases hterm with ⟨hq0, _⟩ | ⟨hqm1, _⟩ <;> omega
      have hcontrib : (if b < 64 then (b : Int) else (b : Int) - 128) = val := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
        rcases hterm with ⟨hq0, hlt64⟩ | ⟨hqm1, hge64⟩
        · simp only [hlt64, ↓reduceIte]; omega
        · have : ¬ (b < 64) := by omega
          simp only [this, ↓reduceIte]; omega
      simp only [hbyte, hge4, hblt, hno_ov, ↓reduceIte, Bool.false_eq_true]
      change Except.ok (BitVec.ofInt 32 (acc + (if b < 64 then (b : Int) else (b : Int) - 128) * Int.ofNat (2 ^ (7 * step))), rest) =
             Except.ok (BitVec.ofInt 32 (acc + val * Int.ofNat (2 ^ (7 * step))), rest)
      rw [hcontrib]
    · have hlist : encodeSignedLebGo (k' + 1) val ++ rest =
          UInt8.ofNat (b + 128) :: (encodeSignedLebGo k' q ++ rest) := by
        conv => lhs; unfold encodeSignedLebGo
        dsimp only
        rw [hb, hq]
        simp [hterm]
      rw [hlist, decodeI32LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat (b + 128)).toNat = b + 128 := uint8_ofNat_toNat_lt (by omega)
      have hge4 : ¬ (step ≥ 4) := by omega
      have hge128 : ¬ (b + 128 < 128) := by omega
      simp only [hbyte, hge4, hge128, ↓reduceIte, Nat.add_sub_cancel]
      have hnext_canon : (step + 1 = 0 ∨ (decide (b ≥ 64) = false ∧ q ≠ 0) ∨ (decide (b ≥ 64) = true ∧ q ≠ -1)) := by
        by_cases h64 : b < 64
        · right; left
          refine ⟨by simp; omega, ?_⟩
          intro hq0
          apply hterm
          simp [hq0, h64]
        · right; right
          refine ⟨by simp; omega, ?_⟩
          intro hqm1
          apply hterm
          simp [hqm1]; omega
      have hpow_shift : 31 - 7 * step = (31 - 7 * (step + 1)) + 7 := by omega
      have hpow_eq : (2 ^ (31 - 7 * step) : Int) = 128 * (2 ^ (31 - 7 * (step + 1)) : Int) := by
        rw [hpow_shift]; exact int_pow_add7 _
      have hq_lo : -(2 ^ (31 - 7 * (step + 1)) : Int) ≤ q := by omega
      have hq_hi : q < (2 ^ (31 - 7 * (step + 1)) : Int) := by omega
      have hrec := ih (step + 1) (by omega) (by omega)
        (acc + Int.ofNat b * Int.ofNat (2 ^ (7 * step))) q (decide (b ≥ 64)) rest
        hq_lo hq_hi hnext_canon
      have h7 : 7 * (step + 1) = 7 * step + 7 := by omega
      have hpow7 : Int.ofNat (2 ^ (7 * (step + 1))) = 128 * Int.ofNat (2 ^ (7 * step)) := by
        rw [h7]; exact int_ofNat_pow_add7 _
      have halg : acc + Int.ofNat b * Int.ofNat (2 ^ (7 * step)) + q * Int.ofNat (2 ^ (7 * (step + 1))) =
                  acc + val * Int.ofNat (2 ^ (7 * step)) := by
        rw [hpow7, hdecomp]
        have hbn : (b : Int) = Int.ofNat b := rfl
        rw [hbn]
        have : (128 * q + Int.ofNat b) * Int.ofNat (2 ^ (7 * step)) =
               Int.ofNat b * Int.ofNat (2 ^ (7 * step)) + q * (128 * Int.ofNat (2 ^ (7 * step))) := by
          rw [Int.add_mul, Int.mul_comm (128 : Int) q, Int.mul_assoc]
          omega
        omega
      have hk_eq : 4 - (step + 1) = k' := by omega
      rw [hk_eq] at hrec
      rw [hrec, halg]

/-- Canonical signed 32-bit LEB128 round-trip theorem. -/
theorem decodeI32Leb_encodeI32Leb (v : BitVec 32) (rest : List UInt8) :
    decodeI32Leb (encodeI32Leb v ++ rest) = .ok (v, rest) := by
  unfold decodeI32Leb encodeI32Leb
  have hlo : -(2 ^ 31 : Int) ≤ v.toInt := by
    have := BitVec.le_toInt (x := v); simpa using this
  have hhi : v.toInt < (2 ^ 31 : Int) := by
    have := BitVec.toInt_lt (x := v); simpa using this
  have hr := decodeI32LebAux_encodeSignedLebGo 0 (by omega) 0 v.toInt false rest hlo hhi (Or.inl rfl)
  simpa [BitVec.ofInt_toInt] using hr

private theorem decodeI64LebAux_encodeSignedLebGo (step : Nat) (hstep : step ≤ 9) :
    ∀ (acc val : Int) (prevSign : Bool) (rest : List UInt8),
      -(2 ^ (63 - 7 * step) : Int) ≤ val →
      val < (2 ^ (63 - 7 * step) : Int) →
      (step = 0 ∨ (prevSign = false ∧ val ≠ 0) ∨ (prevSign = true ∧ val ≠ -1)) →
      decodeI64LebAux step acc prevSign (encodeSignedLebGo (9 - step) val ++ rest) =
        .ok (BitVec.ofInt 64 (acc + val * Int.ofNat (2 ^ (7 * step))), rest) := by
  obtain ⟨k, hk⟩ : ∃ k, 9 - step = k := ⟨9 - step, rfl⟩
  induction k generalizing step with
  | zero =>
    have h9 : step = 9 := by omega
    subst h9
    intro acc val prevSign rest hlo hhi hcanon
    have hlist : encodeSignedLebGo 0 val ++ rest = UInt8.ofNat (val.emod 128).toNat :: rest := rfl
    rw [hlist, decodeI64LebAux.eq_def]
    dsimp only
    have hrange : (-1 : Int) ≤ val ∧ val < 1 := by omega
    rcases (show val = 0 ∨ val = -1 by omega) with rfl | rfl
    · have h0 : (UInt8.ofNat ((0 : Int).emod 128).toNat).toNat = 0 := rfl
      simp only [h0]
      have hno_ov : ¬ ((0 == 0 && !prevSign) || (0 == 127 && prevSign)) = true := by
        rcases hcanon with h | ⟨hp, hne⟩ | ⟨hp, hne⟩
        · omega
        · exact absurd rfl hne
        · simp [hp]
      simp only [hno_ov, ↓reduceIte, Bool.false_eq_true]
      simp
    · have hm1 : (UInt8.ofNat ((-1 : Int).emod 128).toNat).toNat = 127 := rfl
      simp only [hm1]
      have hno_ov : ¬ ((127 == 0 && !prevSign) || (127 == 127 && prevSign)) = true := by
        rcases hcanon with h | ⟨hp, hne⟩ | ⟨hp, hne⟩
        · omega
        · simp [hp]
        · exact absurd rfl hne
      simp only [hno_ov, ↓reduceIte, Bool.false_eq_true]
      simp
      apply congrArg (BitVec.ofInt 64); omega
  | succ k' ih =>
    intro acc val prevSign rest hlo hhi hcanon
    have hstep_lt : step < 9 := by omega
    have h9sub : 9 - step = k' + 1 := hk
    rw [h9sub]
    have hdecomp := int_ediv_emod_128 val
    have hblt := int_emod_128_lt val
    generalize hb : (val.emod 128).toNat = b at hdecomp hblt
    generalize hq : val.ediv 128 = q at hdecomp
    by_cases hterm : ((q == 0 && decide (b < 64)) || (q == -1 && decide (b ≥ 64))) = true
    · have hlist : encodeSignedLebGo (k' + 1) val ++ rest = UInt8.ofNat b :: rest := by
        conv => lhs; unfold encodeSignedLebGo
        dsimp only
        rw [hb, hq]
        simp [hterm]
      rw [hlist, decodeI64LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat b).toNat = b := uint8_ofNat_toNat_lt (by omega)
      have hge9 : ¬ (step ≥ 9) := by omega
      have hno_ov : ¬ (step > 0 && ((b == 0 && !prevSign) || (b == 127 && prevSign))) = true := by
        rcases hcanon with h | ⟨hp, hne⟩ | ⟨hp, hne⟩
        · subst h; simp
        · simp only [hp, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
                     Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          intro ⟨_, hb0⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
          rcases hterm with ⟨hq0, _⟩ | ⟨hqm1, _⟩ <;> omega
        · simp only [hp, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or,
                     Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          intro ⟨_, hb127⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
          rcases hterm with ⟨hq0, _⟩ | ⟨hqm1, _⟩ <;> omega
      have hcontrib : (if b < 64 then (b : Int) else (b : Int) - 128) = val := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hterm
        rcases hterm with ⟨hq0, hlt64⟩ | ⟨hqm1, hge64⟩
        · simp only [hlt64, ↓reduceIte]; omega
        · have : ¬ (b < 64) := by omega
          simp only [this, ↓reduceIte]; omega
      simp only [hbyte, hge9, hblt, hno_ov, ↓reduceIte, Bool.false_eq_true]
      change Except.ok (BitVec.ofInt 64 (acc + (if b < 64 then (b : Int) else (b : Int) - 128) * Int.ofNat (2 ^ (7 * step))), rest) =
             Except.ok (BitVec.ofInt 64 (acc + val * Int.ofNat (2 ^ (7 * step))), rest)
      rw [hcontrib]
    · have hlist : encodeSignedLebGo (k' + 1) val ++ rest =
          UInt8.ofNat (b + 128) :: (encodeSignedLebGo k' q ++ rest) := by
        conv => lhs; unfold encodeSignedLebGo
        dsimp only
        rw [hb, hq]
        simp [hterm]
      rw [hlist, decodeI64LebAux.eq_def]
      dsimp only
      have hbyte : (UInt8.ofNat (b + 128)).toNat = b + 128 := uint8_ofNat_toNat_lt (by omega)
      have hge9 : ¬ (step ≥ 9) := by omega
      have hge128 : ¬ (b + 128 < 128) := by omega
      simp only [hbyte, hge9, hge128, ↓reduceIte, Nat.add_sub_cancel]
      have hnext_canon : (step + 1 = 0 ∨ (decide (b ≥ 64) = false ∧ q ≠ 0) ∨ (decide (b ≥ 64) = true ∧ q ≠ -1)) := by
        by_cases h64 : b < 64
        · right; left
          refine ⟨by simp; omega, ?_⟩
          intro hq0; apply hterm; simp [hq0, h64]
        · right; right
          refine ⟨by simp; omega, ?_⟩
          intro hqm1; apply hterm; simp [hqm1]; omega
      have hpow_shift : 63 - 7 * step = (63 - 7 * (step + 1)) + 7 := by omega
      have hpow_eq : (2 ^ (63 - 7 * step) : Int) = 128 * (2 ^ (63 - 7 * (step + 1)) : Int) := by
        rw [hpow_shift]; exact int_pow_add7 _
      have hq_lo : -(2 ^ (63 - 7 * (step + 1)) : Int) ≤ q := by omega
      have hq_hi : q < (2 ^ (63 - 7 * (step + 1)) : Int) := by omega
      have hrec := ih (step + 1) (by omega) (by omega)
        (acc + Int.ofNat b * Int.ofNat (2 ^ (7 * step))) q (decide (b ≥ 64)) rest
        hq_lo hq_hi hnext_canon
      have h7 : 7 * (step + 1) = 7 * step + 7 := by omega
      have hpow7 : Int.ofNat (2 ^ (7 * (step + 1))) = 128 * Int.ofNat (2 ^ (7 * step)) := by
        rw [h7]; exact int_ofNat_pow_add7 _
      have halg : acc + Int.ofNat b * Int.ofNat (2 ^ (7 * step)) + q * Int.ofNat (2 ^ (7 * (step + 1))) =
                  acc + val * Int.ofNat (2 ^ (7 * step)) := by
        rw [hpow7, hdecomp]
        have hbn : (b : Int) = Int.ofNat b := rfl
        rw [hbn]
        have : (128 * q + Int.ofNat b) * Int.ofNat (2 ^ (7 * step)) =
               Int.ofNat b * Int.ofNat (2 ^ (7 * step)) + q * (128 * Int.ofNat (2 ^ (7 * step))) := by
          rw [Int.add_mul, Int.mul_comm (128 : Int) q, Int.mul_assoc]; omega
        omega
      have hk_eq : 9 - (step + 1) = k' := by omega
      rw [hk_eq] at hrec
      rw [hrec, halg]

/-- Canonical signed 64-bit LEB128 round-trip theorem. -/
theorem decodeI64Leb_encodeI64Leb (v : BitVec 64) (rest : List UInt8) :
    decodeI64Leb (encodeI64Leb v ++ rest) = .ok (v, rest) := by
  unfold decodeI64Leb encodeI64Leb
  have hlo : -(2 ^ 63 : Int) ≤ v.toInt := by
    have := BitVec.le_toInt (x := v); simpa using this
  have hhi : v.toInt < (2 ^ 63 : Int) := by
    have := BitVec.toInt_lt (x := v); simpa using this
  have hr := decodeI64LebAux_encodeSignedLebGo 0 (by omega) 0 v.toInt false rest hlo hhi (Or.inl rfl)
  simpa [BitVec.ofInt_toInt] using hr

/-! ### 8.5 Encodable Module & Full `decodeModule (encodeModule m) = .ok m` Round-Trip -/

/- Predicate characterizing canonical encodability of instructions (`u32` immediates `< 2^32`). -/
mutual
def Instr.Encodable : Instr → Prop
  | .block _ body => InstrsEncodable body
  | .loop _ body => InstrsEncodable body
  | .if_ _ tb none => InstrsEncodable tb
  | .if_ _ tb (some eb) => InstrsEncodable tb ∧ InstrsEncodable eb
  | .br l | .br_if l | .call l | .local_get l | .local_set l | .local_tee l => l < 2 ^ 32
  | .i32_load m | .i64_load m
  | .i32_load8_s m | .i32_load8_u m | .i32_load16_s m | .i32_load16_u m
  | .i64_load8_s m | .i64_load8_u m | .i64_load16_s m | .i64_load16_u m
  | .i64_load32_s m | .i64_load32_u m
  | .i32_store m | .i64_store m
  | .i32_store8 m | .i32_store16 m
  | .i64_store8 m | .i64_store16 m | .i64_store32 m => m.align < 2 ^ 32 ∧ m.offset < 2 ^ 32
  | _ => True

def InstrsEncodable : List Instr → Prop
  | [] => True
  | i :: rest => i.Encodable ∧ InstrsEncodable rest
end

def FuncBody.Encodable (fb : FuncBody) : Prop :=
  fb.locals.length < 2 ^ 32 ∧
  (∀ d ∈ fb.locals, d.count < 2 ^ 32) ∧
  InstrsEncodable fb.body ∧
  (encodeFuncBodyPayload fb).length < 2 ^ 32

def WasmModule.Encodable (m : WasmModule) : Prop :=
  m.types.length < 2 ^ 32 ∧
  (∀ ft ∈ m.types, ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32) ∧
  (encodeVec encodeFuncType m.types).length < 2 ^ 32 ∧
  m.funcs.length < 2 ^ 32 ∧
  (∀ f ∈ m.funcs, f < 2 ^ 32) ∧
  (encodeVec encodeU32Leb m.funcs).length < 2 ^ 32 ∧
  (∀ lim, m.memory = some lim →
    lim.minPages < 2 ^ 32 ∧ lim.maxPages < 2 ^ 32 ∧
    (encodeVec encodeMemLimits [lim]).length < 2 ^ 32) ∧
  m.exports.length < 2 ^ 32 ∧
  (∀ e ∈ m.exports, e.name.toUTF8.toList.length < 2 ^ 32 ∧ e.desc.index < 2 ^ 32 ∧
    String.fromUTF8? (ByteArray.mk e.name.toUTF8.toList.toArray) = some e.name) ∧
  (encodeVec encodeExport m.exports).length < 2 ^ 32 ∧
  m.codes.length < 2 ^ 32 ∧
  (∀ fb ∈ m.codes, fb.Encodable) ∧
  (encodeVec encodeFuncBody m.codes).length < 2 ^ 32

private theorem decodeValType_encodeValType (t : ValType) (rest : List UInt8) :
    decodeValType (encodeValType t :: rest) = .ok (t, rest) := by
  cases t <;> rfl

private theorem decodeBlockType_encodeBlockType (bt : BlockType) (rest : List UInt8) :
    decodeBlockType (encodeBlockType bt :: rest) = .ok (bt, rest) := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

private theorem decodeMemArg_encodeMemArg (m : MemArg) (ha : m.align < 2 ^ 32) (ho : m.offset < 2 ^ 32)
    (rest : List UInt8) :
    decodeMemArg (encodeMemArg m ++ rest) = .ok (m, rest) := by
  unfold decodeMemArg encodeMemArg
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb m.align ha]
  simp only [bind, Except.bind]
  rw [decodeU32Leb_encodeU32Leb m.offset ho]
  rfl

private theorem takeExact_append (xs rest : List UInt8) :
    takeExact xs.length (xs ++ rest) = .ok (xs, rest) := by
  simp [takeExact]

private theorem decodeVecN_encode {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Except DecodeErr (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = .ok (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8),
      (∀ x ∈ xs, P x) →
      decodeVecN dec xs.length (xs.flatMap enc ++ rest) = .ok (xs, rest) := by
  intro xs
  induction xs with
  | nil =>
    intro rest _
    rfl
  | cons x xs ih =>
    intro rest hall
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeVecN]
    rw [hitem x (xs.flatMap enc ++ rest) (hall x List.mem_cons_self)]
    simp only [bind, Except.bind]
    rw [ih rest (fun y hy => hall y (List.mem_cons_of_mem x hy))]
    rfl

private theorem decodeVec_encode {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Except DecodeErr (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = .ok (x, rest))
    (xs : List α) (rest : List UInt8) (hlen : xs.length < 2 ^ 32) (hall : ∀ x ∈ xs, P x) :
    decodeVec dec (encodeVec enc xs ++ rest) = .ok (xs, rest) := by
  unfold decodeVec encodeVec
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb xs.length hlen]
  simp only [bind, Except.bind]
  exact decodeVecN_encode enc dec P hitem xs rest hall

private theorem encodeInstr_len_pos : ∀ i : Instr, 1 ≤ (encodeInstr i).length := by
  intro i
  cases i with
  | if_ _ _ e => cases e <;> simp [encodeInstr]
  | _ => simp [encodeInstr]

private theorem takeExact_self (xs : List UInt8) :
    takeExact xs.length xs = .ok (xs, []) := by
  simp [takeExact]

private theorem decodeInstrs_block (fuel' : Nat) (allowElse : Bool) (rest : List UInt8) :
    decodeInstrs (fuel' + 1) allowElse (0x02 :: rest) =
      (do let (bt, r1) ← decodeBlockType rest
          let (body, _, r2) ← decodeInstrs fuel' false r1
          let (more, endedElse, r3) ← decodeInstrs fuel' allowElse r2
          return (.block bt body :: more, endedElse, r3)) := rfl

private theorem decodeInstrs_loop (fuel' : Nat) (allowElse : Bool) (rest : List UInt8) :
    decodeInstrs (fuel' + 1) allowElse (0x03 :: rest) =
      (do let (bt, r1) ← decodeBlockType rest
          let (body, _, r2) ← decodeInstrs fuel' false r1
          let (more, endedElse, r3) ← decodeInstrs fuel' allowElse r2
          return (.loop bt body :: more, endedElse, r3)) := rfl

private theorem decodeInstrs_if (fuel' : Nat) (allowElse : Bool) (rest : List UInt8) :
    decodeInstrs (fuel' + 1) allowElse (0x04 :: rest) =
      (do let (bt, r1) ← decodeBlockType rest
          let (thenBody, hasElse, r2) ← decodeInstrs fuel' true r1
          let (elseOpt, r3) : Option (List Instr) × List UInt8 ←
            if hasElse then do
              let (eb, _, rElse) ← decodeInstrs fuel' false r2
              pure (some eb, rElse)
            else
              pure (none, r2)
          let (more, endedElse, r4) ← decodeInstrs fuel' allowElse r3
          return (.if_ bt thenBody elseOpt :: more, endedElse, r4)) := rfl

private theorem decodeInstrs_simple (fuel' : Nat) (allowElse : Bool) (op : UInt8) (rest : List UInt8)
    (h1 : op ≠ 0x0B) (h2 : op ≠ 0x05) (h3 : op ≠ 0x02) (h4 : op ≠ 0x03) (h5 : op ≠ 0x04) :
    decodeInstrs (fuel' + 1) allowElse (op :: rest) =
      (do let (ins, r1) ← decodeSimpleInstr op rest
          let (more, endedElse, r2) ← decodeInstrs fuel' allowElse r1
          return (ins :: more, endedElse, r2)) := by
  conv => lhs; unfold decodeInstrs
  split <;> simp_all

private theorem decodeInstrs_simple_ok (fuel' : Nat) (allowElse : Bool) (op : UInt8)
    (ins : Instr) (bytes r1 : List UInt8)
    (h1 : op ≠ 0x0B) (h2 : op ≠ 0x05) (h3 : op ≠ 0x02) (h4 : op ≠ 0x03) (h5 : op ≠ 0x04)
    (hs : decodeSimpleInstr op bytes = .ok (ins, r1)) :
    decodeInstrs (fuel' + 1) allowElse (op :: bytes) =
      (do let (more, endedElse, r2) ← decodeInstrs fuel' allowElse r1
          return (ins :: more, endedElse, r2)) := by
  rw [decodeInstrs_simple fuel' allowElse op bytes h1 h2 h3 h4 h5, hs]
  rfl

private theorem decodeInstrs_encodeInstrs_gen :
    ∀ (n : Nat) (xs : List Instr) (fuel : Nat) (allowElse : Bool) (term : UInt8) (rest : List UInt8),
      (encodeInstrs xs).length = n →
      InstrsEncodable xs →
      (term = 0x0B ∨ (allowElse = true ∧ term = 0x05)) →
      (encodeInstrs xs).length + 1 ≤ fuel →
      decodeInstrs fuel allowElse (encodeInstrs xs ++ term :: rest) =
        .ok (xs, term == 0x05, rest) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih xs fuel allowElse term rest hlen henc hterm hfuel
  cases xs with
  | nil =>
    cases fuel with
    | zero => simp [encodeInstrs] at hfuel
    | succ fuel' =>
      simp only [encodeInstrs, List.nil_append]
      rcases hterm with rfl | ⟨ha, rfl⟩
      · simp [decodeInstrs]
      · simp [decodeInstrs, ha]
  | cons i more =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeInstrs, List.append_assoc] at hlen hfuel ⊢
      rcases henc with ⟨hi_enc, hmore_enc⟩
      have hlen_i : 1 ≤ (encodeInstr i).length := encodeInstr_len_pos i
      have hmore_lt : (encodeInstrs more).length < n := by
        simp only [List.length_append] at hlen; omega
      have hmore_fuel : (encodeInstrs more).length + 1 ≤ fuel' := by
        simp only [List.length_append] at hfuel; omega
      have hih_more := ih (encodeInstrs more).length hmore_lt more fuel' allowElse term rest
        rfl hmore_enc hterm hmore_fuel
      cases i with
      | block bt body =>
        simp only [encodeInstr, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
        have hbody_lt : (encodeInstrs body).length < n := by
          simp only [List.length_cons, List.length_append] at hlen; omega
        have hbody_fuel : (encodeInstrs body).length + 1 ≤ fuel' := by
          simp only [List.length_cons, List.length_append] at hfuel; omega
        rw [decodeInstrs_block, decodeBlockType_encodeBlockType bt]
        simp only [bind, Except.bind]
        rw [ih (encodeInstrs body).length hbody_lt body fuel' false 0x0B
              (encodeInstrs more ++ term :: rest) rfl hi_enc (Or.inl rfl) hbody_fuel]
        dsimp only [bind, Except.bind]
        rw [hih_more]
        rfl
      | loop bt body =>
        simp only [encodeInstr, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
        have hbody_lt : (encodeInstrs body).length < n := by
          simp only [List.length_cons, List.length_append] at hlen; omega
        have hbody_fuel : (encodeInstrs body).length + 1 ≤ fuel' := by
          simp only [List.length_cons, List.length_append] at hfuel; omega
        rw [decodeInstrs_loop, decodeBlockType_encodeBlockType bt]
        simp only [bind, Except.bind]
        rw [ih (encodeInstrs body).length hbody_lt body fuel' false 0x0B
              (encodeInstrs more ++ term :: rest) rfl hi_enc (Or.inl rfl) hbody_fuel]
        dsimp only [bind, Except.bind]
        rw [hih_more]
        rfl
      | if_ bt tb elseOpt =>
        cases elseOpt with
        | none =>
          simp only [encodeInstr, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
          have htb_lt : (encodeInstrs tb).length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have htb_fuel : (encodeInstrs tb).length + 1 ≤ fuel' := by
            simp only [List.length_cons, List.length_append] at hfuel; omega
          rw [decodeInstrs_if, decodeBlockType_encodeBlockType bt]
          simp only [bind, Except.bind]
          rw [ih (encodeInstrs tb).length htb_lt tb fuel' true 0x0B
                (encodeInstrs more ++ term :: rest) rfl hi_enc (Or.inl rfl) htb_fuel]
          dsimp only [bind, Except.bind]
          have hne : ((0x0B : UInt8) == 0x05) = false := rfl
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hih_more]
        | some eb =>
          rcases hi_enc with ⟨htb_enc, heb_enc⟩
          simp only [encodeInstr, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
          have htb_lt : (encodeInstrs tb).length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have htb_fuel : (encodeInstrs tb).length + 1 ≤ fuel' := by
            simp only [List.length_cons, List.length_append] at hfuel; omega
          have heb_lt : (encodeInstrs eb).length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have heb_fuel : (encodeInstrs eb).length + 1 ≤ fuel' := by
            simp only [List.length_cons, List.length_append] at hfuel; omega
          rw [decodeInstrs_if, decodeBlockType_encodeBlockType bt]
          simp only [bind, Except.bind]
          rw [ih (encodeInstrs tb).length htb_lt tb fuel' true 0x05
                (encodeInstrs eb ++ 0x0B :: (encodeInstrs more ++ term :: rest))
                rfl htb_enc (Or.inr ⟨rfl, rfl⟩) htb_fuel]
          dsimp only [bind, Except.bind]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih (encodeInstrs eb).length heb_lt eb fuel' false 0x0B
                (encodeInstrs more ++ term :: rest) rfl heb_enc (Or.inl rfl) heb_fuel]
          dsimp only [bind, Except.bind]
          simp only [pure, Except.pure, hih_more]
      | br l | br_if l | call l | local_get l | local_set l | local_tee l =>
        simp only [encodeInstr, List.cons_append, List.nil_append]
        rw [decodeInstrs_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstr; dsimp only; rw [decodeU32Leb_encodeU32Leb l hi_enc]; rfl), hih_more]
        rfl
      | i32_load m | i64_load m
      | i32_load8_s m | i32_load8_u m | i32_load16_s m | i32_load16_u m
      | i64_load8_s m | i64_load8_u m | i64_load16_s m | i64_load16_u m
      | i64_load32_s m | i64_load32_u m
      | i32_store m | i64_store m
      | i32_store8 m | i32_store16 m
      | i64_store8 m | i64_store16 m | i64_store32 m =>
        simp only [encodeInstr, List.cons_append, List.nil_append]
        rw [decodeInstrs_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstr; dsimp only; rw [decodeMemArg_encodeMemArg m hi_enc.1 hi_enc.2]; rfl), hih_more]
        rfl
      | i32_const v =>
        simp only [encodeInstr, List.cons_append, List.nil_append]
        rw [decodeInstrs_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstr; dsimp only; rw [decodeI32Leb_encodeI32Leb v]; rfl), hih_more]
        rfl
      | i64_const v =>
        simp only [encodeInstr, List.cons_append, List.nil_append]
        rw [decodeInstrs_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstr; dsimp only; rw [decodeI64Leb_encodeI64Leb v]; rfl), hih_more]
        rfl
      | memory_size =>
        simp only [encodeInstr, List.cons_append, List.nil_append]
        rw [decodeInstrs_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl, hih_more]
        rfl
      | unreachable | nop | return_ | drop | select
      | i32_eqz | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
      | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
      | i64_eqz | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
      | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
      | i32_clz | i32_ctz | i32_popcnt | i32_add | i32_sub | i32_mul
      | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u
      | i32_and | i32_or | i32_xor | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
      | i64_clz | i64_ctz | i64_popcnt | i64_add | i64_sub | i64_mul
      | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u
      | i64_and | i64_or | i64_xor | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr
      | i32_wrap_i64 | i64_extend_i32_s | i64_extend_i32_u
      | i32_extend8_s | i32_extend16_s | i64_extend8_s | i64_extend16_s | i64_extend32_s =>
        simp only [encodeInstr, List.cons_append, List.nil_append]
        rw [decodeInstrs_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl, hih_more]
        rfl

private theorem decodeFuncBody_encodeFuncBody (fb : FuncBody) (h : fb.Encodable) (rest : List UInt8) :
    decodeFuncBody (encodeFuncBody fb ++ rest) = .ok (fb, rest) := by
  rcases h with ⟨hlocLen, hlocCnt, hbodyEnc, hpayLen⟩
  unfold decodeFuncBody encodeFuncBody
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb _ hpayLen]
  simp only [bind, Except.bind]
  rw [takeExact_append]
  dsimp only
  unfold encodeFuncBodyPayload
  rw [List.append_assoc]
  have hdecLoc : decodeVec decodeLocalDecl (encodeVec encodeLocalDecl fb.locals ++ (encodeInstrs fb.body ++ [0x0B])) =
      .ok (fb.locals, encodeInstrs fb.body ++ [0x0B]) := by
    apply decodeVec_encode encodeLocalDecl decodeLocalDecl (fun d => d.count < 2 ^ 32)
    · intro d r hc
      unfold decodeLocalDecl encodeLocalDecl
      rw [List.append_assoc, decodeU32Leb_encodeU32Leb d.count hc]
      simp only [bind, Except.bind, List.cons_append, List.nil_append]
      rw [decodeValType_encodeValType]
      rfl
    · exact hlocLen
    · exact hlocCnt
  rw [hdecLoc]
  dsimp only
  have hlen : (encodeInstrs fb.body).length + 1 ≤ (encodeInstrs fb.body ++ [0x0B]).length := by simp
  have hdi := decodeInstrs_encodeInstrs_gen (encodeInstrs fb.body).length fb.body
    (encodeInstrs fb.body ++ [0x0B]).length false 0x0B [] rfl hbodyEnc (Or.inl rfl) hlen
  rw [hdi]
  rfl

private theorem decodeFuncType_encodeFuncType (ft : FuncType)
    (hp : ft.params.length < 2 ^ 32) (hr : ft.results.length < 2 ^ 32) (rest : List UInt8) :
    decodeFuncType (encodeFuncType ft ++ rest) = .ok (ft, rest) := by
  unfold decodeFuncType encodeFuncType
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have h1 : decodeVec decodeValType
      (encodeVec (fun t => [encodeValType t]) ft.params ++ (encodeVec (fun t => [encodeValType t]) ft.results ++ rest)) =
      .ok (ft.params, encodeVec (fun t => [encodeValType t]) ft.results ++ rest) := by
    apply decodeVec_encode _ decodeValType (fun _ => True)
    · intro t r _; exact decodeValType_encodeValType t r
    · exact hp
    · intro _ _; trivial
  rw [h1]; simp only [bind, Except.bind]
  have h2 : decodeVec decodeValType (encodeVec (fun t => [encodeValType t]) ft.results ++ rest) =
      .ok (ft.results, rest) := by
    apply decodeVec_encode _ decodeValType (fun _ => True)
    · intro t r _; exact decodeValType_encodeValType t r
    · exact hr
    · intro _ _; trivial
  rw [h2]; rfl

private theorem decodeMemLimits_encodeMemLimits (lim : MemLimits)
    (hmin : lim.minPages < 2 ^ 32) (hmax : lim.maxPages < 2 ^ 32) (rest : List UInt8) :
    decodeMemLimits (encodeMemLimits lim ++ rest) = .ok (lim, rest) := by
  unfold decodeMemLimits encodeMemLimits
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  change (do let (minP, r1) ← decodeU32Leb (encodeU32Leb lim.minPages ++ (encodeU32Leb lim.maxPages ++ rest))
             let (maxP, r2) ← decodeU32Leb r1
             return (({ minPages := minP, maxPages := maxP } : MemLimits), r2)) = .ok (lim, rest)
  rw [decodeU32Leb_encodeU32Leb lim.minPages hmin]
  simp only [bind, Except.bind]
  rw [decodeU32Leb_encodeU32Leb lim.maxPages hmax]
  rfl

private theorem decodeExport_encodeExport (e : Export)
    (hlistLen : e.name.toUTF8.toList.length < 2 ^ 32) (hidx : e.desc.index < 2 ^ 32)
    (hutf8 : String.fromUTF8? (ByteArray.mk e.name.toUTF8.toList.toArray) = some e.name)
    (rest : List UInt8) :
    decodeExport (encodeExport e ++ rest) = .ok (e, rest) := by
  cases e with
  | mk name desc =>
    unfold decodeExport encodeExport encodeName
    cases desc with
    | func idx =>
      simp only [ExportDesc.index] at hidx
      simp only [List.append_assoc]
      unfold decodeName
      rw [decodeU32Leb_encodeU32Leb _ hlistLen]
      simp only [bind, Except.bind]
      rw [takeExact_append]
      simp only [hutf8, pure, Except.pure, List.cons_append, List.nil_append]
      rw [decodeU32Leb_encodeU32Leb idx hidx]
    | mem idx =>
      simp only [ExportDesc.index] at hidx
      simp only [List.append_assoc]
      unfold decodeName
      rw [decodeU32Leb_encodeU32Leb _ hlistLen]
      simp only [bind, Except.bind]
      rw [takeExact_append]
      simp only [hutf8, pure, Except.pure, List.cons_append, List.nil_append]
      rw [decodeU32Leb_encodeU32Leb idx hidx]

/-- Canonical binary module round-trip theorem: every encodable `wasm_int` module
    encodes to canonical bytes that decode identically back to `m`. -/
theorem decodeModule_encodeModule (m : WasmModule) (h : m.Encodable) :
    decodeModule (encodeModule m) = .ok m := by
  rcases h with ⟨htLen, htAll, htSecLen, hfLen, hfAll, hfSecLen, hmem,
                 heLen, heAll, heSecLen, hcLen, hcAll, hcSecLen⟩
  unfold decodeModule encodeModule
  have hprefix : WASM_MAGIC ++ WASM_VERSION ++ encodeTypeSec m ++ encodeFuncSec m ++
      encodeMemSec m ++ encodeExportSec m ++ encodeCodeSec m =
      0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (encodeTypeSec m ++ (encodeFuncSec m ++ (encodeMemSec m ++ (encodeExportSec m ++ encodeCodeSec m)))) := by
    simp [WASM_MAGIC, WASM_VERSION, List.append_assoc]
  rw [hprefix]
  have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (encodeTypeSec m ++ (encodeFuncSec m ++ (encodeMemSec m ++ (encodeExportSec m ++ encodeCodeSec m))))).length < 8) := by
    simp
  simp only [hlen8, ↓reduceIte]
  change decodeSections 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
    (encodeTypeSec m ++ (encodeFuncSec m ++ (encodeMemSec m ++ (encodeExportSec m ++ encodeCodeSec m)))) = .ok m
  -- Step through the 5 optional sections in ascending order (1 -> 3 -> 5 -> 7 -> 10)
  have stepCode : ∀ (fuel prev : Nat) (acc : WasmModule),
      1 ≤ fuel → prev < 10 →
      acc = { m with codes := [] } →
      decodeSections fuel prev acc (encodeCodeSec m) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hcodes : m.codes with
    | nil =>
      have hcs : encodeCodeSec m = [] := by simp [encodeCodeSec, hcodes]
      rw [hcs, decodeSections, hacc]
      cases m; simp_all
    | cons c cs =>
      have hcs : encodeCodeSec m = encodeSection 10 (encodeVec encodeFuncBody m.codes) := by
        simp [encodeCodeSec, hcodes]
      rw [hcs]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold decodeSections
        have hnotle : ¬ ((10 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        have hleb := decodeU32Leb_encodeU32Leb _ hcSecLen (encodeVec encodeFuncBody m.codes)
        rw [hleb]
        simp only [bind, Except.bind]
        rw [takeExact_self]
        dsimp only
        have hdec : decodeVec decodeFuncBody (encodeVec encodeFuncBody m.codes) = .ok (m.codes, []) := by
          have := decodeVec_encode encodeFuncBody decodeFuncBody FuncBody.Encodable
            (fun fb r hfb => decodeFuncBody_encodeFuncBody fb hfb r) m.codes [] hcLen hcAll
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeSections]
        rw [hacc]; cases m; rfl
  have stepExport : ∀ (fuel prev : Nat) (acc : WasmModule),
      2 ≤ fuel → prev < 7 →
      acc = { m with exports := [], codes := [] } →
      decodeSections fuel prev acc (encodeExportSec m ++ encodeCodeSec m) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hexp : m.exports with
    | nil =>
      have hes : encodeExportSec m = [] := by simp [encodeExportSec, hexp]
      rw [hes, List.nil_append]
      apply stepCode fuel prev acc (by omega) (by omega)
      rw [hacc]; cases m; simp_all
    | cons e es =>
      have hes : encodeExportSec m = encodeSection 7 (encodeVec encodeExport m.exports) := by
        simp [encodeExportSec, hexp]
      rw [hes]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSections
        have hnotle : ¬ ((7 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ heSecLen]
        simp only [bind, Except.bind]
        rw [takeExact_append]
        dsimp only
        have hdec : decodeVec decodeExport (encodeVec encodeExport m.exports) = .ok (m.exports, []) := by
          have := decodeVec_encode encodeExport decodeExport
            (fun ex => ex.name.toUTF8.toList.length < 2 ^ 32 ∧ ex.desc.index < 2 ^ 32 ∧
                       String.fromUTF8? (ByteArray.mk ex.name.toUTF8.toList.toArray) = some ex.name)
            (fun ex r hex => decodeExport_encodeExport ex hex.1 hex.2.1 hex.2.2 r) m.exports [] heLen heAll
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepCode fuel' 7 { acc with exports := m.exports } (by omega) (by omega)
        rw [hacc]
  have stepMem : ∀ (fuel prev : Nat) (acc : WasmModule),
      3 ≤ fuel → prev < 5 →
      acc = { m with memory := none, exports := [], codes := [] } →
      decodeSections fuel prev acc (encodeMemSec m ++ (encodeExportSec m ++ encodeCodeSec m)) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hmemCase : m.memory with
    | none =>
      have hms : encodeMemSec m = [] := by simp [encodeMemSec, hmemCase]
      rw [hms, List.nil_append]
      apply stepExport fuel prev acc (by omega) (by omega)
      rw [hacc]; cases m; simp_all
    | some lim =>
      have hms : encodeMemSec m = encodeSection 5 (encodeVec encodeMemLimits [lim]) := by
        simp [encodeMemSec, hmemCase]
      rw [hms]
      rcases hmem lim hmemCase with ⟨hmin, hmax, hmSecLen⟩
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSections
        have hnotle : ¬ ((5 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hmSecLen]
        simp only [bind, Except.bind]
        rw [takeExact_append]
        dsimp only
        have hdec : decodeVec decodeMemLimits (encodeVec encodeMemLimits [lim]) = .ok ([lim], []) := by
          have := decodeVec_encode encodeMemLimits decodeMemLimits
            (fun l => l.minPages < 2 ^ 32 ∧ l.maxPages < 2 ^ 32)
            (fun l r hl => decodeMemLimits_encodeMemLimits l hl.1 hl.2 r)
            [lim] [] (by simp) (by intro l hl; simp at hl; subst hl; exact ⟨hmin, hmax⟩)
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepExport fuel' 5 { acc with memory := some lim } (by omega) (by omega)
        rw [hacc]; cases m; simp_all
  have stepFunc : ∀ (fuel prev : Nat) (acc : WasmModule),
      4 ≤ fuel → prev < 3 →
      acc = { m with funcs := [], memory := none, exports := [], codes := [] } →
      decodeSections fuel prev acc (encodeFuncSec m ++ (encodeMemSec m ++ (encodeExportSec m ++ encodeCodeSec m))) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hfs : m.funcs with
    | nil =>
      have hfs0 : encodeFuncSec m = [] := by simp [encodeFuncSec, hfs]
      rw [hfs0, List.nil_append]
      apply stepMem fuel prev acc (by omega) (by omega)
      rw [hacc]; cases m; simp_all
    | cons f fs =>
      have hfs0 : encodeFuncSec m = encodeSection 3 (encodeVec encodeU32Leb m.funcs) := by
        simp [encodeFuncSec, hfs]
      rw [hfs0]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSections
        have hnotle : ¬ ((3 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hfSecLen]
        simp only [bind, Except.bind]
        rw [takeExact_append]
        dsimp only
        have hdec : decodeVec decodeU32Leb (encodeVec encodeU32Leb m.funcs) = .ok (m.funcs, []) := by
          have := decodeVec_encode encodeU32Leb decodeU32Leb (fun x => x < 2 ^ 32)
            (fun x r hx => decodeU32Leb_encodeU32Leb x hx r) m.funcs [] hfLen hfAll
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepMem fuel' 3 { acc with funcs := m.funcs } (by omega) (by omega)
        rw [hacc]
  -- Finally handle optional type section (id = 1)
  cases hts : m.types with
  | nil =>
    have hts0 : encodeTypeSec m = [] := by simp [encodeTypeSec, hts]
    rw [hts0, List.nil_append]
    apply stepFunc 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
      (by omega) (by omega)
    cases m; simp_all
  | cons t ts =>
    have hts0 : encodeTypeSec m = encodeSection 1 (encodeVec encodeFuncType m.types) := by
      simp [encodeTypeSec, hts]
    rw [hts0]
    unfold encodeSection
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    conv => lhs; unfold decodeSections
    have hnotle : ¬ ((1 : UInt8).toNat ≤ 0) := by decide
    simp only [hnotle, ↓reduceIte]
    rw [decodeU32Leb_encodeU32Leb _ htSecLen]
    simp only [bind, Except.bind]
    rw [takeExact_append]
    dsimp only
    have hdec : decodeVec decodeFuncType (encodeVec encodeFuncType m.types) = .ok (m.types, []) := by
      have := decodeVec_encode encodeFuncType decodeFuncType
        (fun ft => ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32)
        (fun ft r hft => decodeFuncType_encodeFuncType ft hft.1 hft.2 r) m.types [] htLen htAll
      simpa using this
    rw [hdec]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply stepFunc 5 1 { types := m.types, funcs := [], memory := none, exports := [], codes := [] }
      (by omega) (by omega)
    cases m; rfl

/-! ### 8.6 Explicit Negative Rejection Theorems -/

/-- Any non-empty trailing bytes appended after section 10 (`code`) are strictly rejected. -/
theorem decode_rejects_trailing_bytes (fuel : Nat) (acc : WasmModule) (b : UInt8) (rest : List UInt8) :
    (decodeSections fuel 10 acc (b :: rest)).isOk = false := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold decodeSections
    dsimp only
    split <;> first | rfl | (split <;> first | rfl | omega)

/-- Shared memory declarations (`flags` bit 1 set, e.g. `0x03`) are strictly rejected. -/
theorem decode_rejects_shared_memory (flags : UInt8) (rest : List UInt8)
    (hshared : (flags &&& 0x02) != 0) :
    decodeMemLimits (flags :: rest) = .error .sharedMemoryForbidden := by
  unfold decodeMemLimits
  simp [hshared]

/-- Import sections (section ID 2) are strictly rejected in `wasm_int`. -/
theorem decode_rejects_imports (payload : List UInt8) :
    decodeModule (WASM_MAGIC ++ WASM_VERSION ++ (0x02 :: payload)) =
      .error .forbiddenImportSection := by
  unfold decodeModule WASM_MAGIC WASM_VERSION
  simp [decodeSections]

/-- Float instructions (`f32.const`, `f64.const`, `f32.add`, etc.) and float types are strictly rejected. -/
theorem decode_rejects_floats (rest : List UInt8) :
    decodeSimpleInstr 0x43 rest = .error (.floatForbidden 0x43) ∧
    decodeSimpleInstr 0x44 rest = .error (.floatForbidden 0x44) ∧
    decodeSimpleInstr 0x92 rest = .error (.floatForbidden 0x92) ∧
    decodeValType (0x7D :: rest) = .error (.floatForbidden 0x7D) ∧
    decodeValType (0x7C :: rest) = .error (.floatForbidden 0x7C) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- SIMD prefix (`0xFD`) and `v128` (`0x7B`) are strictly rejected in `wasm_int`. -/
theorem decode_rejects_simd (rest : List UInt8) :
    decodeSimpleInstr 0xFD rest = .error .simdForbidden ∧
    decodeValType (0x7B :: rest) = .error .simdForbidden ∧
    decodeBlockType (0x7B :: rest) = .error .simdForbidden := by
  refine ⟨rfl, rfl, rfl⟩

/-- `memory.grow` (`0x40` in instruction position) is strictly rejected in `wasm_int`. -/
theorem decode_rejects_memory_grow (rest : List UInt8) :
    decodeSimpleInstr 0x40 rest = .error .memoryGrowForbidden := rfl

/-- Overlong LEB128 and non-canonical sign-extension LEB128 encodings are strictly rejected. -/
theorem decode_rejects_noncanonical_leb :
    decodeU32Leb [0x80, 0x00] = .error .overlongLeb ∧
    decodeI32Leb [0x80, 0x00] = .error .overlongLeb ∧
    decodeI32Leb [0xFF, 0x7F] = .error .overlongLeb ∧
    decodeI32Leb [0x80, 0x80, 0x80, 0x80, 0x08] = .error .nonCanonicalLeb ∧
    decodeI64Leb [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02] =
      .error .nonCanonicalLeb := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [decodeU32Leb, decodeU32LebAux, decodeI32Leb, decodeI32LebAux,
                  decodeI64Leb, decodeI64LebAux]

/-- Start, table, global, element, data sections, atomics, and `call_indirect` are strictly rejected. -/
theorem decode_rejects_forbidden_features (rest : List UInt8) :
    decodeModule (WASM_MAGIC ++ WASM_VERSION ++ (0x04 :: rest)) = .error .forbiddenTableSection ∧
    decodeModule (WASM_MAGIC ++ WASM_VERSION ++ (0x06 :: rest)) = .error .forbiddenGlobalSection ∧
    decodeModule (WASM_MAGIC ++ WASM_VERSION ++ (0x08 :: rest)) = .error .forbiddenStartSection ∧
    decodeModule (WASM_MAGIC ++ WASM_VERSION ++ (0x0B :: rest)) = .error .forbiddenDataSection ∧
    decodeSimpleInstr 0x11 rest = .error .callIndirectForbidden ∧
    decodeSimpleInstr 0xFE rest = .error .atomicsForbidden := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals (unfold decodeModule WASM_MAGIC WASM_VERSION; simp [decodeSections])

end WrelaTargets.Isa.Wasm
