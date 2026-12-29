/-
  WrelaTargets.Isa.WasmSimd: Tier 0B conservative extension of `WrelaTargets.Isa.Wasm`
  modeling the `wasm_simd128` integer-only SIMD profile.

  CRITICAL CONSERVATIVE-EXTENSION GUARANTEE:
  This module imports `WrelaTargets.Isa.Wasm` without modifying a single byte of
  `Wasm.lean` or `WrelaCore`, mechanically preserving `core_kernel_id` and every
  scalar `wasm_int` receipt's `target_cone_id` whenever only SIMD definitions
  change.

  Includes:
  1. `ValTypeSimd` (`i32 | i64 | v128` with `v128 := BitVec 128` little-endian lanes),
     strictly forbidding `v128` in exported function signatures (host ABI stays scalar).
  2. Integer `wasm_simd128` opcode set (18 vector instructions under
     prefix `0xFD` + canonical u32 LEB sub-opcode) plus all 102 scalar `wasm_int`
     instructions, `v128` locals, `select`/`drop` on `v128`, and internal `v128` calls.
  3. Strict rejection of floating-point SIMD, relaxed SIMD (`subOp >= 0x100`),
     unsupported SIMD sub-opcodes, out-of-range lane indices (`>= 4` for `i32x4`,
     `>= 2` for `i64x2`), bad alignment (`align > 4`), shared memory, atomics,
     `memory.grow`, imports, start, tables, scalar floats, and `v128` exports.
  4. Single authoritative small-step execution + observation + cost semantics
     (`stepSimdObs` / `execSimdModuleObs` / `execSimdModule`) recording exact
     16-byte intervals `[ea, ea + 16)` (`memLoad16`/`memStore16`) and versioned
     `WasmSimdCostVec` with a dedicated `simd` axis.
  5. Complete formal proof suite: conservative scalar embedding
     (`conservative_scalar_embed`), lane/bitwise algebraic laws, 16-byte
     little-endian memory round-trip (`readV128_writeV128`), canonical binary
     round-trip (`decodeSimdModule_encodeSimdModule`), negative rejection theorems,
     observation erasure/independence, determinism, fuel monotonicity, and cost
     monotonicity/additivity.
-/

import WrelaTargets.Isa.Wasm

namespace WrelaTargets.Isa.WasmSimd

open WrelaTargets.Isa.Wasm

/-! ## 1. Profile Constants, Types, AST & Scalar Embedding -/

/-- Version identifier for the `wasm_simd128` cost model. -/
def WASM_SIMD_COST_MODEL_VERSION : Nat := 1

/-- Version identifier for the `wasm_simd128` observation model. -/
def WASM_SIMD_OBS_MODEL_VERSION : Nat := 1

/-- Byte width of a `v128` vector register (16 bytes = 128 bits). -/
def V128_BYTE_WIDTH : Nat := 16

/-- Natural log2 alignment ceiling for `v128.load` / `v128.store` (`2^4 = 16`). -/
def V128_NAT_ALIGN : Nat := 4

/-- `wasm_simd128` value types: scalar `i32`/`i64` plus 128-bit integer vector `v128`. -/
inductive ValTypeSimd where
  | i32
  | i64
  | v128
  deriving DecidableEq, BEq, Repr

def ValTypeSimd.isScalar : ValTypeSimd → Bool
  | .i32  => true
  | .i64  => true
  | .v128 => false

def ValTypeSimd.ofScalar : ValType → ValTypeSimd
  | .i32 => .i32
  | .i64 => .i64

/-- Runtime values in `wasm_simd128` (`v128` uses exact little-endian `BitVec 128`). -/
inductive ValSimd where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  | v128 (v : BitVec 128)
  deriving DecidableEq, BEq, Repr

def ValSimd.typeOf : ValSimd → ValTypeSimd
  | .i32 _  => .i32
  | .i64 _  => .i64
  | .v128 _ => .v128

def ValSimd.default : ValTypeSimd → ValSimd
  | .i32  => .i32 0#32
  | .i64  => .i64 0#64
  | .v128 => .v128 0#128

def ValSimd.ofScalar : Val → ValSimd
  | .i32 v => .i32 v
  | .i64 v => .i64 v

/-- Structured block result type in `wasm_simd128` (0 or 1 result, including `v128`). -/
inductive BlockTypeSimd where
  | empty
  | val (t : ValTypeSimd)
  deriving DecidableEq, BEq, Repr

def BlockTypeSimd.resultTypes : BlockTypeSimd → List ValTypeSimd
  | .empty => []
  | .val t => [t]

def BlockTypeSimd.arity : BlockTypeSimd → Nat
  | .empty => 0
  | .val _ => 1

def BlockTypeSimd.ofScalar : BlockType → BlockTypeSimd
  | .empty => .empty
  | .val t => .val (ValTypeSimd.ofScalar t)

/-- Function signature in `wasm_simd128`. Internal helpers may pass/return `v128`;
    exported functions MUST satisfy `isHostAbiScalar = true`. -/
structure FuncTypeSimd where
  params  : List ValTypeSimd
  results : List ValTypeSimd
  deriving DecidableEq, BEq, Repr

def FuncTypeSimd.isHostAbiScalar (ft : FuncTypeSimd) : Bool :=
  ft.params.all ValTypeSimd.isScalar && ft.results.all ValTypeSimd.isScalar

def FuncTypeSimd.ofScalar (ft : FuncType) : FuncTypeSimd :=
  { params  := ft.params.map ValTypeSimd.ofScalar
    results := ft.results.map ValTypeSimd.ofScalar }

/-- Run-length encoded local variable declaration `(count, valtype)`. -/
structure LocalDeclSimd where
  count : Nat
  ty    : ValTypeSimd
  deriving DecidableEq, BEq, Repr

def LocalDeclSimd.ofScalar (d : LocalDecl) : LocalDeclSimd :=
  { count := d.count, ty := ValTypeSimd.ofScalar d.ty }

/-- Complete `wasm_simd128` instruction AST:
    all 102 scalar `wasm_int` instructions + 18 integer SIMD instructions. -/
inductive InstrSimd where
  -- Control (11)
  | unreachable
  | nop
  | block (bt : BlockTypeSimd) (body : List InstrSimd)
  | loop (bt : BlockTypeSimd) (body : List InstrSimd)
  | if_ (bt : BlockTypeSimd) (thenBody : List InstrSimd) (elseBody : Option (List InstrSimd))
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
  -- Scalar Memory (20)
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
  -- Scalar Constants (2)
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
  -- Scalar conversions & sign-extensions (8)
  | i32_wrap_i64
  | i64_extend_i32_s
  | i64_extend_i32_u
  | i32_extend8_s
  | i32_extend16_s
  | i64_extend8_s
  | i64_extend16_s
  | i64_extend32_s
  -- Integer `wasm_simd128` instructions (18)
  | v128_load (m : MemArg)
  | v128_store (m : MemArg)
  | v128_const (v : BitVec 128)
  | v128_not
  | v128_and
  | v128_andnot
  | v128_or
  | v128_xor
  | i32x4_eq
  | i32x4_extract_lane (lane : Nat)
  | i64x2_splat
  | i64x2_extract_lane (lane : Nat)
  | i64x2_replace_lane (lane : Nat)
  | i64x2_add
  | i64x2_sub
  | i64x2_mul
  | i64x2_shl
  | i64x2_shr_u
  deriving BEq, Repr

/-- Function code body in `wasm_simd128`. -/
structure FuncBodySimd where
  locals : List LocalDeclSimd
  body   : List InstrSimd
  deriving BEq, Repr

/-- `wasm_simd128` module AST (import-free, table-free, global-free, start-free, data-free). -/
structure WasmSimdModule where
  types   : List FuncTypeSimd
  funcs   : List Nat
  memory  : Option MemLimits
  exports : List Export
  codes   : List FuncBodySimd
  deriving BEq, Repr

/- Conservative embedding of any `wasm_int` instruction into `wasm_simd128`. -/
mutual
def embedScalarInstr : Instr → InstrSimd
  | .unreachable => .unreachable
  | .nop => .nop
  | .block bt body => .block (BlockTypeSimd.ofScalar bt) (embedScalarInstrs body)
  | .loop bt body => .loop (BlockTypeSimd.ofScalar bt) (embedScalarInstrs body)
  | .if_ bt tb none => .if_ (BlockTypeSimd.ofScalar bt) (embedScalarInstrs tb) none
  | .if_ bt tb (some eb) =>
    .if_ (BlockTypeSimd.ofScalar bt) (embedScalarInstrs tb) (some (embedScalarInstrs eb))
  | .br l => .br l
  | .br_if l => .br_if l
  | .return_ => .return_
  | .call idx => .call idx
  | .drop => .drop
  | .select => .select
  | .local_get idx => .local_get idx
  | .local_set idx => .local_set idx
  | .local_tee idx => .local_tee idx
  | .i32_load m => .i32_load m
  | .i64_load m => .i64_load m
  | .i32_load8_s m => .i32_load8_s m
  | .i32_load8_u m => .i32_load8_u m
  | .i32_load16_s m => .i32_load16_s m
  | .i32_load16_u m => .i32_load16_u m
  | .i64_load8_s m => .i64_load8_s m
  | .i64_load8_u m => .i64_load8_u m
  | .i64_load16_s m => .i64_load16_s m
  | .i64_load16_u m => .i64_load16_u m
  | .i64_load32_s m => .i64_load32_s m
  | .i64_load32_u m => .i64_load32_u m
  | .i32_store m => .i32_store m
  | .i64_store m => .i64_store m
  | .i32_store8 m => .i32_store8 m
  | .i32_store16 m => .i32_store16 m
  | .i64_store8 m => .i64_store8 m
  | .i64_store16 m => .i64_store16 m
  | .i64_store32 m => .i64_store32 m
  | .memory_size => .memory_size
  | .i32_const v => .i32_const v
  | .i64_const v => .i64_const v
  | .i32_eqz => .i32_eqz
  | .i32_eq => .i32_eq
  | .i32_ne => .i32_ne
  | .i32_lt_s => .i32_lt_s
  | .i32_lt_u => .i32_lt_u
  | .i32_gt_s => .i32_gt_s
  | .i32_gt_u => .i32_gt_u
  | .i32_le_s => .i32_le_s
  | .i32_le_u => .i32_le_u
  | .i32_ge_s => .i32_ge_s
  | .i32_ge_u => .i32_ge_u
  | .i64_eqz => .i64_eqz
  | .i64_eq => .i64_eq
  | .i64_ne => .i64_ne
  | .i64_lt_s => .i64_lt_s
  | .i64_lt_u => .i64_lt_u
  | .i64_gt_s => .i64_gt_s
  | .i64_gt_u => .i64_gt_u
  | .i64_le_s => .i64_le_s
  | .i64_le_u => .i64_le_u
  | .i64_ge_s => .i64_ge_s
  | .i64_ge_u => .i64_ge_u
  | .i32_clz => .i32_clz
  | .i32_ctz => .i32_ctz
  | .i32_popcnt => .i32_popcnt
  | .i32_add => .i32_add
  | .i32_sub => .i32_sub
  | .i32_mul => .i32_mul
  | .i32_div_s => .i32_div_s
  | .i32_div_u => .i32_div_u
  | .i32_rem_s => .i32_rem_s
  | .i32_rem_u => .i32_rem_u
  | .i32_and => .i32_and
  | .i32_or => .i32_or
  | .i32_xor => .i32_xor
  | .i32_shl => .i32_shl
  | .i32_shr_s => .i32_shr_s
  | .i32_shr_u => .i32_shr_u
  | .i32_rotl => .i32_rotl
  | .i32_rotr => .i32_rotr
  | .i64_clz => .i64_clz
  | .i64_ctz => .i64_ctz
  | .i64_popcnt => .i64_popcnt
  | .i64_add => .i64_add
  | .i64_sub => .i64_sub
  | .i64_mul => .i64_mul
  | .i64_div_s => .i64_div_s
  | .i64_div_u => .i64_div_u
  | .i64_rem_s => .i64_rem_s
  | .i64_rem_u => .i64_rem_u
  | .i64_and => .i64_and
  | .i64_or => .i64_or
  | .i64_xor => .i64_xor
  | .i64_shl => .i64_shl
  | .i64_shr_s => .i64_shr_s
  | .i64_shr_u => .i64_shr_u
  | .i64_rotl => .i64_rotl
  | .i64_rotr => .i64_rotr
  | .i32_wrap_i64 => .i32_wrap_i64
  | .i64_extend_i32_s => .i64_extend_i32_s
  | .i64_extend_i32_u => .i64_extend_i32_u
  | .i32_extend8_s => .i32_extend8_s
  | .i32_extend16_s => .i32_extend16_s
  | .i64_extend8_s => .i64_extend8_s
  | .i64_extend16_s => .i64_extend16_s
  | .i64_extend32_s => .i64_extend32_s

def embedScalarInstrs : List Instr → List InstrSimd
  | [] => []
  | i :: rest => embedScalarInstr i :: embedScalarInstrs rest
end

def embedScalarFuncBody (fb : FuncBody) : FuncBodySimd :=
  { locals := fb.locals.map LocalDeclSimd.ofScalar
    body   := embedScalarInstrs fb.body }

/-- Embed any scalar `wasm_int` module into `wasm_simd128`. -/
def embedScalar (m : WasmModule) : WasmSimdModule :=
  { types   := m.types.map FuncTypeSimd.ofScalar
    funcs   := m.funcs
    memory  := m.memory
    exports := m.exports
    codes   := m.codes.map embedScalarFuncBody }

/-- Versioned `wasm_simd128` resource cost vector (adds `simd` axis to `WasmCostVec`). -/
structure WasmSimdCostVec where
  alu    : Nat := 0
  mem    : Nat := 0
  branch : Nat := 0
  mulDiv : Nat := 0
  call   : Nat := 0
  simd   : Nat := 0
  deriving DecidableEq, BEq, Repr

def WasmSimdCostVec.zero : WasmSimdCostVec := {}

def WasmSimdCostVec.add (a b : WasmSimdCostVec) : WasmSimdCostVec :=
  { alu    := a.alu + b.alu
    mem    := a.mem + b.mem
    branch := a.branch + b.branch
    mulDiv := a.mulDiv + b.mulDiv
    call   := a.call + b.call
    simd   := a.simd + b.simd }

def WasmSimdCostVec.total (c : WasmSimdCostVec) : Nat :=
  c.alu + c.mem + c.branch + c.mulDiv + c.call + c.simd

def WasmSimdCostVec.le (a b : WasmSimdCostVec) : Prop :=
  a.alu ≤ b.alu ∧ a.mem ≤ b.mem ∧ a.branch ≤ b.branch ∧
  a.mulDiv ≤ b.mulDiv ∧ a.call ≤ b.call ∧ a.simd ≤ b.simd

def WasmSimdCostVec.ofScalar (c : WasmCostVec) : WasmSimdCostVec :=
  { alu    := c.alu
    mem    := c.mem
    branch := c.branch
    mulDiv := c.mulDiv
    call   := c.call
    simd   := 0 }

/-- `wasm_simd128` observation events: records exact 16-byte intervals `[ea, ea+16)`
    via `memLoad16` / `memStore16` alongside all scalar observation events. -/
inductive WasmSimdObsEvent where
  | branch (taken : Bool)
  | br (depth : Nat)
  | call (funcIdx : Nat)
  | ret
  | memLoad (ea : Nat) (width : Nat)
  | memStore (ea : Nat) (width : Nat)
  | memLoad16 (ea : Nat)
  | memStore16 (ea : Nat)
  | divRem32 (isSigned : Bool) (isRem : Bool) (lhs rhs : BitVec 32)
  | divRem64 (isSigned : Bool) (isRem : Bool) (lhs rhs : BitVec 64)
  | trap (kind : TrapKind)
  | halt (cost : WasmSimdCostVec)
  deriving DecidableEq, BEq, Repr

def liftObsEvent : WasmObsEvent → WasmSimdObsEvent
  | .branch t => .branch t
  | .br d => .br d
  | .call f => .call f
  | .ret => .ret
  | .memLoad ea w => .memLoad ea w
  | .memStore ea w => .memStore ea w
  | .divRem32 s r a b => .divRem32 s r a b
  | .divRem64 s r a b => .divRem64 s r a b
  | .trap k => .trap k
  | .halt c => .halt (WasmSimdCostVec.ofScalar c)

/-- Decoder errors for `wasm_simd128`, extending `Wasm.DecodeErr`. -/
inductive DecodeSimdErr where
  | base (e : DecodeErr)
  | invalidLaneIndex (lane maxLanes : Nat)
  | relaxedSimdForbidden (subOp : Nat)
  | floatSimdForbidden (subOp : Nat)
  | unsupportedSimdOpcode (subOp : Nat)
  deriving DecidableEq, BEq, Repr

/-- Static validator errors for `wasm_simd128`. -/
inductive ValidateSimdErr where
  | funcCodeCountMismatch
  | invalidTypeIdx (idx : Nat)
  | invalidFuncIdx (idx : Nat)
  | invalidMemIdx (idx : Nat)
  | noMemory
  | memoryMinExceedsMax (minP maxP : Nat)
  | memoryExceedsLimit (maxP : Nat)
  | duplicateExport (name : String)
  | exportUsesV128 (name : String)
  | tooManyLocals (count : Nat)
  | invalidLocalIdx (idx : Nat)
  | invalidLabel (depth : Nat)
  | badAlignment (align naturalAlign : Nat)
  | invalidLaneIndex (lane maxLanes : Nat)
  | stackUnderflow
  | stackHeightMismatch (expected actual : Nat)
  | typeMismatch (expected actual : ValTypeSimd)
  | ifWithoutElseHasResult
  | internalCtrlUnderflow
  deriving DecidableEq, BEq, Repr

/-! ## 2. Exact Little-Endian `v128` Lane & Memory Operations -/

/-- Pack two little-endian `i64` lanes into a `v128` (`lo` in bits `[63:0]`, `hi` in `[127:64]`). -/
def mkI64x2 (lo hi : BitVec 64) : BitVec 128 :=
  BitVec.ofNat 128 (lo.toNat + hi.toNat * 2 ^ 64)

/-- Pack four little-endian `i32` lanes into a `v128`. -/
def mkI32x4 (l0 l1 l2 l3 : BitVec 32) : BitVec 128 :=
  BitVec.ofNat 128 (l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96)

/-- Extract little-endian `i64x2` lane `lane ∈ {0, 1}` from `v128`. -/
def extractLaneI64x2 (v : BitVec 128) (lane : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (v.toNat / 2 ^ (64 * lane))

/-- Extract little-endian `i32x4` lane `lane ∈ {0, 1, 2, 3}` from `v128`. -/
def extractLaneI32x4 (v : BitVec 128) (lane : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (v.toNat / 2 ^ (32 * lane))

def v128Not (a : BitVec 128) : BitVec 128 := ~~~a
def v128And (a b : BitVec 128) : BitVec 128 := a &&& b
def v128AndNot (a b : BitVec 128) : BitVec 128 := a &&& (~~~b)
def v128Or (a b : BitVec 128) : BitVec 128 := a ||| b
def v128Xor (a b : BitVec 128) : BitVec 128 := a ^^^ b

def i64x2Splat (x : BitVec 64) : BitVec 128 :=
  mkI64x2 x x

def i64x2ReplaceLane (v : BitVec 128) (lane : Nat) (x : BitVec 64) : BitVec 128 :=
  if lane == 0 then
    mkI64x2 x (extractLaneI64x2 v 1)
  else
    mkI64x2 (extractLaneI64x2 v 0) x

def i64x2Add (a b : BitVec 128) : BitVec 128 :=
  mkI64x2 (extractLaneI64x2 a 0 + extractLaneI64x2 b 0)
          (extractLaneI64x2 a 1 + extractLaneI64x2 b 1)

def i64x2Sub (a b : BitVec 128) : BitVec 128 :=
  mkI64x2 (extractLaneI64x2 a 0 - extractLaneI64x2 b 0)
          (extractLaneI64x2 a 1 - extractLaneI64x2 b 1)

def i64x2Mul (a b : BitVec 128) : BitVec 128 :=
  mkI64x2 (extractLaneI64x2 a 0 * extractLaneI64x2 b 0)
          (extractLaneI64x2 a 1 * extractLaneI64x2 b 1)

def i64x2Shl (a : BitVec 128) (s : BitVec 32) : BitVec 128 :=
  let k := s.toNat % 64
  mkI64x2 (BitVec.shiftLeft (extractLaneI64x2 a 0) k)
          (BitVec.shiftLeft (extractLaneI64x2 a 1) k)

def i64x2ShrU (a : BitVec 128) (s : BitVec 32) : BitVec 128 :=
  let k := s.toNat % 64
  mkI64x2 (BitVec.ushiftRight (extractLaneI64x2 a 0) k)
          (BitVec.ushiftRight (extractLaneI64x2 a 1) k)

def i32x4EqLane (a b : BitVec 32) : BitVec 32 :=
  if a == b then 0xFFFFFFFF#32 else 0x00000000#32

def i32x4Eq (a b : BitVec 128) : BitVec 128 :=
  mkI32x4
    (i32x4EqLane (extractLaneI32x4 a 0) (extractLaneI32x4 b 0))
    (i32x4EqLane (extractLaneI32x4 a 1) (extractLaneI32x4 b 1))
    (i32x4EqLane (extractLaneI32x4 a 2) (extractLaneI32x4 b 2))
    (i32x4EqLane (extractLaneI32x4 a 3) (extractLaneI32x4 b 3))

/-- Read 16 little-endian bytes from `[ea, ea + 16)` in `mem` without 32-bit wraparound. -/
def readV128 (mem : WasmMem) (ea : Nat) : Except TrapKind (BitVec 128) := do
  let raw ← mem.loadBytesNat ea V128_BYTE_WIDTH
  return BitVec.ofNat 128 raw

/-- Write 16 little-endian bytes to `[ea, ea + 16)` in `mem` without 32-bit wraparound. -/
def writeV128 (mem : WasmMem) (ea : Nat) (v : BitVec 128) : Except TrapKind WasmMem :=
  mem.storeBytesNat ea V128_BYTE_WIDTH v.toNat

/-- Encode `n` little-endian bytes from `rem`. -/
def encodeV128BytesGo (n : Nat) (rem : Nat) : List UInt8 :=
  match n with
  | 0 => []
  | n' + 1 => UInt8.ofNat (rem % 256) :: encodeV128BytesGo n' (rem / 256)

/-- Encode a `v128` immediate as 16 raw little-endian bytes. -/
def encodeV128Bytes (v : BitVec 128) : List UInt8 :=
  encodeV128BytesGo 16 v.toNat

/-- Decode little-endian byte list into `Nat`. -/
def bytesToNatLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesToNatLE rest

/-- Decode 16 raw little-endian bytes into `BitVec 128`. -/
def decodeV128Bytes (bs : List UInt8) : Except DecodeSimdErr (BitVec 128 × List UInt8) := do
  let (raw, rest) ← (takeExact 16 bs).mapError DecodeSimdErr.base
  return (BitVec.ofNat 128 (bytesToNatLE raw), rest)

/-! ## 3. Canonical Binary Encoder (`encodeSimdModule`) -/

def encodeValTypeSimd : ValTypeSimd → UInt8
  | .i32  => 0x7F
  | .i64  => 0x7E
  | .v128 => 0x7B

def encodeBlockTypeSimd : BlockTypeSimd → UInt8
  | .empty => 0x40
  | .val t => encodeValTypeSimd t

def encodeFuncTypeSimd (ft : FuncTypeSimd) : List UInt8 :=
  [0x60] ++ encodeVec (fun t => [encodeValTypeSimd t]) ft.params ++
            encodeVec (fun t => [encodeValTypeSimd t]) ft.results

def encodeLocalDeclSimd (d : LocalDeclSimd) : List UInt8 :=
  encodeU32Leb d.count ++ [encodeValTypeSimd d.ty]

mutual
def encodeInstrSimd : InstrSimd → List UInt8
  | .unreachable => [0x00]
  | .nop => [0x01]
  | .block bt body => [0x02, encodeBlockTypeSimd bt] ++ encodeInstrsSimd body ++ [0x0B]
  | .loop bt body => [0x03, encodeBlockTypeSimd bt] ++ encodeInstrsSimd body ++ [0x0B]
  | .if_ bt thenBody none => [0x04, encodeBlockTypeSimd bt] ++ encodeInstrsSimd thenBody ++ [0x0B]
  | .if_ bt thenBody (some elseBody) =>
    [0x04, encodeBlockTypeSimd bt] ++ encodeInstrsSimd thenBody ++ [0x05] ++ encodeInstrsSimd elseBody ++ [0x0B]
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
  -- `wasm_simd128` opcodes (prefix 0xFD + canonical u32 LEB sub-opcode)
  | .v128_load m => [0xFD] ++ encodeU32Leb 0 ++ encodeMemArg m
  | .v128_store m => [0xFD] ++ encodeU32Leb 11 ++ encodeMemArg m
  | .v128_const v => [0xFD] ++ encodeU32Leb 12 ++ encodeV128Bytes v
  | .i64x2_splat => [0xFD] ++ encodeU32Leb 18
  | .i32x4_extract_lane l => [0xFD] ++ encodeU32Leb 27 ++ [UInt8.ofNat l]
  | .i64x2_extract_lane l => [0xFD] ++ encodeU32Leb 29 ++ [UInt8.ofNat l]
  | .i64x2_replace_lane l => [0xFD] ++ encodeU32Leb 30 ++ [UInt8.ofNat l]
  | .i32x4_eq => [0xFD] ++ encodeU32Leb 55
  | .v128_not => [0xFD] ++ encodeU32Leb 77
  | .v128_and => [0xFD] ++ encodeU32Leb 78
  | .v128_andnot => [0xFD] ++ encodeU32Leb 79
  | .v128_or => [0xFD] ++ encodeU32Leb 80
  | .v128_xor => [0xFD] ++ encodeU32Leb 81
  | .i64x2_shl => [0xFD] ++ encodeU32Leb 203
  | .i64x2_shr_u => [0xFD] ++ encodeU32Leb 205
  | .i64x2_add => [0xFD] ++ encodeU32Leb 206
  | .i64x2_sub => [0xFD] ++ encodeU32Leb 209
  | .i64x2_mul => [0xFD] ++ encodeU32Leb 213

def encodeInstrsSimd : List InstrSimd → List UInt8
  | [] => []
  | i :: rest => encodeInstrSimd i ++ encodeInstrsSimd rest
end

def encodeFuncBodySimdPayload (fb : FuncBodySimd) : List UInt8 :=
  encodeVec encodeLocalDeclSimd fb.locals ++ encodeInstrsSimd fb.body ++ [0x0B]

def encodeFuncBodySimd (fb : FuncBodySimd) : List UInt8 :=
  let payload := encodeFuncBodySimdPayload fb
  encodeU32Leb payload.length ++ payload

def encodeTypeSecSimd (m : WasmSimdModule) : List UInt8 :=
  if m.types.isEmpty then [] else encodeSection 1 (encodeVec encodeFuncTypeSimd m.types)

def encodeFuncSecSimd (m : WasmSimdModule) : List UInt8 :=
  if m.funcs.isEmpty then [] else encodeSection 3 (encodeVec encodeU32Leb m.funcs)

def encodeMemSecSimd (m : WasmSimdModule) : List UInt8 :=
  match m.memory with
  | none => []
  | some lim => encodeSection 5 (encodeVec encodeMemLimits [lim])

def encodeExportSecSimd (m : WasmSimdModule) : List UInt8 :=
  if m.exports.isEmpty then [] else encodeSection 7 (encodeVec encodeExport m.exports)

def encodeCodeSecSimd (m : WasmSimdModule) : List UInt8 :=
  if m.codes.isEmpty then [] else encodeSection 10 (encodeVec encodeFuncBodySimd m.codes)

def encodeSimdModule (m : WasmSimdModule) : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
    encodeTypeSecSimd m ++ encodeFuncSecSimd m ++ encodeMemSecSimd m ++
    encodeExportSecSimd m ++ encodeCodeSecSimd m

/-! ## 4. Strict Canonical Binary Decoder (`decodeSimdModule`) -/

def decodeValTypeSimd : List UInt8 → Except DecodeSimdErr (ValTypeSimd × List UInt8)
  | [] => .error (.base .truncated)
  | 0x7F :: rest => .ok (.i32, rest)
  | 0x7E :: rest => .ok (.i64, rest)
  | 0x7B :: rest => .ok (.v128, rest)
  | 0x7D :: _ => .error (.base (.floatForbidden 0x7D))
  | 0x7C :: _ => .error (.base (.floatForbidden 0x7C))
  | b :: _ => .error (.base (.invalidValType b))

def decodeBlockTypeSimd : List UInt8 → Except DecodeSimdErr (BlockTypeSimd × List UInt8)
  | [] => .error (.base .truncated)
  | 0x40 :: rest => .ok (.empty, rest)
  | 0x7F :: rest => .ok (.val .i32, rest)
  | 0x7E :: rest => .ok (.val .i64, rest)
  | 0x7B :: rest => .ok (.val .v128, rest)
  | 0x7D :: _ => .error (.base (.floatForbidden 0x7D))
  | 0x7C :: _ => .error (.base (.floatForbidden 0x7C))
  | b :: _ => .error (.base (.invalidBlockType b))

def decodeVecSimdN {α : Type} (dec : List UInt8 → Except DecodeSimdErr (α × List UInt8)) :
    Nat → List UInt8 → Except DecodeSimdErr (List α × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, r1) ← dec bs
    let (xs, r2) ← decodeVecSimdN dec n r1
    return (x :: xs, r2)

def decodeVecSimd {α : Type} (dec : List UInt8 → Except DecodeSimdErr (α × List UInt8))
    (bs : List UInt8) : Except DecodeSimdErr (List α × List UInt8) := do
  let (count, r1) ← (decodeU32Leb bs).mapError DecodeSimdErr.base
  decodeVecSimdN dec count r1

def decodeFuncTypeSimd : List UInt8 → Except DecodeSimdErr (FuncTypeSimd × List UInt8)
  | [] => .error (.base .truncated)
  | 0x60 :: r0 => do
    let (params, r1) ← decodeVecSimd decodeValTypeSimd r0
    let (results, r2) ← decodeVecSimd decodeValTypeSimd r1
    return ({ params := params, results := results }, r2)
  | b :: _ => .error (.base (.invalidFuncTypeTag b))

def decodeLocalDeclSimd (bs : List UInt8) : Except DecodeSimdErr (LocalDeclSimd × List UInt8) := do
  let (cnt, r1) ← (decodeU32Leb bs).mapError DecodeSimdErr.base
  let (ty, r2) ← decodeValTypeSimd r1
  return ({ count := cnt, ty := ty }, r2)

/-- Classify floating-point SIMD sub-opcodes (`f32x4.*`, `f64x2.*`, float conversions)
    in the fixed-width SIMD128 `0xFD` table (`0x00..0xFF`). -/
def isFloatSimdSubOp (subOp : Nat) : Bool :=
  subOp == 0x13 || subOp == 0x14 ||
  (0x1F ≤ subOp && subOp ≤ 0x22) ||
  (0x41 ≤ subOp && subOp ≤ 0x4C) ||
  subOp == 0x5E || subOp == 0x5F ||
  (0x67 ≤ subOp && subOp ≤ 0x6A) ||
  subOp == 0x74 || subOp == 0x75 || subOp == 0x7A || subOp == 0x94 ||
  (0xE0 ≤ subOp && subOp ≤ 0xFF)

def decodeLaneByte (maxLanes : Nat) : List UInt8 → Except DecodeSimdErr (Nat × List UInt8)
  | [] => .error (.base .truncated)
  | b :: rest =>
    if b.toNat < maxLanes then .ok (b.toNat, rest)
    else .error (.invalidLaneIndex b.toNat maxLanes)

/-- Decode a `0xFD`-prefixed integer SIMD instruction (after the `0xFD` prefix byte).
    Strictly rejects relaxed SIMD (`subOp >= 0x100`), float SIMD, unsupported sub-opcodes,
    non-canonical LEB sub-opcodes, and out-of-range lane indices. -/
def decodeSimdInstr (rest : List UInt8) : Except DecodeSimdErr (InstrSimd × List UInt8) := do
  let (subOp, r1) ← (decodeU32Leb rest).mapError DecodeSimdErr.base
  if subOp ≥ 256 then
    .error (.relaxedSimdForbidden subOp)
  else
    match subOp with
    | 0   => do let (m, r2) ← (decodeMemArg r1).mapError DecodeSimdErr.base; return (.v128_load m, r2)
    | 11  => do let (m, r2) ← (decodeMemArg r1).mapError DecodeSimdErr.base; return (.v128_store m, r2)
    | 12  => do let (v, r2) ← decodeV128Bytes r1; return (.v128_const v, r2)
    | 18  => .ok (.i64x2_splat, r1)
    | 27  => do let (l, r2) ← decodeLaneByte 4 r1; return (.i32x4_extract_lane l, r2)
    | 29  => do let (l, r2) ← decodeLaneByte 2 r1; return (.i64x2_extract_lane l, r2)
    | 30  => do let (l, r2) ← decodeLaneByte 2 r1; return (.i64x2_replace_lane l, r2)
    | 55  => .ok (.i32x4_eq, r1)
    | 77  => .ok (.v128_not, r1)
    | 78  => .ok (.v128_and, r1)
    | 79  => .ok (.v128_andnot, r1)
    | 80  => .ok (.v128_or, r1)
    | 81  => .ok (.v128_xor, r1)
    | 203 => .ok (.i64x2_shl, r1)
    | 205 => .ok (.i64x2_shr_u, r1)
    | 206 => .ok (.i64x2_add, r1)
    | 209 => .ok (.i64x2_sub, r1)
    | 213 => .ok (.i64x2_mul, r1)
    | other =>
      if isFloatSimdSubOp other then .error (.floatSimdForbidden other)
      else .error (.unsupportedSimdOpcode other)

/-- Decode a non-structured instruction in `wasm_simd128`:
    handles `0xFD` via `decodeSimdInstr` and delegates all other opcodes directly to
    `Wasm.decodeSimpleInstr` so scalar decoding/rejection is shared with zero duplication. -/
def decodeSimpleInstrSimd (op : UInt8) (rest : List UInt8) :
    Except DecodeSimdErr (InstrSimd × List UInt8) :=
  if op == 0xFD then
    decodeSimdInstr rest
  else
    match decodeSimpleInstr op rest with
    | .ok (ins, r1) => .ok (embedScalarInstr ins, r1)
    | .error e => .error (.base e)

def decodeInstrsSimd (fuel : Nat) (allowElse : Bool) (bs : List UInt8) :
    Except DecodeSimdErr (List InstrSimd × Bool × List UInt8) :=
  match fuel with
  | 0 => .error (.base .unterminatedBlock)
  | fuel' + 1 =>
    match bs with
    | [] => .error (.base .unterminatedBlock)
    | 0x0B :: rest => .ok ([], false, rest)
    | 0x05 :: rest =>
      if allowElse then .ok ([], true, rest) else .error (.base .unexpectedElse)
    | 0x02 :: rest => do
      let (bt, r1) ← decodeBlockTypeSimd rest
      let (body, _, r2) ← decodeInstrsSimd fuel' false r1
      let (more, endedElse, r3) ← decodeInstrsSimd fuel' allowElse r2
      return (.block bt body :: more, endedElse, r3)
    | 0x03 :: rest => do
      let (bt, r1) ← decodeBlockTypeSimd rest
      let (body, _, r2) ← decodeInstrsSimd fuel' false r1
      let (more, endedElse, r3) ← decodeInstrsSimd fuel' allowElse r2
      return (.loop bt body :: more, endedElse, r3)
    | 0x04 :: rest => do
      let (bt, r1) ← decodeBlockTypeSimd rest
      let (thenBody, hasElse, r2) ← decodeInstrsSimd fuel' true r1
      let (elseOpt, r3) : Option (List InstrSimd) × List UInt8 ←
        if hasElse then do
          let (eb, _, rElse) ← decodeInstrsSimd fuel' false r2
          pure (some eb, rElse)
        else
          pure (none, r2)
      let (more, endedElse, r4) ← decodeInstrsSimd fuel' allowElse r3
      return (.if_ bt thenBody elseOpt :: more, endedElse, r4)
    | op :: rest => do
      let (ins, r1) ← decodeSimpleInstrSimd op rest
      let (more, endedElse, r2) ← decodeInstrsSimd fuel' allowElse r1
      return (ins :: more, endedElse, r2)

def decodeFuncBodySimd (bs : List UInt8) : Except DecodeSimdErr (FuncBodySimd × List UInt8) := do
  let (bodySize, r1) ← (decodeU32Leb bs).mapError DecodeSimdErr.base
  let (bodyBytes, r2) ← (takeExact bodySize r1).mapError DecodeSimdErr.base
  let (locals, rLoc) ← decodeVecSimd decodeLocalDeclSimd bodyBytes
  let (instrs, _, rEnd) ← decodeInstrsSimd rLoc.length false rLoc
  if !rEnd.isEmpty then
    .error (.base .bodySizeMismatch)
  else
    return ({ locals := locals, body := instrs }, r2)

def decodeSectionsSimd (fuel : Nat) (prevId : Nat) (m : WasmSimdModule) (bs : List UInt8) :
    Except DecodeSimdErr WasmSimdModule :=
  match bs with
  | [] => .ok m
  | secId :: r0 =>
    match fuel with
    | 0 => .error (.base .trailingBytes)
    | fuel' + 1 =>
      match secId with
      | 2 => .error (.base .forbiddenImportSection)
      | 4 => .error (.base .forbiddenTableSection)
      | 6 => .error (.base .forbiddenGlobalSection)
      | 8 => .error (.base .forbiddenStartSection)
      | 9 => .error (.base .forbiddenElemSection)
      | 11 => .error (.base .forbiddenDataSection)
      | 12 => .error (.base .forbiddenDataSection)
      | 1 | 3 | 5 | 7 | 10 =>
        if secId.toNat ≤ prevId then
          .error (.base (.outOfOrderSection secId))
        else do
          let (secLen, r1) ← (decodeU32Leb r0).mapError DecodeSimdErr.base
          let (payload, rRest) ← (takeExact secLen r1).mapError DecodeSimdErr.base
          let m' ←
            match secId with
            | 1 => do
              let (ts, rem) ← decodeVecSimd decodeFuncTypeSimd payload
              if !rem.isEmpty then .error (.base .sectionSizeMismatch)
              else .ok { m with types := ts }
            | 3 => do
              let (fs, rem) ← (decodeVec decodeU32Leb payload).mapError DecodeSimdErr.base
              if !rem.isEmpty then .error (.base .sectionSizeMismatch)
              else .ok { m with funcs := fs }
            | 5 => do
              let (ms, rem) ← (decodeVec decodeMemLimits payload).mapError DecodeSimdErr.base
              if !rem.isEmpty then .error (.base .sectionSizeMismatch)
              else
                match ms with
                | [] => .ok { m with memory := none }
                | [lim] => .ok { m with memory := some lim }
                | _ => .error (.base .multiMemoryForbidden)
            | 7 => do
              let (es, rem) ← (decodeVec decodeExport payload).mapError DecodeSimdErr.base
              if !rem.isEmpty then .error (.base .sectionSizeMismatch)
              else .ok { m with exports := es }
            | _ => do
              let (cs, rem) ← decodeVecSimd decodeFuncBodySimd payload
              if !rem.isEmpty then .error (.base .sectionSizeMismatch)
              else .ok { m with codes := cs }
          decodeSectionsSimd fuel' secId.toNat m' rRest
      | other => .error (.base (.unsupportedSection other))

def decodeSimdModule (bs : List UInt8) : Except DecodeSimdErr WasmSimdModule :=
  if bs.length < 8 then
    .error (.base .truncated)
  else if bs.take 4 != WASM_MAGIC then
    .error (.base .badMagic)
  else if (bs.drop 4).take 4 != WASM_VERSION then
    .error (.base .badVersion)
  else
    let rest := bs.drop 8
    decodeSectionsSimd 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] } rest

/-! ## 5. Typed Stack, Control & Host-ABI Validator (`validateSimdModule`) -/

structure CtrlFrameSimd where
  kind        : CtrlKind
  endTypes    : List ValTypeSimd
  height      : Nat
  unreachable : Bool
  deriving DecidableEq, BEq, Repr

def CtrlFrameSimd.labelTypes (f : CtrlFrameSimd) : List ValTypeSimd :=
  match f.kind with
  | .loop => []
  | _     => f.endTypes

def CtrlFrameSimd.ofScalar (f : CtrlFrame) : CtrlFrameSimd :=
  { kind        := f.kind
    endTypes    := f.endTypes.map ValTypeSimd.ofScalar
    height      := f.height
    unreachable := f.unreachable }

structure ValStateSimd where
  vals  : List (Option ValTypeSimd)
  ctrls : List CtrlFrameSimd
  deriving DecidableEq, BEq, Repr

def ValStateSimd.ofScalar (st : ValState) : ValStateSimd :=
  { vals  := st.vals.map (Option.map ValTypeSimd.ofScalar)
    ctrls := st.ctrls.map CtrlFrameSimd.ofScalar }

def ValStateSimd.pushVal (st : ValStateSimd) (t : Option ValTypeSimd) : ValStateSimd :=
  { st with vals := t :: st.vals }

def ValStateSimd.pushVals (st : ValStateSimd) (ts : List ValTypeSimd) : ValStateSimd :=
  ts.foldl (fun s t => s.pushVal (some t)) st

def ValStateSimd.popVal (st : ValStateSimd) : Except ValidateSimdErr (Option ValTypeSimd × ValStateSimd) :=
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

def ValStateSimd.popValExpect (st : ValStateSimd) (expect : Option ValTypeSimd) :
    Except ValidateSimdErr (Option ValTypeSimd × ValStateSimd) := do
  let (actual, st1) ← st.popVal
  match actual, expect with
  | none, _ => return (expect, st1)
  | _, none => return (actual, st1)
  | some a, some e =>
    if a == e then return (some a, st1)
    else .error (.typeMismatch e a)

def ValStateSimd.popVals (st : ValStateSimd) (ts : List ValTypeSimd) :
    Except ValidateSimdErr ValStateSimd :=
  ts.reverse.foldlM (fun s t => do
    let (_, s') ← s.popValExpect (some t)
    return s') st

def ValStateSimd.markUnreachable (st : ValStateSimd) : Except ValidateSimdErr ValStateSimd :=
  match st.ctrls with
  | [] => .error .internalCtrlUnderflow
  | frame :: rest =>
    let dropCount := st.vals.length - frame.height
    .ok { vals  := st.vals.drop dropCount
          ctrls := { frame with unreachable := true } :: rest }

def ValStateSimd.pushCtrl (st : ValStateSimd) (kind : CtrlKind) (endTypes : List ValTypeSimd) :
    ValStateSimd :=
  { st with ctrls := { kind := kind, endTypes := endTypes, height := st.vals.length, unreachable := false } :: st.ctrls }

def ValStateSimd.popCtrl (st : ValStateSimd) :
    Except ValidateSimdErr (CtrlFrameSimd × ValStateSimd) :=
  match st.ctrls with
  | [] => .error .internalCtrlUnderflow
  | frame :: rest => do
    let st1 ← st.popVals frame.endTypes
    if st1.vals.length != frame.height then
      .error (.stackHeightMismatch frame.height st1.vals.length)
    else
      return (frame, { st1 with ctrls := rest })

def checkMemOpSimd (m : WasmSimdModule) (memarg : MemArg) (natAlign : Nat) :
    Except ValidateSimdErr Unit :=
  if !m.memory.isSome then
    .error .noMemory
  else if memarg.align > natAlign then
    .error (.badAlignment memarg.align natAlign)
  else
    .ok ()

def funcTypeOfSimd? (m : WasmSimdModule) (fidx : Nat) : Option FuncTypeSimd :=
  match m.funcs[fidx]? with
  | none => none
  | some tidx => m.types[tidx]?

def validateBinOpSimd (st : ValStateSimd) (a b r : ValTypeSimd) :
    Except ValidateSimdErr ValStateSimd := do
  let (_, s1) ← st.popValExpect (some b)
  let (_, s2) ← s1.popValExpect (some a)
  return s2.pushVal (some r)

def validateUnOpSimd (st : ValStateSimd) (a r : ValTypeSimd) :
    Except ValidateSimdErr ValStateSimd := do
  let (_, s1) ← st.popValExpect (some a)
  return s1.pushVal (some r)

def validateLoadSimd (m : WasmSimdModule) (st : ValStateSimd) (ma : MemArg) (natAlign : Nat)
    (res : ValTypeSimd) : Except ValidateSimdErr ValStateSimd := do
  checkMemOpSimd m ma natAlign
  let (_, s1) ← st.popValExpect (some .i32)
  return s1.pushVal (some res)

def validateStoreSimd (m : WasmSimdModule) (st : ValStateSimd) (ma : MemArg) (natAlign : Nat)
    (valTy : ValTypeSimd) : Except ValidateSimdErr ValStateSimd := do
  checkMemOpSimd m ma natAlign
  let (_, s1) ← st.popValExpect (some valTy)
  let (_, s2) ← s1.popValExpect (some .i32)
  return s2

mutual
def validateInstrSimd (m : WasmSimdModule) (locals : Array ValTypeSimd) (st : ValStateSimd) :
    InstrSimd → Except ValidateSimdErr ValStateSimd
  | .unreachable => st.markUnreachable
  | .nop => .ok st
  | .block bt body => do
    let s1 := st.pushCtrl .block bt.resultTypes
    let s2 ← validateInstrsSimd m locals s1 body
    let (fr, s3) ← s2.popCtrl
    return s3.pushVals fr.endTypes
  | .loop bt body => do
    let s1 := st.pushCtrl .loop bt.resultTypes
    let s2 ← validateInstrsSimd m locals s1 body
    let (fr, s3) ← s2.popCtrl
    return s3.pushVals fr.endTypes
  | .if_ bt thenBody elseOpt => do
    let (_, s0) ← st.popValExpect (some .i32)
    let s1 := s0.pushCtrl .if_ bt.resultTypes
    let s2 ← validateInstrsSimd m locals s1 thenBody
    let (fr, s3) ← s2.popCtrl
    match elseOpt with
    | none =>
      if !fr.endTypes.isEmpty then .error .ifWithoutElseHasResult
      else return s3
    | some elseBody =>
      let sElse0 := s3.pushCtrl .if_ bt.resultTypes
      let sElse1 ← validateInstrsSimd m locals sElse0 elseBody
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
    match funcTypeOfSimd? m fidx with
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
  | .i32_load ma => validateLoadSimd m st ma 2 .i32
  | .i64_load ma => validateLoadSimd m st ma 3 .i64
  | .i32_load8_s ma => validateLoadSimd m st ma 0 .i32
  | .i32_load8_u ma => validateLoadSimd m st ma 0 .i32
  | .i32_load16_s ma => validateLoadSimd m st ma 1 .i32
  | .i32_load16_u ma => validateLoadSimd m st ma 1 .i32
  | .i64_load8_s ma => validateLoadSimd m st ma 0 .i64
  | .i64_load8_u ma => validateLoadSimd m st ma 0 .i64
  | .i64_load16_s ma => validateLoadSimd m st ma 1 .i64
  | .i64_load16_u ma => validateLoadSimd m st ma 1 .i64
  | .i64_load32_s ma => validateLoadSimd m st ma 2 .i64
  | .i64_load32_u ma => validateLoadSimd m st ma 2 .i64
  | .i32_store ma => validateStoreSimd m st ma 2 .i32
  | .i64_store ma => validateStoreSimd m st ma 3 .i64
  | .i32_store8 ma => validateStoreSimd m st ma 0 .i32
  | .i32_store16 ma => validateStoreSimd m st ma 1 .i32
  | .i64_store8 ma => validateStoreSimd m st ma 0 .i64
  | .i64_store16 ma => validateStoreSimd m st ma 1 .i64
  | .i64_store32 ma => validateStoreSimd m st ma 2 .i64
  | .memory_size =>
    if m.memory.isSome then .ok (st.pushVal (some .i32)) else .error .noMemory
  | .i32_const _ => .ok (st.pushVal (some .i32))
  | .i64_const _ => .ok (st.pushVal (some .i64))
  | .i32_eqz => validateUnOpSimd st .i32 .i32
  | .i32_eq | .i32_ne | .i32_lt_s | .i32_lt_u | .i32_gt_s | .i32_gt_u
  | .i32_le_s | .i32_le_u | .i32_ge_s | .i32_ge_u => validateBinOpSimd st .i32 .i32 .i32
  | .i64_eqz => validateUnOpSimd st .i64 .i32
  | .i64_eq | .i64_ne | .i64_lt_s | .i64_lt_u | .i64_gt_s | .i64_gt_u
  | .i64_le_s | .i64_le_u | .i64_ge_s | .i64_ge_u => validateBinOpSimd st .i64 .i64 .i32
  | .i32_clz | .i32_ctz | .i32_popcnt => validateUnOpSimd st .i32 .i32
  | .i32_add | .i32_sub | .i32_mul | .i32_div_s | .i32_div_u | .i32_rem_s | .i32_rem_u
  | .i32_and | .i32_or | .i32_xor | .i32_shl | .i32_shr_s | .i32_shr_u | .i32_rotl | .i32_rotr =>
    validateBinOpSimd st .i32 .i32 .i32
  | .i64_clz | .i64_ctz | .i64_popcnt => validateUnOpSimd st .i64 .i64
  | .i64_add | .i64_sub | .i64_mul | .i64_div_s | .i64_div_u | .i64_rem_s | .i64_rem_u
  | .i64_and | .i64_or | .i64_xor | .i64_shl | .i64_shr_s | .i64_shr_u | .i64_rotl | .i64_rotr =>
    validateBinOpSimd st .i64 .i64 .i64
  | .i32_wrap_i64 => validateUnOpSimd st .i64 .i32
  | .i64_extend_i32_s | .i64_extend_i32_u => validateUnOpSimd st .i32 .i64
  | .i32_extend8_s | .i32_extend16_s => validateUnOpSimd st .i32 .i32
  | .i64_extend8_s | .i64_extend16_s | .i64_extend32_s => validateUnOpSimd st .i64 .i64
  -- Integer SIMD instructions
  | .v128_load ma => validateLoadSimd m st ma V128_NAT_ALIGN .v128
  | .v128_store ma => validateStoreSimd m st ma V128_NAT_ALIGN .v128
  | .v128_const _ => .ok (st.pushVal (some .v128))
  | .v128_not => validateUnOpSimd st .v128 .v128
  | .v128_and | .v128_andnot | .v128_or | .v128_xor | .i32x4_eq
  | .i64x2_add | .i64x2_sub | .i64x2_mul => validateBinOpSimd st .v128 .v128 .v128
  | .i32x4_extract_lane l =>
    if l < 4 then validateUnOpSimd st .v128 .i32 else .error (.invalidLaneIndex l 4)
  | .i64x2_splat => validateUnOpSimd st .i64 .v128
  | .i64x2_extract_lane l =>
    if l < 2 then validateUnOpSimd st .v128 .i64 else .error (.invalidLaneIndex l 2)
  | .i64x2_replace_lane l =>
    if l < 2 then validateBinOpSimd st .v128 .i64 .v128 else .error (.invalidLaneIndex l 2)
  | .i64x2_shl | .i64x2_shr_u => validateBinOpSimd st .v128 .i32 .v128

def validateInstrsSimd (m : WasmSimdModule) (locals : Array ValTypeSimd) (st : ValStateSimd) :
    List InstrSimd → Except ValidateSimdErr ValStateSimd
  | [] => .ok st
  | i :: rest => do
    let s1 ← validateInstrSimd m locals st i
    validateInstrsSimd m locals s1 rest
end

def expandLocalTypesSimd (params : List ValTypeSimd) (decls : List LocalDeclSimd) :
    Except ValidateSimdErr (Array ValTypeSimd) := do
  let totalDecls := decls.foldl (fun acc d => acc + d.count) 0
  let total := params.length + totalDecls
  if total > MAX_LOCALS then
    .error (.tooManyLocals total)
  else
    let extra := decls.flatMap (fun d => List.replicate d.count d.ty)
    return (params ++ extra).toArray

def validateFuncSimd (m : WasmSimdModule) (tidx : Nat) (fb : FuncBodySimd) :
    Except ValidateSimdErr Unit :=
  match m.types[tidx]? with
  | none => .error (.invalidTypeIdx tidx)
  | some fty => do
    let locals ← expandLocalTypesSimd fty.params fb.locals
    let st0 : ValStateSimd :=
      { vals := [], ctrls := [{ kind := .func, endTypes := fty.results, height := 0, unreachable := false }] }
    let st1 ← validateInstrsSimd m locals st0 fb.body
    let _ ← st1.popCtrl
    return ()

def checkUniqueExportsSimd (seen : List String) : List Export → Except ValidateSimdErr Unit
  | [] => .ok ()
  | e :: rest =>
    if seen.contains e.name then .error (.duplicateExport e.name)
    else checkUniqueExportsSimd (e.name :: seen) rest

/-- Validate a single export entry: enforces the host-ABI invariant that
    NO exported function may accept or return `v128`. -/
def validateExportSimd (m : WasmSimdModule) (e : Export) : Except ValidateSimdErr Unit :=
  match e.desc with
  | .func idx =>
    if idx < m.funcs.length then
      match funcTypeOfSimd? m idx with
      | none => .error (.invalidFuncIdx idx)
      | some fty =>
        if fty.isHostAbiScalar then .ok ()
        else .error (.exportUsesV128 e.name)
    else
      .error (.invalidFuncIdx idx)
  | .mem idx =>
    if idx == 0 && m.memory.isSome then .ok ()
    else if !m.memory.isSome then .error .noMemory
    else .error (.invalidMemIdx idx)

def validateExportsSimd (m : WasmSimdModule) : List Export → Except ValidateSimdErr Unit
  | [] => .ok ()
  | e :: rest => do
    validateExportSimd m e
    validateExportsSimd m rest

def validateFuncTypesInRange (typesLen : Nat) : List Nat → Except ValidateSimdErr Unit
  | [] => .ok ()
  | tidx :: rest =>
    if tidx ≥ typesLen then .error (.invalidTypeIdx tidx)
    else validateFuncTypesInRange typesLen rest

def validateFuncListSimd (m : WasmSimdModule) :
    List Nat → List FuncBodySimd → Except ValidateSimdErr Unit
  | [], [] => .ok ()
  | t :: ts, b :: bs => do
    validateFuncSimd m t b
    validateFuncListSimd m ts bs
  | _, _ => .error .funcCodeCountMismatch

/-- Witnessed validated `wasm_simd128` module. -/
structure ValidatedSimdModule where
  mod : WasmSimdModule
  deriving BEq, Repr

def validateSimdModule (m : WasmSimdModule) : Except ValidateSimdErr ValidatedSimdModule := do
  if m.funcs.length != m.codes.length then
    .error .funcCodeCountMismatch
  else do
    validateFuncTypesInRange m.types.length m.funcs
    match m.memory with
    | none => pure ()
    | some lim =>
      if lim.minPages > lim.maxPages then
        .error (.memoryMinExceedsMax lim.minPages lim.maxPages)
      else if lim.maxPages > MAX_WASM_PAGES then
        .error (.memoryExceedsLimit lim.maxPages)
      else
        pure ()
    checkUniqueExportsSimd [] m.exports
    validateExportsSimd m m.exports
    validateFuncListSimd m m.funcs m.codes
    return { mod := m }

/-! ## 6. Single Authoritative Execution Semantics with Derived Observations & Cost -/

inductive LabelKindSimd where
  | func
  | block
  | loop (body : List InstrSimd)
  | if_
  deriving BEq, Repr

def LabelKindSimd.ofScalar : LabelKind → LabelKindSimd
  | .func => .func
  | .block => .block
  | .loop b => .loop (embedScalarInstrs b)
  | .if_ => .if_

structure LabelFrameSimd where
  kind        : LabelKindSimd
  arity       : Nat
  resultArity : Nat
  vals        : List ValSimd
  rest        : List InstrSimd
  deriving BEq, Repr

def LabelFrameSimd.ofScalar (lf : LabelFrame) : LabelFrameSimd :=
  { kind        := LabelKindSimd.ofScalar lf.kind
    arity       := lf.arity
    resultArity := lf.resultArity
    vals        := lf.vals.map ValSimd.ofScalar
    rest        := embedScalarInstrs lf.rest }

structure CallFrameSimd where
  locals      : Array ValSimd
  resultArity : Nat
  labels      : List LabelFrameSimd
  deriving BEq, Repr

def CallFrameSimd.ofScalar (cf : CallFrame) : CallFrameSimd :=
  { locals      := cf.locals.map ValSimd.ofScalar
    resultArity := cf.resultArity
    labels      := cf.labels.map LabelFrameSimd.ofScalar }

structure ExecStateSimd where
  mem    : WasmMem
  cost   : WasmSimdCostVec
  frames : List CallFrameSimd
  deriving BEq, Repr

def ExecStateSimd.ofScalar (st : ExecState) : ExecStateSimd :=
  { mem    := st.mem
    cost   := WasmSimdCostVec.ofScalar st.cost
    frames := st.frames.map CallFrameSimd.ofScalar }

inductive StepOutcomeSimd where
  | cont (st : ExecStateSimd) (obs : List WasmSimdObsEvent)
  | halt (vals : List ValSimd) (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
  | trap (kind : TrapKind) (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
  deriving BEq, Repr

def StepOutcomeSimd.finalCost : StepOutcomeSimd → WasmSimdCostVec
  | .cont st _ => st.cost
  | .halt _ _ c _ => c
  | .trap _ _ c _ => c

def liftStepOutcome : StepOutcome → StepOutcomeSimd
  | .cont st obs => .cont (ExecStateSimd.ofScalar st) (obs.map liftObsEvent)
  | .halt vals mem cost obs =>
    .halt (vals.map ValSimd.ofScalar) mem (WasmSimdCostVec.ofScalar cost) (obs.map liftObsEvent)
  | .trap kind mem cost obs =>
    .trap kind mem (WasmSimdCostVec.ofScalar cost) (obs.map liftObsEvent)

inductive ExecOutcomeSimdObs where
  | ok (vals : List ValSimd) (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
  | trap (kind : TrapKind) (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
  | outOfFuel (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
  deriving DecidableEq, BEq, Repr

inductive ExecOutcomeSimd where
  | ok (vals : List ValSimd) (mem : WasmMem) (cost : WasmSimdCostVec)
  | trap (kind : TrapKind) (mem : WasmMem) (cost : WasmSimdCostVec)
  | outOfFuel (mem : WasmMem) (cost : WasmSimdCostVec)
  deriving DecidableEq, BEq, Repr

def liftExecOutcomeObs : ExecOutcomeObs → ExecOutcomeSimdObs
  | .ok vals mem cost obs =>
    .ok (vals.map ValSimd.ofScalar) mem (WasmSimdCostVec.ofScalar cost) (obs.map liftObsEvent)
  | .trap kind mem cost obs =>
    .trap kind mem (WasmSimdCostVec.ofScalar cost) (obs.map liftObsEvent)
  | .outOfFuel mem cost obs =>
    .outOfFuel mem (WasmSimdCostVec.ofScalar cost) (obs.map liftObsEvent)

def liftExecOutcome : ExecOutcome → ExecOutcomeSimd
  | .ok vals mem cost => .ok (vals.map ValSimd.ofScalar) mem (WasmSimdCostVec.ofScalar cost)
  | .trap kind mem cost => .trap kind mem (WasmSimdCostVec.ofScalar cost)
  | .outOfFuel mem cost => .outOfFuel mem (WasmSimdCostVec.ofScalar cost)

/-- Erase observations from an observed `wasm_simd128` execution outcome. -/
def eraseSimdObs : ExecOutcomeSimdObs → ExecOutcomeSimd
  | .ok vals mem cost _ => .ok vals mem cost
  | .trap kind mem cost _ => .trap kind mem cost
  | .outOfFuel mem cost _ => .outOfFuel mem cost

def ExecOutcomeSimdObs.finalCost : ExecOutcomeSimdObs → WasmSimdCostVec
  | .ok _ _ c _ => c
  | .trap _ _ c _ => c
  | .outOfFuel _ c _ => c

def ExecOutcomeSimd.finalCost : ExecOutcomeSimd → WasmSimdCostVec
  | .ok _ _ c => c
  | .trap _ _ c => c
  | .outOfFuel _ c => c

def WasmMem.forSimdModule (m : WasmSimdModule) : WasmMem :=
  match m.memory with
  | none => WasmMem.empty 0
  | some lim => WasmMem.empty lim.minPages

def finishCallFrameSimd (mem : WasmMem) (cost : WasmSimdCostVec) (carry : List ValSimd)
    (callerFrames : List CallFrameSimd) (preObs : List WasmSimdObsEvent) : StepOutcomeSimd :=
  match callerFrames with
  | [] =>
    .halt carry.reverse mem cost (preObs ++ [.ret, .halt cost])
  | caller :: outerCallers =>
    match caller.labels with
    | [] => .trap .invalidState mem cost (preObs ++ [.trap .invalidState])
    | cl :: restCl =>
      let caller' := { caller with labels := { cl with vals := carry ++ cl.vals } :: restCl }
      .cont { mem := mem, cost := cost, frames := caller' :: outerCallers } (preObs ++ [.ret])

def execBranchSimd (l : Nat) (curVals : List ValSimd) (labels : List LabelFrameSimd)
    (cf : CallFrameSimd) (callerFrames : List CallFrameSimd) (mem : WasmMem)
    (cost : WasmSimdCostVec) (preObs : List WasmSimdObsEvent) : StepOutcomeSimd :=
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
        let restarted : LabelFrameSimd := { target with vals := carry, rest := loopBody }
        let cf' := { cf with labels := restarted :: afterTarget }
        .cont { mem := mem, cost := cost, frames := cf' :: callerFrames } (preObs ++ [.br l])
      | .block | .if_ =>
        match afterTarget with
        | [] =>
          finishCallFrameSimd mem cost carry callerFrames (preObs ++ [.br l])
        | parent :: restParents =>
          let parent' := { parent with vals := carry ++ parent.vals }
          let cf' := { cf with labels := parent' :: restParents }
          .cont { mem := mem, cost := cost, frames := cf' :: callerFrames } (preObs ++ [.br l])
      | .func =>
        finishCallFrameSimd mem cost carry callerFrames (preObs ++ [.br l])

def boolToI32Simd (b : Bool) : ValSimd := .i32 (if b then 1#32 else 0#32)

def stepWithTrapSimd (kind : TrapKind) (mem : WasmMem) (cost : WasmSimdCostVec)
    (preObs : List WasmSimdObsEvent := []) : StepOutcomeSimd :=
  .trap kind mem cost (preObs ++ [.trap kind])

def updateTopLabelSimd (cf : CallFrameSimd) (restLabels : List LabelFrameSimd)
    (lf' : LabelFrameSimd) (callerFrames : List CallFrameSimd) (mem : WasmMem)
    (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent := []) : StepOutcomeSimd :=
  .cont { mem := mem, cost := cost, frames := { cf with labels := lf' :: restLabels } :: callerFrames } obs

def execLoadSimd (mem : WasmMem) (cost : WasmSimdCostVec) (cf : CallFrameSimd)
    (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd) (callerFrames : List CallFrameSimd)
    (restInstrs : List InstrSimd) (ma : MemArg) (width : Nat) (convert : Nat → ValSimd) :
    StepOutcomeSimd :=
  match lf.vals with
  | .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1 }
    let obs := [WasmSimdObsEvent.memLoad ea width]
    match mem.loadBytesNat ea width with
    | .ok raw =>
      updateTopLabelSimd cf restLabels { lf with vals := convert raw :: vs, rest := restInstrs }
        callerFrames mem cost' obs
    | .error tk =>
      stepWithTrapSimd tk mem cost' obs
  | _ => stepWithTrapSimd .invalidState mem cost

def execStore32Simd (mem : WasmMem) (cost : WasmSimdCostVec) (cf : CallFrameSimd)
    (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd) (callerFrames : List CallFrameSimd)
    (restInstrs : List InstrSimd) (ma : MemArg) (width : Nat) : StepOutcomeSimd :=
  match lf.vals with
  | .i32 val :: .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1 }
    let obs := [WasmSimdObsEvent.memStore ea width]
    match mem.storeBytesNat ea width val.toNat with
    | .ok mem' =>
      updateTopLabelSimd cf restLabels { lf with vals := vs, rest := restInstrs }
        callerFrames mem' cost' obs
    | .error tk =>
      stepWithTrapSimd tk mem cost' obs
  | _ => stepWithTrapSimd .invalidState mem cost

def execStore64Simd (mem : WasmMem) (cost : WasmSimdCostVec) (cf : CallFrameSimd)
    (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd) (callerFrames : List CallFrameSimd)
    (restInstrs : List InstrSimd) (ma : MemArg) (width : Nat) : StepOutcomeSimd :=
  match lf.vals with
  | .i64 val :: .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1 }
    let obs := [WasmSimdObsEvent.memStore ea width]
    match mem.storeBytesNat ea width val.toNat with
    | .ok mem' =>
      updateTopLabelSimd cf restLabels { lf with vals := vs, rest := restInstrs }
        callerFrames mem' cost' obs
    | .error tk =>
      stepWithTrapSimd tk mem cost' obs
  | _ => stepWithTrapSimd .invalidState mem cost

/-- Execute `v128.load`: exact 16-byte touch `[ea, ea + 16)` recorded as `memLoad16 ea`. -/
def execLoadV128 (mem : WasmMem) (cost : WasmSimdCostVec) (cf : CallFrameSimd)
    (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd) (callerFrames : List CallFrameSimd)
    (restInstrs : List InstrSimd) (ma : MemArg) : StepOutcomeSimd :=
  match lf.vals with
  | .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1, simd := 1 }
    let obs := [WasmSimdObsEvent.memLoad16 ea]
    match readV128 mem ea with
    | .ok v =>
      updateTopLabelSimd cf restLabels { lf with vals := .v128 v :: vs, rest := restInstrs }
        callerFrames mem cost' obs
    | .error tk =>
      stepWithTrapSimd tk mem cost' obs
  | _ => stepWithTrapSimd .invalidState mem cost

/-- Execute `v128.store`: exact 16-byte touch `[ea, ea + 16)` recorded as `memStore16 ea`. -/
def execStoreV128 (mem : WasmMem) (cost : WasmSimdCostVec) (cf : CallFrameSimd)
    (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd) (callerFrames : List CallFrameSimd)
    (restInstrs : List InstrSimd) (ma : MemArg) : StepOutcomeSimd :=
  match lf.vals with
  | .v128 val :: .i32 addr :: vs =>
    let ea := addr.toNat + ma.offset
    let cost' := cost.add { mem := 1, simd := 1 }
    let obs := [WasmSimdObsEvent.memStore16 ea]
    match writeV128 mem ea val with
    | .ok mem' =>
      updateTopLabelSimd cf restLabels { lf with vals := vs, rest := restInstrs }
        callerFrames mem' cost' obs
    | .error tk =>
      stepWithTrapSimd tk mem cost' obs
  | _ => stepWithTrapSimd .invalidState mem cost

/-- Single authoritative small-step transition for `wasm_simd128`. -/
def stepSimdObs (m : WasmSimdModule) (st : ExecStateSimd) : StepOutcomeSimd :=
  match st.frames with
  | [] => stepWithTrapSimd .invalidState st.mem st.cost
  | cf :: callerFrames =>
    match cf.labels with
    | [] => stepWithTrapSimd .invalidState st.mem st.cost
    | lf :: restLabels =>
      match lf.rest with
      | [] =>
        if lf.vals.length < lf.resultArity then
          stepWithTrapSimd .invalidState st.mem st.cost
        else
          let carry := lf.vals.take lf.resultArity
          match restLabels with
          | [] => finishCallFrameSimd st.mem st.cost carry callerFrames []
          | parent :: moreLabels =>
            let parent' := { parent with vals := carry ++ parent.vals }
            .cont { st with frames := { cf with labels := parent' :: moreLabels } :: callerFrames } []
      | ins :: restInstrs =>
        let contVal (v : ValSimd) (vs : List ValSimd) (dc : WasmSimdCostVec)
            (obs : List WasmSimdObsEvent := []) :=
          updateTopLabelSimd cf restLabels { lf with vals := v :: vs, rest := restInstrs }
            callerFrames st.mem (st.cost.add dc) obs
        let contStack (vs : List ValSimd) (dc : WasmSimdCostVec)
            (obs : List WasmSimdObsEvent := []) :=
          updateTopLabelSimd cf restLabels { lf with vals := vs, rest := restInstrs }
            callerFrames st.mem (st.cost.add dc) obs
        match ins with
        | .unreachable =>
          stepWithTrapSimd .unreachable st.mem (st.cost.add { branch := 1 })
        | .nop =>
          contStack lf.vals { alu := 1 }
        | .block bt body =>
          let inner : LabelFrameSimd :=
            { kind := .block, arity := bt.arity, resultArity := bt.arity, vals := [], rest := body }
          let outer : LabelFrameSimd := { lf with rest := restInstrs }
          .cont { st with
                  cost := st.cost.add { branch := 1 }
                  frames := { cf with labels := inner :: outer :: restLabels } :: callerFrames } []
        | .loop bt body =>
          let inner : LabelFrameSimd :=
            { kind := .loop body, arity := 0, resultArity := bt.arity, vals := [], rest := body }
          let outer : LabelFrameSimd := { lf with rest := restInstrs }
          .cont { st with
                  cost := st.cost.add { branch := 1 }
                  frames := { cf with labels := inner :: outer :: restLabels } :: callerFrames } []
        | .if_ bt thenBody elseOpt =>
          match lf.vals with
          | .i32 c :: vs =>
            let taken := c != 0#32
            let chosen := if taken then thenBody else elseOpt.getD []
            let inner : LabelFrameSimd :=
              { kind := .if_, arity := bt.arity, resultArity := bt.arity, vals := [], rest := chosen }
            let outer : LabelFrameSimd := { lf with vals := vs, rest := restInstrs }
            .cont { st with
                    cost := st.cost.add { branch := 1 }
                    frames := { cf with labels := inner :: outer :: restLabels } :: callerFrames }
              [.branch taken]
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .br l =>
          let labels' := { lf with rest := restInstrs } :: restLabels
          execBranchSimd l lf.vals labels' cf callerFrames st.mem (st.cost.add { branch := 1 }) []
        | .br_if l =>
          match lf.vals with
          | .i32 c :: vs =>
            let taken := c != 0#32
            let cost' := st.cost.add { branch := 1 }
            if taken then
              let labels' := { lf with vals := vs, rest := restInstrs } :: restLabels
              execBranchSimd l vs labels' cf callerFrames st.mem cost' [.branch true]
            else
              updateTopLabelSimd cf restLabels { lf with vals := vs, rest := restInstrs }
                callerFrames st.mem cost' [.branch false]
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .return_ =>
          if lf.vals.length < cf.resultArity then
            stepWithTrapSimd .invalidState st.mem st.cost
          else
            let carry := lf.vals.take cf.resultArity
            finishCallFrameSimd st.mem (st.cost.add { branch := 1 }) carry callerFrames []
        | .call fidx =>
          if st.frames.length ≥ MAX_CALL_DEPTH then
            stepWithTrapSimd .callStackExhausted st.mem (st.cost.add { call := 1 })
          else
            match funcTypeOfSimd? m fidx, m.codes[fidx]? with
            | some fty, some fb =>
              let arity := fty.params.length
              if lf.vals.length < arity then
                stepWithTrapSimd .invalidState st.mem st.cost
              else
                let args := (lf.vals.take arity).reverse
                let restVals := lf.vals.drop arity
                let defaultLocs := fb.locals.flatMap (fun d => List.replicate d.count (ValSimd.default d.ty))
                let calleeLocals := (args ++ defaultLocs).toArray
                let resArity := fty.results.length
                let calleeFrame : CallFrameSimd :=
                  { locals := calleeLocals
                    resultArity := resArity
                    labels := [{ kind := .func, arity := resArity, resultArity := resArity,
                                 vals := [], rest := fb.body }] }
                let caller' : CallFrameSimd :=
                  { cf with labels := { lf with vals := restVals, rest := restInstrs } :: restLabels }
                .cont { st with
                        cost := st.cost.add { call := 1 }
                        frames := calleeFrame :: caller' :: callerFrames } [.call fidx]
            | _, _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .drop =>
          match lf.vals with
          | _ :: vs => contStack vs { alu := 1 }
          | [] => stepWithTrapSimd .invalidState st.mem st.cost
        | .select =>
          match lf.vals with
          | .i32 c :: v2 :: v1 :: vs =>
            let chosen := if c != 0#32 then v1 else v2
            contVal chosen vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .local_get idx =>
          match cf.locals[idx]? with
          | some v => contVal v lf.vals { alu := 1 }
          | none => stepWithTrapSimd .invalidState st.mem st.cost
        | .local_set idx =>
          match lf.vals with
          | v :: vs =>
            if idx < cf.locals.size then
              let cf' := { cf with locals := cf.locals.set! idx v,
                                   labels := { lf with vals := vs, rest := restInstrs } :: restLabels }
              .cont { st with cost := st.cost.add { alu := 1 }, frames := cf' :: callerFrames } []
            else
              stepWithTrapSimd .invalidState st.mem st.cost
          | [] => stepWithTrapSimd .invalidState st.mem st.cost
        | .local_tee idx =>
          match lf.vals with
          | v :: vs =>
            if idx < cf.locals.size then
              let cf' := { cf with locals := cf.locals.set! idx v,
                                   labels := { lf with vals := v :: vs, rest := restInstrs } :: restLabels }
              .cont { st with cost := st.cost.add { alu := 1 }, frames := cf' :: callerFrames } []
            else
              stepWithTrapSimd .invalidState st.mem st.cost
          | [] => stepWithTrapSimd .invalidState st.mem st.cost
        -- Scalar memory loads
        | .i32_load ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4 (fun raw => .i32 (BitVec.ofNat 32 raw))
        | .i64_load ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 8 (fun raw => .i64 (BitVec.ofNat 64 raw))
        | .i32_load8_s ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i32 (BitVec.signExtend 32 (BitVec.ofNat 8 raw)))
        | .i32_load8_u ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i32 (BitVec.ofNat 32 raw))
        | .i32_load16_s ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i32 (BitVec.signExtend 32 (BitVec.ofNat 16 raw)))
        | .i32_load16_u ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i32 (BitVec.ofNat 32 raw))
        | .i64_load8_s ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 8 raw)))
        | .i64_load8_u ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
            (fun raw => .i64 (BitVec.ofNat 64 raw))
        | .i64_load16_s ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 16 raw)))
        | .i64_load16_u ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
            (fun raw => .i64 (BitVec.ofNat 64 raw))
        | .i64_load32_s ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
            (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 32 raw)))
        | .i64_load32_u ma =>
          execLoadSimd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
            (fun raw => .i64 (BitVec.ofNat 64 raw))
        -- Scalar memory stores
        | .i32_store ma => execStore32Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
        | .i64_store ma => execStore64Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 8
        | .i32_store8 ma => execStore32Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
        | .i32_store16 ma => execStore32Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
        | .i64_store8 ma => execStore64Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 1
        | .i64_store16 ma => execStore64Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 2
        | .i64_store32 ma => execStore64Simd st.mem st.cost cf lf restLabels callerFrames restInstrs ma 4
        | .memory_size =>
          contVal (.i32 (BitVec.ofNat 32 st.mem.pages)) lf.vals { mem := 1 }
        -- Scalar constants
        | .i32_const v => contVal (.i32 v) lf.vals { alu := 1 }
        | .i64_const v => contVal (.i64 v) lf.vals { alu := 1 }
        -- i32 comparisons
        | .i32_eqz =>
          match lf.vals with
          | .i32 a :: vs => contVal (boolToI32Simd (a == 0#32)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_eq =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (a == b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_ne =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (a != b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_lt_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toInt < b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_lt_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toNat < b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_gt_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toInt > b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_gt_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toNat > b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_le_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toInt ≤ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_le_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toNat ≤ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_ge_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toInt ≥ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_ge_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (boolToI32Simd (decide (a.toNat ≥ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        -- i64 comparisons
        | .i64_eqz =>
          match lf.vals with
          | .i64 a :: vs => contVal (boolToI32Simd (a == 0#64)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_eq =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (a == b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_ne =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (a != b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_lt_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toInt < b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_lt_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toNat < b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_gt_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toInt > b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_gt_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toNat > b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_le_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toInt ≤ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_le_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toNat ≤ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_ge_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toInt ≥ b.toInt))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_ge_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (boolToI32Simd (decide (a.toNat ≥ b.toNat))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        -- i32 unary & binary ops
        | .i32_clz =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (bvClz a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_ctz =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (bvCtz a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_popcnt =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (bvPopcnt a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_add =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a + b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_sub =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a - b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_mul =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a * b)) vs { mulDiv := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_div_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem32 true false a b]
            match wasmDivS32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_div_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem32 false false a b]
            match wasmDivU32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_rem_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem32 true true a b]
            match wasmRemS32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_rem_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem32 false true a b]
            match wasmRemU32 a b with
            | .ok r => contVal (.i32 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_and =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a &&& b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_or =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a ||| b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_xor =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (a ^^^ b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_shl =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (BitVec.shiftLeft a (b.toNat % 32))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_shr_s =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (BitVec.sshiftRight a (b.toNat % 32))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_shr_u =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (BitVec.ushiftRight a (b.toNat % 32))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_rotl =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (bvRotl a b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_rotr =>
          match lf.vals with
          | .i32 b :: .i32 a :: vs => contVal (.i32 (bvRotr a b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        -- i64 unary & binary ops
        | .i64_clz =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (bvClz a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_ctz =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (bvCtz a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_popcnt =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (bvPopcnt a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_add =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a + b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_sub =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a - b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_mul =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a * b)) vs { mulDiv := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_div_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem64 true false a b]
            match wasmDivS64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_div_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem64 false false a b]
            match wasmDivU64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_rem_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem64 true true a b]
            match wasmRemS64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_rem_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs =>
            let obs := [WasmSimdObsEvent.divRem64 false true a b]
            match wasmRemU64 a b with
            | .ok r => contVal (.i64 r) vs { mulDiv := 1 } obs
            | .error tk => stepWithTrapSimd tk st.mem (st.cost.add { mulDiv := 1 }) obs
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_and =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a &&& b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_or =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a ||| b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_xor =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (a ^^^ b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_shl =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (BitVec.shiftLeft a (b.toNat % 64))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_shr_s =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (BitVec.sshiftRight a (b.toNat % 64))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_shr_u =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (BitVec.ushiftRight a (b.toNat % 64))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_rotl =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (bvRotl a b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_rotr =>
          match lf.vals with
          | .i64 b :: .i64 a :: vs => contVal (.i64 (bvRotr a b)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        -- Scalar conversions & sign-extensions
        | .i32_wrap_i64 =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i32 (BitVec.ofNat 32 a.toNat)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_extend_i32_s =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i64 (BitVec.signExtend 64 a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_extend_i32_u =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i64 (BitVec.zeroExtend 64 a)) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_extend8_s =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (BitVec.signExtend 32 (BitVec.truncate 8 a))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32_extend16_s =>
          match lf.vals with
          | .i32 a :: vs => contVal (.i32 (BitVec.signExtend 32 (BitVec.truncate 16 a))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_extend8_s =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (BitVec.signExtend 64 (BitVec.truncate 8 a))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_extend16_s =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (BitVec.signExtend 64 (BitVec.truncate 16 a))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64_extend32_s =>
          match lf.vals with
          | .i64 a :: vs => contVal (.i64 (BitVec.signExtend 64 (BitVec.truncate 32 a))) vs { alu := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        -- `wasm_simd128` execution semantics
        | .v128_load ma =>
          execLoadV128 st.mem st.cost cf lf restLabels callerFrames restInstrs ma
        | .v128_store ma =>
          execStoreV128 st.mem st.cost cf lf restLabels callerFrames restInstrs ma
        | .v128_const v =>
          contVal (.v128 v) lf.vals { simd := 1 }
        | .v128_not =>
          match lf.vals with
          | .v128 a :: vs => contVal (.v128 (v128Not a)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .v128_and =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (v128And a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .v128_andnot =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (v128AndNot a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .v128_or =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (v128Or a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .v128_xor =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (v128Xor a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32x4_eq =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (i32x4Eq a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i32x4_extract_lane l =>
          match lf.vals with
          | .v128 a :: vs =>
            if l < 4 then contVal (.i32 (extractLaneI32x4 a l)) vs { simd := 1 }
            else stepWithTrapSimd .invalidState st.mem st.cost
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_splat =>
          match lf.vals with
          | .i64 x :: vs => contVal (.v128 (i64x2Splat x)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_extract_lane l =>
          match lf.vals with
          | .v128 a :: vs =>
            if l < 2 then contVal (.i64 (extractLaneI64x2 a l)) vs { simd := 1 }
            else stepWithTrapSimd .invalidState st.mem st.cost
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_replace_lane l =>
          match lf.vals with
          | .i64 x :: .v128 a :: vs =>
            if l < 2 then contVal (.v128 (i64x2ReplaceLane a l x)) vs { simd := 1 }
            else stepWithTrapSimd .invalidState st.mem st.cost
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_add =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (i64x2Add a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_sub =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (i64x2Sub a b)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_mul =>
          match lf.vals with
          | .v128 b :: .v128 a :: vs => contVal (.v128 (i64x2Mul a b)) vs { mulDiv := 1, simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_shl =>
          match lf.vals with
          | .i32 s :: .v128 a :: vs => contVal (.v128 (i64x2Shl a s)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost
        | .i64x2_shr_u =>
          match lf.vals with
          | .i32 s :: .v128 a :: vs => contVal (.v128 (i64x2ShrU a s)) vs { simd := 1 }
          | _ => stepWithTrapSimd .invalidState st.mem st.cost

def runSimdObsAux (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd)
    (revObs : List WasmSimdObsEvent) : ExecOutcomeSimdObs :=
  match fuel with
  | 0 => .outOfFuel st.mem st.cost revObs.reverse
  | fuel' + 1 =>
    match stepSimdObs m st with
    | .cont st' evs => runSimdObsAux m fuel' st' (evs.reverse ++ revObs)
    | .halt vals mem cost evs => .ok vals mem cost (evs.reverse ++ revObs).reverse
    | .trap kind mem cost evs => .trap kind mem cost (evs.reverse ++ revObs).reverse

def runSimdObs (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd) : ExecOutcomeSimdObs :=
  runSimdObsAux m fuel st []

def findExportedFuncSimd (m : WasmSimdModule) (name : String) : Option Nat :=
  match m.exports.find? (fun e => e.name == name) with
  | some { desc := .func idx, .. } => some idx
  | _ => none

/-- Build initial execution state for calling an exported function with strictly scalar
    `args : List Val` (host ABI rejects `v128` arguments and results). -/
def initExecStateSimd (m : WasmSimdModule) (fidx : Nat) (args : List Val) (initMem : WasmMem) :
    Option ExecStateSimd :=
  match funcTypeOfSimd? m fidx, m.codes[fidx]? with
  | some fty, some fb =>
    if fty.isHostAbiScalar && (args.map (fun v => ValTypeSimd.ofScalar v.typeOf) == fty.params) then
      let defaultLocs := fb.locals.flatMap (fun d => List.replicate d.count (ValSimd.default d.ty))
      let resArity := fty.results.length
      some
        { mem := initMem
          cost := WasmSimdCostVec.zero
          frames :=
            [{ locals := (args.map ValSimd.ofScalar ++ defaultLocs).toArray
               resultArity := resArity
               labels := [{ kind := .func, arity := resArity, resultArity := resArity,
                            vals := [], rest := fb.body }] }] }
    else
      none
  | _, _ => none

/-- Execute an exported function on `m` with observations and cost tracking. -/
def execSimdModuleObs (m : WasmSimdModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) : ExecOutcomeSimdObs :=
  match findExportedFuncSimd m exportName with
  | none => .trap .invalidState initMem WasmSimdCostVec.zero [.trap .invalidState]
  | some fidx =>
    match initExecStateSimd m fidx args initMem with
    | none => .trap .invalidState initMem WasmSimdCostVec.zero [.trap .invalidState]
    | some st0 => runSimdObs m fuel st0

/-- Ordinary execution semantics derived by erasing observations from `execSimdModuleObs`. -/
def execSimdModule (m : WasmSimdModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) : ExecOutcomeSimd :=
  eraseSimdObs (execSimdModuleObs m exportName args initMem fuel)

/-! ## 7. Proved Mathematical Laws -/

/-! ### 7.1 Lane & Bitwise Algebraic Laws -/

theorem extractLaneI64x2_mkI64x2_0 (lo hi : BitVec 64) :
    extractLaneI64x2 (mkI64x2 lo hi) 0 = lo := by
  unfold extractLaneI64x2 mkI64x2
  apply BitVec.eq_of_toNat_eq
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.isLt
  simp only [BitVec.toNat_ofNat]
  have hlt : lo.toNat + hi.toNat * 2 ^ 64 < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ (64 * 0) = lo.toNat + hi.toNat * 2 ^ 64 := by simp
  rw [hdiv]
  have hmod : (lo.toNat + hi.toNat * 2 ^ 64) % 2 ^ 64 = lo.toNat := by omega
  exact hmod

theorem extractLaneI64x2_mkI64x2_1 (lo hi : BitVec 64) :
    extractLaneI64x2 (mkI64x2 lo hi) 1 = hi := by
  unfold extractLaneI64x2 mkI64x2
  apply BitVec.eq_of_toNat_eq
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.isLt
  simp only [BitVec.toNat_ofNat]
  have hlt : lo.toNat + hi.toNat * 2 ^ 64 < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ (64 * 1) = hi.toNat := by omega
  rw [hdiv, Nat.mod_eq_of_lt hhi]

theorem extractLaneI32x4_mkI32x4 (l0 l1 l2 l3 : BitVec 32) (k : Nat) (hk : k < 4) :
    extractLaneI32x4 (mkI32x4 l0 l1 l2 l3) k =
      match k with
      | 0 => l0
      | 1 => l1
      | 2 => l2
      | _ => l3 := by
  have h0 : l0.toNat < 2 ^ 32 := l0.isLt
  have h1 : l1.toNat < 2 ^ 32 := l1.isLt
  have h2 : l2.toNat < 2 ^ 32 := l2.isLt
  have h3 : l3.toNat < 2 ^ 32 := l3.isLt
  have hlt : l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96 < 2 ^ 128 := by omega
  match k with
  | 0 =>
    unfold extractLaneI32x4 mkI32x4
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  | 1 =>
    unfold extractLaneI32x4 mkI32x4
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  | 2 =>
    unfold extractLaneI32x4 mkI32x4
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  | 3 =>
    unfold extractLaneI32x4 mkI32x4
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  | _ + 4 => omega

theorem i64x2_extract_splat (x : BitVec 64) (l : Nat) (hl : l < 2) :
    extractLaneI64x2 (i64x2Splat x) l = x := by
  unfold i64x2Splat
  match l with
  | 0 => exact extractLaneI64x2_mkI64x2_0 x x
  | 1 => exact extractLaneI64x2_mkI64x2_1 x x
  | _ + 2 => omega

theorem i64x2_extract_replace_same (v : BitVec 128) (l : Nat) (x : BitVec 64) (hl : l < 2) :
    extractLaneI64x2 (i64x2ReplaceLane v l x) l = x := by
  unfold i64x2ReplaceLane
  match l with
  | 0 => simp [extractLaneI64x2_mkI64x2_0]
  | 1 => simp [extractLaneI64x2_mkI64x2_1]
  | _ + 2 => omega

theorem i64x2_extract_replace_other (v : BitVec 128) (l1 l2 : Nat) (x : BitVec 64)
    (h1 : l1 < 2) (h2 : l2 < 2) (hne : l1 ≠ l2) :
    extractLaneI64x2 (i64x2ReplaceLane v l1 x) l2 = extractLaneI64x2 v l2 := by
  unfold i64x2ReplaceLane
  match l1, l2 with
  | 0, 1 => simp [extractLaneI64x2_mkI64x2_1]
  | 1, 0 => simp [extractLaneI64x2_mkI64x2_0]
  | 0, 0 | 1, 1 => exact absurd rfl hne
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem i64x2_add_lanes (a b : BitVec 128) (l : Nat) (hl : l < 2) :
    extractLaneI64x2 (i64x2Add a b) l = extractLaneI64x2 a l + extractLaneI64x2 b l := by
  unfold i64x2Add
  match l with
  | 0 => exact extractLaneI64x2_mkI64x2_0 _ _
  | 1 => exact extractLaneI64x2_mkI64x2_1 _ _
  | _ + 2 => omega

theorem i64x2_sub_lanes (a b : BitVec 128) (l : Nat) (hl : l < 2) :
    extractLaneI64x2 (i64x2Sub a b) l = extractLaneI64x2 a l - extractLaneI64x2 b l := by
  unfold i64x2Sub
  match l with
  | 0 => exact extractLaneI64x2_mkI64x2_0 _ _
  | 1 => exact extractLaneI64x2_mkI64x2_1 _ _
  | _ + 2 => omega

theorem i64x2_mul_lanes (a b : BitVec 128) (l : Nat) (hl : l < 2) :
    extractLaneI64x2 (i64x2Mul a b) l = extractLaneI64x2 a l * extractLaneI64x2 b l := by
  unfold i64x2Mul
  match l with
  | 0 => exact extractLaneI64x2_mkI64x2_0 _ _
  | 1 => exact extractLaneI64x2_mkI64x2_1 _ _
  | _ + 2 => omega

theorem i64x2_shl_lanes (a : BitVec 128) (s : BitVec 32) (l : Nat) (hl : l < 2) :
    extractLaneI64x2 (i64x2Shl a s) l = BitVec.shiftLeft (extractLaneI64x2 a l) (s.toNat % 64) := by
  unfold i64x2Shl
  match l with
  | 0 => exact extractLaneI64x2_mkI64x2_0 _ _
  | 1 => exact extractLaneI64x2_mkI64x2_1 _ _
  | _ + 2 => omega

theorem i64x2_shr_u_lanes (a : BitVec 128) (s : BitVec 32) (l : Nat) (hl : l < 2) :
    extractLaneI64x2 (i64x2ShrU a s) l = BitVec.ushiftRight (extractLaneI64x2 a l) (s.toNat % 64) := by
  unfold i64x2ShrU
  match l with
  | 0 => exact extractLaneI64x2_mkI64x2_0 _ _
  | 1 => exact extractLaneI64x2_mkI64x2_1 _ _
  | _ + 2 => omega

theorem i32x4_eq_lanes (a b : BitVec 128) (l : Nat) (hl : l < 4) :
    extractLaneI32x4 (i32x4Eq a b) l =
      if extractLaneI32x4 a l == extractLaneI32x4 b l then 0xFFFFFFFF#32 else 0x00000000#32 := by
  unfold i32x4Eq
  rw [extractLaneI32x4_mkI32x4 _ _ _ _ l hl]
  match l with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => omega

theorem v128_andnot_def (a b : BitVec 128) :
    v128AndNot a b = v128And a (v128Not b) := rfl

theorem v128_not_not (a : BitVec 128) :
    v128Not (v128Not a) = a := by
  unfold v128Not
  exact BitVec.not_not

theorem v128_and_comm (a b : BitVec 128) :
    v128And a b = v128And b a := by
  unfold v128And
  exact BitVec.and_comm a b

theorem v128_or_comm (a b : BitVec 128) :
    v128Or a b = v128Or b a := by
  unfold v128Or
  exact BitVec.or_comm a b

theorem v128_xor_comm (a b : BitVec 128) :
    v128Xor a b = v128Xor b a := by
  unfold v128Xor
  exact BitVec.xor_comm a b

theorem v128_xor_self (a : BitVec 128) :
    v128Xor a a = 0#128 := by
  unfold v128Xor
  exact BitVec.xor_self

/-! ### 7.2 Little-Endian 16-Byte Memory Round-Trip (`readV128_writeV128`) & OOB Traps -/

private theorem array_size_set! {α : Type} [Inhabited α] (arr : Array α) (i : Nat) (x : α) :
    (arr.set! i x).size = arr.size := by
  simp [Array.set!]

private theorem array_getD_set!_self (arr : Array UInt8) (i : Nat) (x : UInt8) (h : i < arr.size) :
    (arr.set! i x).getD i 0 = x := by
  simp [Array.set!, Array.setIfInBounds, h, Array.getD]

private theorem array_getD_set!_ne (arr : Array UInt8) (i j : Nat) (x : UInt8) (hne : i ≠ j) :
    (arr.set! i x).getD j 0 = arr.getD j 0 := by
  by_cases hi : i < arr.size
  · by_cases hj : j < arr.size
    · simp [Array.set!, Array.setIfInBounds, hi, hj, Array.getD, Array.getElem_set_ne, hne]
    · simp [Array.set!, Array.setIfInBounds, hi, hj, Array.getD]
  · simp [Array.set!, Array.setIfInBounds, hi, Array.getD]

private theorem storeBytesNat_go_size (ea w i remVal : Nat) (arr : Array UInt8) :
    (WasmMem.storeBytesNat.go ea w i remVal arr).size = arr.size := by
  obtain ⟨k, hk⟩ : ∃ k, w - i = k := ⟨w - i, rfl⟩
  induction k generalizing i remVal arr with
  | zero =>
    rw [WasmMem.storeBytesNat.go.eq_def]
    have hnot : ¬ (i < w) := by omega
    simp [hnot]
  | succ k' ih =>
    rw [WasmMem.storeBytesNat.go.eq_def]
    have hlt : i < w := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (remVal / 256) (arr.set! (ea + i) (UInt8.ofNat (remVal % 256))) (by omega)]
    exact array_size_set! arr (ea + i) _

private theorem storeBytesNat_go_getD_lt (ea w i j remVal : Nat) (arr : Array UInt8)
    (hj : j < i) :
    (WasmMem.storeBytesNat.go ea w i remVal arr).getD (ea + j) 0 = arr.getD (ea + j) 0 := by
  obtain ⟨k, hk⟩ : ∃ k, w - i = k := ⟨w - i, rfl⟩
  induction k generalizing i remVal arr with
  | zero =>
    rw [WasmMem.storeBytesNat.go.eq_def]
    have hnot : ¬ (i < w) := by omega
    simp [hnot]
  | succ k' ih =>
    rw [WasmMem.storeBytesNat.go.eq_def]
    have hlt : i < w := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (remVal / 256) (arr.set! (ea + i) (UInt8.ofNat (remVal % 256))) (by omega) (by omega)]
    exact array_getD_set!_ne arr (ea + i) (ea + j) _ (by omega)

private theorem storeBytesNat_go_getD_range (ea w i j remVal : Nat) (arr : Array UInt8)
    (hbound : ea + w ≤ arr.size) (hij : i ≤ j) (hjw : j < w) :
    ((WasmMem.storeBytesNat.go ea w i remVal arr).getD (ea + j) 0).toNat =
      (remVal / 256 ^ (j - i)) % 256 := by
  obtain ⟨k, hk⟩ : ∃ k, w - i = k := ⟨w - i, rfl⟩
  induction k generalizing i remVal arr with
  | zero => omega
  | succ k' ih =>
    rw [WasmMem.storeBytesNat.go.eq_def]
    have hlt : i < w := by omega
    simp only [hlt, ↓reduceIte]
    by_cases heq : i = j
    · subst heq
      rw [storeBytesNat_go_getD_lt ea w (i + 1) i (remVal / 256) _ (by omega)]
      rw [array_getD_set!_self arr (ea + i) _ (by omega)]
      have hmod256 : remVal % 256 < 256 := Nat.mod_lt _ (by omega)
      simp [Nat.mod_eq_of_lt hmod256]
    · have hsize : ea + w ≤ (arr.set! (ea + i) (UInt8.ofNat (remVal % 256))).size := by
        rw [array_size_set!]; exact hbound
      rw [ih (i + 1) (remVal / 256) _ hsize (by omega) (by omega)]
      have hsub : j - i = (j - (i + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

private theorem loadBytesNat_go_eq (mem : WasmMem) (ea v : Nat) :
    ∀ (k acc : Nat),
      (∀ j < k, (mem.bytes.getD (ea + j) 0).toNat = (v / 256 ^ j) % 256) →
      WasmMem.loadBytesNat.go mem ea k acc = acc * 256 ^ k + v % 256 ^ k := by
  intro k
  induction k with
  | zero =>
    intro acc _
    simp [WasmMem.loadBytesNat.go, Nat.mod_one]
  | succ k' ih =>
    intro acc hall
    simp only [WasmMem.loadBytesNat.go]
    rw [ih (acc * 256 + (mem.bytes.getD (ea + k') 0).toNat) (fun j hj => hall j (by omega))]
    rw [hall k' (by omega)]
    have hpow : 256 ^ (k' + 1) = 256 * 256 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdecomp : v % (256 * 256 ^ k') = (v / 256 ^ k') % 256 * 256 ^ k' + v % 256 ^ k' := by
      have h1 := Nat.div_add_mod (v % (256 * 256 ^ k')) (256 ^ k')
      have h2 : (v % (256 * 256 ^ k')) / 256 ^ k' = (v / 256 ^ k') % 256 := by
        rw [Nat.mod_mul_left_div_self]
      have h3 : (v % (256 * 256 ^ k')) % 256 ^ k' = v % 256 ^ k' := by
        rw [Nat.mod_mul_left_mod]
      rw [h2, h3] at h1
      rw [Nat.mul_comm] at h1
      exact h1.symm
    rw [hpow, hdecomp, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- Little-endian 16-byte `v128` memory round-trip theorem:
    writing `v` at any in-bounds address `ea` (`ea + 16 ≤ mem.byteLen`) and
    immediately reading `16` bytes back yields the exact `v : BitVec 128`. -/
theorem readV128_writeV128 (mem : WasmMem) (ea : Nat) (v : BitVec 128)
    (hbounds : ea + 16 ≤ mem.byteLen) :
    ∃ mem', writeV128 mem ea v = .ok mem' ∧ readV128 mem' ea = .ok v := by
  unfold writeV128 readV128 V128_BYTE_WIDTH WasmMem.storeBytesNat WasmMem.loadBytesNat
  unfold WasmMem.byteLen at hbounds
  simp only [hbounds, ↓reduceIte]
  refine ⟨{ mem with bytes := WasmMem.storeBytesNat.go ea 16 0 v.toNat mem.bytes }, rfl, ?_⟩
  have hsize : ({ mem with bytes := WasmMem.storeBytesNat.go ea 16 0 v.toNat mem.bytes } : WasmMem).bytes.size =
      mem.bytes.size := storeBytesNat_go_size ea 16 0 v.toNat mem.bytes
  have hbounds' : ea + 16 ≤ ({ mem with bytes := WasmMem.storeBytesNat.go ea 16 0 v.toNat mem.bytes } : WasmMem).bytes.size := by
    rw [hsize]; exact hbounds
  simp only [hbounds', ↓reduceIte, bind, Except.bind, pure, Except.pure]
  have hbytes : ∀ j < 16,
      (({ mem with bytes := WasmMem.storeBytesNat.go ea 16 0 v.toNat mem.bytes } : WasmMem).bytes.getD (ea + j) 0).toNat =
        (v.toNat / 256 ^ j) % 256 := by
    intro j hj
    have hr := storeBytesNat_go_getD_range ea 16 0 j v.toNat mem.bytes hbounds (Nat.zero_le j) hj
    simpa using hr
  rw [loadBytesNat_go_eq _ ea v.toNat 16 0 hbytes]
  have hvlt : v.toNat < 256 ^ 16 := by
    have : v.toNat < 2 ^ 128 := v.isLt
    have hpow : (256 ^ 16 : Nat) = 2 ^ 128 := by decide
    omega
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hvlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Any out-of-bounds `v128.load` (including 32-bit `addr + offset` overflow without wrap) traps. -/
theorem execSimd_v128_oob_load_traps (mem : WasmMem) (addr : BitVec 32) (ma : MemArg)
    (hoob : mem.byteLen < addr.toNat + ma.offset + 16) :
    readV128 mem (addr.toNat + ma.offset) = .error .memOutOfBounds := by
  unfold readV128 V128_BYTE_WIDTH
  rw [exec_oob_load_traps mem addr ma 16 hoob]
  rfl

/-- Any out-of-bounds `v128.store` (including 32-bit `addr + offset` overflow without wrap) traps. -/
theorem execSimd_v128_oob_store_traps (mem : WasmMem) (addr : BitVec 32) (ma : MemArg)
    (v : BitVec 128) (hoob : mem.byteLen < addr.toNat + ma.offset + 16) :
    writeV128 mem (addr.toNat + ma.offset) v = .error .memOutOfBounds := by
  unfold writeV128 V128_BYTE_WIDTH
  exact exec_oob_store_traps mem addr ma 16 v.toNat hoob

/-! ### 7.3 Cost Model Monotonicity & Additivity Laws -/

theorem simd_cost_zero_left (c : WasmSimdCostVec) : WasmSimdCostVec.zero.add c = c := by
  cases c; simp [WasmSimdCostVec.zero, WasmSimdCostVec.add]

theorem simd_cost_zero_right (c : WasmSimdCostVec) : c.add WasmSimdCostVec.zero = c := by
  cases c; simp [WasmSimdCostVec.zero, WasmSimdCostVec.add]

theorem simd_cost_add_assoc (a b c : WasmSimdCostVec) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [WasmSimdCostVec.add, Nat.add_assoc]

theorem WasmSimdCostVec.le_refl (c : WasmSimdCostVec) : c.le c :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem WasmSimdCostVec.le_trans {a b c : WasmSimdCostVec} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2 hbc.2.2.2.2.2⟩

theorem WasmSimdCostVec.le_add_right (a b : WasmSimdCostVec) : a.le (a.add b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
   Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem finishCallFrameSimd_cost_mono {mem : WasmMem} {c0 c : WasmSimdCostVec}
    {carry : List ValSimd} {callers : List CallFrameSimd} {preObs : List WasmSimdObsEvent}
    (hle : c0.le c) :
    c0.le (finishCallFrameSimd mem c carry callers preObs).finalCost := by
  cases callers with
  | nil => exact hle
  | cons caller outer =>
    unfold finishCallFrameSimd
    dsimp only
    cases caller.labels with
    | nil => exact hle
    | cons _ _ => exact hle

private theorem execBranchSimd_cost_mono {l : Nat} {curVals : List ValSimd}
    {labels : List LabelFrameSimd} {cf : CallFrameSimd} {callers : List CallFrameSimd}
    {mem : WasmMem} {c0 c : WasmSimdCostVec} {preObs : List WasmSimdObsEvent} (hle : c0.le c) :
    c0.le (execBranchSimd l curVals labels cf callers mem c preObs).finalCost := by
  unfold execBranchSimd
  cases labels[l]? with
  | none => exact hle
  | some target =>
    dsimp only
    split
    · exact hle
    · cases target.kind with
      | loop _ => exact hle
      | block | if_ =>
        dsimp only
        cases labels.drop (l + 1) with
        | nil => exact finishCallFrameSimd_cost_mono hle
        | cons _ _ => exact hle
      | func => exact finishCallFrameSimd_cost_mono hle

private theorem execLoadSimd_cost_mono {mem : WasmMem} {cost : WasmSimdCostVec} {cf : CallFrameSimd}
    {lf : LabelFrameSimd} {restLabels : List LabelFrameSimd} {callers : List CallFrameSimd}
    {restInstrs : List InstrSimd} {ma : MemArg} {w : Nat} {conv : Nat → ValSimd} :
    cost.le (execLoadSimd mem cost cf lf restLabels callers restInstrs ma w conv).finalCost := by
  unfold execLoadSimd
  cases lf.vals with
  | nil => exact WasmSimdCostVec.le_refl cost
  | cons v _ =>
    dsimp only
    cases v with
    | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
    | i32 addr =>
      dsimp only
      cases mem.loadBytesNat (addr.toNat + ma.offset) w <;> exact WasmSimdCostVec.le_add_right cost _

private theorem execStore32Simd_cost_mono {mem : WasmMem} {cost : WasmSimdCostVec}
    {cf : CallFrameSimd} {lf : LabelFrameSimd} {restLabels : List LabelFrameSimd}
    {callers : List CallFrameSimd} {restInstrs : List InstrSimd} {ma : MemArg} {w : Nat} :
    cost.le (execStore32Simd mem cost cf lf restLabels callers restInstrs ma w).finalCost := by
  unfold execStore32Simd
  cases lf.vals with
  | nil => exact WasmSimdCostVec.le_refl cost
  | cons v1 r1 =>
    dsimp only
    cases v1 with
    | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
    | i32 val =>
      cases r1 with
      | nil => exact WasmSimdCostVec.le_refl cost
      | cons v2 _ =>
        cases v2 with
        | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
        | i32 addr =>
          dsimp only
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat <;>
            exact WasmSimdCostVec.le_add_right cost _

private theorem execStore64Simd_cost_mono {mem : WasmMem} {cost : WasmSimdCostVec}
    {cf : CallFrameSimd} {lf : LabelFrameSimd} {restLabels : List LabelFrameSimd}
    {callers : List CallFrameSimd} {restInstrs : List InstrSimd} {ma : MemArg} {w : Nat} :
    cost.le (execStore64Simd mem cost cf lf restLabels callers restInstrs ma w).finalCost := by
  unfold execStore64Simd
  cases lf.vals with
  | nil => exact WasmSimdCostVec.le_refl cost
  | cons v1 r1 =>
    dsimp only
    cases v1 with
    | i32 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
    | i64 val =>
      cases r1 with
      | nil => exact WasmSimdCostVec.le_refl cost
      | cons v2 _ =>
        cases v2 with
        | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
        | i32 addr =>
          dsimp only
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat <;>
            exact WasmSimdCostVec.le_add_right cost _

private theorem execLoadV128_cost_mono {mem : WasmMem} {cost : WasmSimdCostVec}
    {cf : CallFrameSimd} {lf : LabelFrameSimd} {restLabels : List LabelFrameSimd}
    {callers : List CallFrameSimd} {restInstrs : List InstrSimd} {ma : MemArg} :
    cost.le (execLoadV128 mem cost cf lf restLabels callers restInstrs ma).finalCost := by
  unfold execLoadV128
  cases lf.vals with
  | nil => exact WasmSimdCostVec.le_refl cost
  | cons v _ =>
    dsimp only
    cases v with
    | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
    | i32 addr =>
      dsimp only
      cases readV128 mem (addr.toNat + ma.offset) <;> exact WasmSimdCostVec.le_add_right cost _

private theorem execStoreV128_cost_mono {mem : WasmMem} {cost : WasmSimdCostVec}
    {cf : CallFrameSimd} {lf : LabelFrameSimd} {restLabels : List LabelFrameSimd}
    {callers : List CallFrameSimd} {restInstrs : List InstrSimd} {ma : MemArg} :
    cost.le (execStoreV128 mem cost cf lf restLabels callers restInstrs ma).finalCost := by
  unfold execStoreV128
  cases lf.vals with
  | nil => exact WasmSimdCostVec.le_refl cost
  | cons v1 r1 =>
    dsimp only
    cases v1 with
    | i32 _ | i64 _ => exact WasmSimdCostVec.le_refl cost
    | v128 val =>
      cases r1 with
      | nil => exact WasmSimdCostVec.le_refl cost
      | cons v2 _ =>
        cases v2 with
        | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl cost
        | i32 addr =>
          dsimp only
          cases writeV128 mem (addr.toNat + ma.offset) val <;> exact WasmSimdCostVec.le_add_right cost _

/-- Single-step cost monotonicity for `wasm_simd128`. -/
theorem stepSimdObs_cost_mono (m : WasmSimdModule) (st : ExecStateSimd) :
    st.cost.le (stepSimdObs m st).finalCost := by
  unfold stepSimdObs
  cases hfr : st.frames with
  | nil => exact WasmSimdCostVec.le_refl _
  | cons cf callers =>
    dsimp only
    cases hlb : cf.labels with
    | nil => exact WasmSimdCostVec.le_refl _
    | cons lf restLabels =>
      dsimp only
      cases hrest : lf.rest with
      | nil =>
        dsimp only
        split
        · exact WasmSimdCostVec.le_refl _
        · cases restLabels with
          | nil => exact finishCallFrameSimd_cost_mono (WasmSimdCostVec.le_refl _)
          | cons _ _ => exact WasmSimdCostVec.le_refl _
      | cons ins restInstrs =>
        dsimp only
        cases ins with
        | unreachable | nop | block _ _ | loop _ _ | memory_size
        | i32_const _ | i64_const _ | v128_const _ =>
          exact WasmSimdCostVec.le_add_right _ _
        | if_ _ _ _ =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v _ =>
            dsimp only
            cases v <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _
        | br _ => exact execBranchSimd_cost_mono (WasmSimdCostVec.le_add_right _ _)
        | br_if _ =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v _ =>
            dsimp only
            cases v with
            | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl _
            | i32 _ =>
              dsimp only
              split
              · exact execBranchSimd_cost_mono (WasmSimdCostVec.le_add_right _ _)
              · exact WasmSimdCostVec.le_add_right _ _
        | return_ =>
          dsimp only
          split
          · exact WasmSimdCostVec.le_refl _
          · exact finishCallFrameSimd_cost_mono (WasmSimdCostVec.le_add_right _ _)
        | call fidx =>
          dsimp only
          split
          · exact WasmSimdCostVec.le_add_right _ _
          · cases funcTypeOfSimd? m fidx <;> cases m.codes[fidx]? <;> dsimp only
            all_goals first
              | exact WasmSimdCostVec.le_refl _
              | (split <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _)
        | drop =>
          cases lf.vals <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _
        | select =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl _
            | i32 _ =>
              cases r1 with
              | nil => exact WasmSimdCostVec.le_refl _
              | cons _ r2 =>
                cases r2 <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _
        | local_get idx =>
          dsimp only
          cases cf.locals[idx]? <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _
        | local_set _ | local_tee _ =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons _ _ =>
            dsimp only; split <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _
        | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
        | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
          exact execLoadSimd_cost_mono
        | i32_store _ | i32_store8 _ | i32_store16 _ => exact execStore32Simd_cost_mono
        | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ => exact execStore64Simd_cost_mono
        | v128_load _ => exact execLoadV128_cost_mono
        | v128_store _ => exact execStoreV128_cost_mono
        | i32_eqz | i32_clz | i32_ctz | i32_popcnt | i64_extend_i32_s | i64_extend_i32_u
        | i32_extend8_s | i32_extend16_s | i64_eqz | i64_clz | i64_ctz | i64_popcnt
        | i32_wrap_i64 | i64_extend8_s | i64_extend16_s | i64_extend32_s
        | v128_not | i64x2_splat =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v _ =>
            dsimp only
            cases v <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _
        | i32x4_extract_lane _ | i64x2_extract_lane _ =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v _ =>
            dsimp only
            cases v with
            | i32 _ | i64 _ => exact WasmSimdCostVec.le_refl _
            | v128 _ =>
              dsimp only
              split
              · exact WasmSimdCostVec.le_add_right _ _
              · exact WasmSimdCostVec.le_refl _
        | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
        | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
        | i32_add | i32_sub | i32_mul | i32_and | i32_or | i32_xor
        | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
        | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
        | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
        | i64_add | i64_sub | i64_mul | i64_and | i64_or | i64_xor
        | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr
        | v128_and | v128_andnot | v128_or | v128_xor | i32x4_eq
        | i64x2_add | i64x2_sub | i64x2_mul | i64x2_shl | i64x2_shr_u =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 <;> first
              | exact WasmSimdCostVec.le_refl _
              | (cases r1 with
                 | nil => exact WasmSimdCostVec.le_refl _
                 | cons v2 _ =>
                   cases v2 <;> first | exact WasmSimdCostVec.le_refl _ | exact WasmSimdCostVec.le_add_right _ _)
        | i64x2_replace_lane _ =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i32 _ | v128 _ => exact WasmSimdCostVec.le_refl _
            | i64 _ =>
              cases r1 with
              | nil => exact WasmSimdCostVec.le_refl _
              | cons v2 _ =>
                cases v2 with
                | i32 _ | i64 _ => exact WasmSimdCostVec.le_refl _
                | v128 _ =>
                  dsimp only
                  split
                  · exact WasmSimdCostVec.le_add_right _ _
                  · exact WasmSimdCostVec.le_refl _
        | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl _
            | i32 b =>
              cases r1 with
              | nil => exact WasmSimdCostVec.le_refl _
              | cons v2 _ =>
                cases v2 with
                | i64 _ | v128 _ => exact WasmSimdCostVec.le_refl _
                | i32 a =>
                  dsimp only
                  first
                    | (cases wasmDivS32 a b <;> exact WasmSimdCostVec.le_add_right _ _)
                    | (cases wasmDivU32 a b <;> exact WasmSimdCostVec.le_add_right _ _)
                    | (cases wasmRemS32 a b <;> exact WasmSimdCostVec.le_add_right _ _)
                    | (cases wasmRemU32 a b <;> exact WasmSimdCostVec.le_add_right _ _)
        | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u =>
          cases lf.vals with
          | nil => exact WasmSimdCostVec.le_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i32 _ | v128 _ => exact WasmSimdCostVec.le_refl _
            | i64 b =>
              cases r1 with
              | nil => exact WasmSimdCostVec.le_refl _
              | cons v2 _ =>
                cases v2 with
                | i32 _ | v128 _ => exact WasmSimdCostVec.le_refl _
                | i64 a =>
                  dsimp only
                  first
                    | (cases wasmDivS64 a b <;> exact WasmSimdCostVec.le_add_right _ _)
                    | (cases wasmDivU64 a b <;> exact WasmSimdCostVec.le_add_right _ _)
                    | (cases wasmRemS64 a b <;> exact WasmSimdCostVec.le_add_right _ _)
                    | (cases wasmRemU64 a b <;> exact WasmSimdCostVec.le_add_right _ _)

/-- Multi-step cost monotonicity for `wasm_simd128`. -/
theorem simd_cost_monotone (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd)
    (revObs : List WasmSimdObsEvent) :
    st.cost.le (runSimdObsAux m fuel st revObs).finalCost := by
  induction fuel generalizing st revObs with
  | zero => exact WasmSimdCostVec.le_refl st.cost
  | succ fuel' ih =>
    unfold runSimdObsAux
    have hstep := stepSimdObs_cost_mono m st
    cases h : stepSimdObs m st with
    | cont st' evs =>
      rw [h] at hstep
      exact WasmSimdCostVec.le_trans hstep (ih st' (evs.reverse ++ revObs))
    | halt vals mem cost evs =>
      rw [h] at hstep; exact hstep
    | trap kind mem cost evs =>
      rw [h] at hstep; exact hstep

/-! ### 7.4 Observation Erasure, Independence, Determinism & Fuel Monotonicity -/

theorem eraseObs_execSimdModuleObs_eq_execSimdModule (m : WasmSimdModule) (exportName : String)
    (args : List Val) (initMem : WasmMem) (fuel : Nat) :
    eraseSimdObs (execSimdModuleObs m exportName args initMem fuel) =
      execSimdModule m exportName args initMem fuel := rfl

theorem runSimdObsAux_obs_independent (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd)
    (obs1 obs2 : List WasmSimdObsEvent) :
    eraseSimdObs (runSimdObsAux m fuel st obs1) = eraseSimdObs (runSimdObsAux m fuel st obs2) := by
  induction fuel generalizing st obs1 obs2 with
  | zero => rfl
  | succ fuel' ih =>
    unfold runSimdObsAux
    cases stepSimdObs m st with
    | cont st' evs => exact ih st' (evs.reverse ++ obs1) (evs.reverse ++ obs2)
    | halt _ _ _ _ => rfl
    | trap _ _ _ _ => rfl

theorem execSimdModuleObs_deterministic (m : WasmSimdModule) (exportName : String)
    (args : List Val) (initMem : WasmMem) (fuel : Nat) {r1 r2 : ExecOutcomeSimdObs}
    (h1 : execSimdModuleObs m exportName args initMem fuel = r1)
    (h2 : execSimdModuleObs m exportName args initMem fuel = r2) : r1 = r2 := by
  rw [← h1, ← h2]

theorem runSimdObsAux_fuel_mono_ok (m : WasmSimdModule) (k k' : Nat) (st : ExecStateSimd)
    (revObs : List WasmSimdObsEvent) (vals : List ValSimd) (mem : WasmMem)
    (cost : WasmSimdCostVec) (tr : List WasmSimdObsEvent) (hle : k ≤ k')
    (hok : runSimdObsAux m k st revObs = .ok vals mem cost tr) :
    runSimdObsAux m k' st revObs = .ok vals mem cost tr := by
  induction k generalizing k' st revObs with
  | zero => simp [runSimdObsAux] at hok
  | succ n ih =>
    cases k' with
    | zero => omega
    | succ n' =>
      unfold runSimdObsAux at hok ⊢
      cases hstep : stepSimdObs m st with
      | cont st' evs =>
        rw [hstep] at hok
        exact ih n' st' (evs.reverse ++ revObs) (Nat.le_of_succ_le_succ hle) hok
      | halt _ _ _ _ => rw [hstep] at hok; exact hok
      | trap _ _ _ _ => rw [hstep] at hok; cases hok

theorem runSimdObsAux_fuel_mono_trap (m : WasmSimdModule) (k k' : Nat) (st : ExecStateSimd)
    (revObs : List WasmSimdObsEvent) (kind : TrapKind) (mem : WasmMem)
    (cost : WasmSimdCostVec) (tr : List WasmSimdObsEvent) (hle : k ≤ k')
    (htrap : runSimdObsAux m k st revObs = .trap kind mem cost tr) :
    runSimdObsAux m k' st revObs = .trap kind mem cost tr := by
  induction k generalizing k' st revObs with
  | zero => simp [runSimdObsAux] at htrap
  | succ n ih =>
    cases k' with
    | zero => omega
    | succ n' =>
      unfold runSimdObsAux at htrap ⊢
      cases hstep : stepSimdObs m st with
      | cont st' evs =>
        rw [hstep] at htrap
        exact ih n' st' (evs.reverse ++ revObs) (Nat.le_of_succ_le_succ hle) htrap
      | halt _ _ _ _ => rw [hstep] at htrap; cases htrap
      | trap _ _ _ _ => rw [hstep] at htrap; exact htrap

theorem execSimdModule_fuel_mono (m : WasmSimdModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) {k k' : Nat} (hle : k ≤ k') :
    (∀ vals mem cost,
      execSimdModule m exportName args initMem k = .ok vals mem cost →
      execSimdModule m exportName args initMem k' = .ok vals mem cost) ∧
    (∀ kind mem cost,
      execSimdModule m exportName args initMem k = .trap kind mem cost →
      execSimdModule m exportName args initMem k' = .trap kind mem cost) := by
  constructor
  · intro vals mem cost hok
    unfold execSimdModule execSimdModuleObs at hok ⊢
    cases hfind : findExportedFuncSimd m exportName with
    | none => rw [hfind] at hok; simp [eraseSimdObs] at hok
    | some fidx =>
      rw [hfind] at hok; dsimp only at hok ⊢
      cases hinit : initExecStateSimd m fidx args initMem with
      | none => rw [hinit] at hok; simp [eraseSimdObs] at hok
      | some st0 =>
        rw [hinit] at hok; dsimp only at hok ⊢
        cases hrun : runSimdObs m k st0 with
        | ok vs mm cc tr =>
          rw [hrun] at hok; simp [eraseSimdObs] at hok
          rcases hok with ⟨rfl, rfl, rfl⟩
          have h' := runSimdObsAux_fuel_mono_ok m k k' st0 [] vs mm cc tr hle hrun
          simp [runSimdObs, h', eraseSimdObs]
        | trap _ _ _ _ => rw [hrun] at hok; simp [eraseSimdObs] at hok
        | outOfFuel _ _ _ => rw [hrun] at hok; simp [eraseSimdObs] at hok
  · intro kind mem cost htrap
    unfold execSimdModule execSimdModuleObs at htrap ⊢
    cases hfind : findExportedFuncSimd m exportName with
    | none => rw [hfind] at htrap; exact htrap
    | some fidx =>
      rw [hfind] at htrap; dsimp only at htrap ⊢
      cases hinit : initExecStateSimd m fidx args initMem with
      | none => rw [hinit] at htrap; exact htrap
      | some st0 =>
        rw [hinit] at htrap; dsimp only at htrap ⊢
        cases hrun : runSimdObs m k st0 with
        | ok _ _ _ _ => rw [hrun] at htrap; simp [eraseSimdObs] at htrap
        | trap tk mm cc tr =>
          rw [hrun] at htrap; simp [eraseSimdObs] at htrap
          rcases htrap with ⟨rfl, rfl, rfl⟩
          have h' := runSimdObsAux_fuel_mono_trap m k k' st0 [] tk mm cc tr hle hrun
          simp [runSimdObs, h', eraseSimdObs]
        | outOfFuel _ _ _ => rw [hrun] at htrap; simp [eraseSimdObs] at htrap

/-! ### 7.5 Canonical Binary Encoding Round-Trip (`decodeSimdModule_encodeSimdModule`) -/

mutual
def InstrSimd.Encodable : InstrSimd → Prop
  | .block _ body => InstrsSimdEncodable body
  | .loop _ body => InstrsSimdEncodable body
  | .if_ _ tb none => InstrsSimdEncodable tb
  | .if_ _ tb (some eb) => InstrsSimdEncodable tb ∧ InstrsSimdEncodable eb
  | .br l | .br_if l | .call l | .local_get l | .local_set l | .local_tee l => l < 2 ^ 32
  | .i32_load m | .i64_load m
  | .i32_load8_s m | .i32_load8_u m | .i32_load16_s m | .i32_load16_u m
  | .i64_load8_s m | .i64_load8_u m | .i64_load16_s m | .i64_load16_u m
  | .i64_load32_s m | .i64_load32_u m
  | .i32_store m | .i64_store m
  | .i32_store8 m | .i32_store16 m
  | .i64_store8 m | .i64_store16 m | .i64_store32 m
  | .v128_load m | .v128_store m => m.align < 2 ^ 32 ∧ m.offset < 2 ^ 32
  | .i32x4_extract_lane l => l < 4
  | .i64x2_extract_lane l | .i64x2_replace_lane l => l < 2
  | _ => True

def InstrsSimdEncodable : List InstrSimd → Prop
  | [] => True
  | i :: rest => i.Encodable ∧ InstrsSimdEncodable rest
end

def FuncBodySimd.Encodable (fb : FuncBodySimd) : Prop :=
  fb.locals.length < 2 ^ 32 ∧
  (∀ d ∈ fb.locals, d.count < 2 ^ 32) ∧
  InstrsSimdEncodable fb.body ∧
  (encodeFuncBodySimdPayload fb).length < 2 ^ 32

def WasmSimdModule.Encodable (m : WasmSimdModule) : Prop :=
  m.types.length < 2 ^ 32 ∧
  (∀ ft ∈ m.types, ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32) ∧
  (encodeVec encodeFuncTypeSimd m.types).length < 2 ^ 32 ∧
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
  (encodeVec encodeFuncBodySimd m.codes).length < 2 ^ 32

private theorem encodeV128BytesGo_length (n rem : Nat) :
    (encodeV128BytesGo n rem).length = n := by
  induction n generalizing rem with
  | zero => rfl
  | succ n' ih => simp [encodeV128BytesGo, ih]

private theorem bytesToNatLE_encodeV128BytesGo (n rem : Nat) :
    bytesToNatLE (encodeV128BytesGo n rem) = rem % 256 ^ n := by
  induction n generalizing rem with
  | zero => simp [encodeV128BytesGo, bytesToNatLE, Nat.mod_one]
  | succ n' ih =>
    simp only [encodeV128BytesGo, bytesToNatLE, ih]
    have hlt256 : rem % 256 < 256 := Nat.mod_lt _ (by omega)
    have hbyte : (UInt8.ofNat (rem % 256)).toNat = rem % 256 := by
      simp [Nat.mod_eq_of_lt hlt256]
    rw [hbyte, Nat.pow_succ, Nat.mul_comm (256 ^ n') 256]
    have h1 := Nat.div_add_mod (rem % (256 * 256 ^ n')) 256
    have h2 : (rem % (256 * 256 ^ n')) / 256 = (rem / 256) % 256 ^ n' := by
      rw [Nat.mod_mul_right_div_self]
    have h3 : (rem % (256 * 256 ^ n')) % 256 = rem % 256 := by
      rw [Nat.mod_mul_right_mod]
    rw [h2, h3] at h1
    omega

theorem decodeV128Bytes_encodeV128Bytes (v : BitVec 128) (rest : List UInt8) :
    decodeV128Bytes (encodeV128Bytes v ++ rest) = .ok (v, rest) := by
  unfold decodeV128Bytes encodeV128Bytes
  have hlen : (encodeV128BytesGo 16 v.toNat).length = 16 := encodeV128BytesGo_length 16 v.toNat
  have htake : takeExact 16 (encodeV128BytesGo 16 v.toNat ++ rest) = .ok (encodeV128BytesGo 16 v.toNat, rest) := by
    unfold takeExact
    simp [hlen]
  rw [htake]
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [bytesToNatLE_encodeV128BytesGo]
  have hvlt : v.toNat < 256 ^ 16 := by
    have : v.toNat < 2 ^ 128 := v.isLt
    have hpow : (256 ^ 16 : Nat) = 2 ^ 128 := by decide
    omega
  rw [Nat.mod_eq_of_lt hvlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem decodeValTypeSimd_encodeValTypeSimd (t : ValTypeSimd) (rest : List UInt8) :
    decodeValTypeSimd (encodeValTypeSimd t :: rest) = .ok (t, rest) := by
  cases t <;> rfl

private theorem decodeBlockTypeSimd_encodeBlockTypeSimd (bt : BlockTypeSimd) (rest : List UInt8) :
    decodeBlockTypeSimd (encodeBlockTypeSimd bt :: rest) = .ok (bt, rest) := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

private theorem decodeMemArg_encodeMemArg_simd (m : MemArg) (ha : m.align < 2 ^ 32)
    (ho : m.offset < 2 ^ 32) (rest : List UInt8) :
    decodeMemArg (encodeMemArg m ++ rest) = .ok (m, rest) := by
  unfold decodeMemArg encodeMemArg
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb m.align ha]
  simp only [bind, Except.bind]
  rw [decodeU32Leb_encodeU32Leb m.offset ho]
  rfl

private theorem decodeVecSimdN_encode {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Except DecodeSimdErr (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = .ok (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8),
      (∀ x ∈ xs, P x) →
      decodeVecSimdN dec xs.length (xs.flatMap enc ++ rest) = .ok (xs, rest) := by
  intro xs
  induction xs with
  | nil => intro rest _; rfl
  | cons x xs ih =>
    intro rest hall
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeVecSimdN]
    rw [hitem x (xs.flatMap enc ++ rest) (hall x List.mem_cons_self)]
    simp only [bind, Except.bind]
    rw [ih rest (fun y hy => hall y (List.mem_cons_of_mem x hy))]
    rfl

private theorem decodeVecSimd_encode {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Except DecodeSimdErr (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = .ok (x, rest))
    (xs : List α) (rest : List UInt8) (hlen : xs.length < 2 ^ 32) (hall : ∀ x ∈ xs, P x) :
    decodeVecSimd dec (encodeVec enc xs ++ rest) = .ok (xs, rest) := by
  unfold decodeVecSimd encodeVec
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb xs.length hlen]
  simp only [Except.mapError, bind, Except.bind]
  exact decodeVecSimdN_encode enc dec P hitem xs rest hall

private theorem decodeVec_base_encode {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Except DecodeErr (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = .ok (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8),
      xs.length < 2 ^ 32 →
      (∀ x ∈ xs, P x) →
      decodeVec dec (encodeVec enc xs ++ rest) = .ok (xs, rest) := by
  intro xs rest hlen hall
  unfold decodeVec encodeVec
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb xs.length hlen]
  simp only [bind, Except.bind]
  have hN : ∀ (ys : List α) (r : List UInt8), (∀ y ∈ ys, P y) →
      decodeVecN dec ys.length (ys.flatMap enc ++ r) = .ok (ys, r) := by
    intro ys
    induction ys with
    | nil => intro r _; rfl
    | cons y ys ih =>
      intro r hy
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeVecN]
      rw [hitem y _ (hy y List.mem_cons_self)]
      simp only [bind, Except.bind]
      rw [ih r (fun z hz => hy z (List.mem_cons_of_mem y hz))]
      rfl
  exact hN xs rest hall

private theorem encodeInstrSimd_len_pos : ∀ i : InstrSimd, 1 ≤ (encodeInstrSimd i).length := by
  intro i
  cases i with
  | if_ _ _ e => cases e <;> simp [encodeInstrSimd]
  | _ => simp [encodeInstrSimd]

private theorem decodeInstrsSimd_block (fuel' : Nat) (allowElse : Bool) (rest : List UInt8) :
    decodeInstrsSimd (fuel' + 1) allowElse (0x02 :: rest) =
      (do let (bt, r1) ← decodeBlockTypeSimd rest
          let (body, _, r2) ← decodeInstrsSimd fuel' false r1
          let (more, endedElse, r3) ← decodeInstrsSimd fuel' allowElse r2
          return (.block bt body :: more, endedElse, r3)) := rfl

private theorem decodeInstrsSimd_loop (fuel' : Nat) (allowElse : Bool) (rest : List UInt8) :
    decodeInstrsSimd (fuel' + 1) allowElse (0x03 :: rest) =
      (do let (bt, r1) ← decodeBlockTypeSimd rest
          let (body, _, r2) ← decodeInstrsSimd fuel' false r1
          let (more, endedElse, r3) ← decodeInstrsSimd fuel' allowElse r2
          return (.loop bt body :: more, endedElse, r3)) := rfl

private theorem decodeInstrsSimd_if (fuel' : Nat) (allowElse : Bool) (rest : List UInt8) :
    decodeInstrsSimd (fuel' + 1) allowElse (0x04 :: rest) =
      (do let (bt, r1) ← decodeBlockTypeSimd rest
          let (thenBody, hasElse, r2) ← decodeInstrsSimd fuel' true r1
          let (elseOpt, r3) : Option (List InstrSimd) × List UInt8 ←
            if hasElse then do
              let (eb, _, rElse) ← decodeInstrsSimd fuel' false r2
              pure (some eb, rElse)
            else
              pure (none, r2)
          let (more, endedElse, r4) ← decodeInstrsSimd fuel' allowElse r3
          return (.if_ bt thenBody elseOpt :: more, endedElse, r4)) := rfl

private theorem decodeInstrsSimd_simple (fuel' : Nat) (allowElse : Bool) (op : UInt8)
    (rest : List UInt8)
    (h1 : op ≠ 0x0B) (h2 : op ≠ 0x05) (h3 : op ≠ 0x02) (h4 : op ≠ 0x03) (h5 : op ≠ 0x04) :
    decodeInstrsSimd (fuel' + 1) allowElse (op :: rest) =
      (do let (ins, r1) ← decodeSimpleInstrSimd op rest
          let (more, endedElse, r2) ← decodeInstrsSimd fuel' allowElse r1
          return (ins :: more, endedElse, r2)) := by
  conv => lhs; unfold decodeInstrsSimd
  split <;> simp_all

private theorem decodeInstrsSimd_simple_ok (fuel' : Nat) (allowElse : Bool) (op : UInt8)
    (ins : InstrSimd) (bytes r1 : List UInt8)
    (h1 : op ≠ 0x0B) (h2 : op ≠ 0x05) (h3 : op ≠ 0x02) (h4 : op ≠ 0x03) (h5 : op ≠ 0x04)
    (hs : decodeSimpleInstrSimd op bytes = .ok (ins, r1)) :
    decodeInstrsSimd (fuel' + 1) allowElse (op :: bytes) =
      (do let (more, endedElse, r2) ← decodeInstrsSimd fuel' allowElse r1
          return (ins :: more, endedElse, r2)) := by
  rw [decodeInstrsSimd_simple fuel' allowElse op bytes h1 h2 h3 h4 h5, hs]
  rfl

private theorem decodeLaneByte_ofNat (maxLanes l : Nat) (hl : l < maxLanes) (h256 : maxLanes ≤ 256)
    (rest : List UInt8) :
    decodeLaneByte maxLanes (UInt8.ofNat l :: rest) = .ok (l, rest) := by
  unfold decodeLaneByte
  have hbyte : (UInt8.ofNat l).toNat = l := by simp [Nat.mod_eq_of_lt (by omega : l < 256)]
  simp [hbyte, hl]

private theorem decodeInstrsSimd_encodeInstrsSimd_gen :
    ∀ (n : Nat) (xs : List InstrSimd) (fuel : Nat) (allowElse : Bool) (term : UInt8) (rest : List UInt8),
      (encodeInstrsSimd xs).length = n →
      InstrsSimdEncodable xs →
      (term = 0x0B ∨ (allowElse = true ∧ term = 0x05)) →
      (encodeInstrsSimd xs).length + 1 ≤ fuel →
      decodeInstrsSimd fuel allowElse (encodeInstrsSimd xs ++ term :: rest) =
        .ok (xs, term == 0x05, rest) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih xs fuel allowElse term rest hlen henc hterm hfuel
  cases xs with
  | nil =>
    cases fuel with
    | zero => simp [encodeInstrsSimd] at hfuel
    | succ fuel' =>
      simp only [encodeInstrsSimd, List.nil_append]
      rcases hterm with rfl | ⟨ha, rfl⟩
      · simp [decodeInstrsSimd]
      · simp [decodeInstrsSimd, ha]
  | cons i more =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeInstrsSimd, List.append_assoc] at hlen hfuel ⊢
      rcases henc with ⟨hi_enc, hmore_enc⟩
      have hlen_i : 1 ≤ (encodeInstrSimd i).length := encodeInstrSimd_len_pos i
      have hmore_lt : (encodeInstrsSimd more).length < n := by
        simp only [List.length_append] at hlen; omega
      have hmore_fuel : (encodeInstrsSimd more).length + 1 ≤ fuel' := by
        simp only [List.length_append] at hfuel; omega
      have hih_more := ih (encodeInstrsSimd more).length hmore_lt more fuel' allowElse term rest
        rfl hmore_enc hterm hmore_fuel
      cases i with
      | block bt body =>
        simp only [encodeInstrSimd, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
        have hbody_lt : (encodeInstrsSimd body).length < n := by
          simp only [List.length_cons, List.length_append] at hlen; omega
        have hbody_fuel : (encodeInstrsSimd body).length + 1 ≤ fuel' := by
          simp only [List.length_cons, List.length_append] at hfuel; omega
        rw [decodeInstrsSimd_block, decodeBlockTypeSimd_encodeBlockTypeSimd bt]
        simp only [bind, Except.bind]
        rw [ih (encodeInstrsSimd body).length hbody_lt body fuel' false 0x0B
              (encodeInstrsSimd more ++ term :: rest) rfl hi_enc (Or.inl rfl) hbody_fuel]
        dsimp only [bind, Except.bind]
        rw [hih_more]; rfl
      | loop bt body =>
        simp only [encodeInstrSimd, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
        have hbody_lt : (encodeInstrsSimd body).length < n := by
          simp only [List.length_cons, List.length_append] at hlen; omega
        have hbody_fuel : (encodeInstrsSimd body).length + 1 ≤ fuel' := by
          simp only [List.length_cons, List.length_append] at hfuel; omega
        rw [decodeInstrsSimd_loop, decodeBlockTypeSimd_encodeBlockTypeSimd bt]
        simp only [bind, Except.bind]
        rw [ih (encodeInstrsSimd body).length hbody_lt body fuel' false 0x0B
              (encodeInstrsSimd more ++ term :: rest) rfl hi_enc (Or.inl rfl) hbody_fuel]
        dsimp only [bind, Except.bind]
        rw [hih_more]; rfl
      | if_ bt tb elseOpt =>
        cases elseOpt with
        | none =>
          simp only [encodeInstrSimd, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
          have htb_lt : (encodeInstrsSimd tb).length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have htb_fuel : (encodeInstrsSimd tb).length + 1 ≤ fuel' := by
            simp only [List.length_cons, List.length_append] at hfuel; omega
          rw [decodeInstrsSimd_if, decodeBlockTypeSimd_encodeBlockTypeSimd bt]
          simp only [bind, Except.bind]
          rw [ih (encodeInstrsSimd tb).length htb_lt tb fuel' true 0x0B
                (encodeInstrsSimd more ++ term :: rest) rfl hi_enc (Or.inl rfl) htb_fuel]
          dsimp only [bind, Except.bind]
          have hne : ((0x0B : UInt8) == 0x05) = false := rfl
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hih_more]
        | some eb =>
          rcases hi_enc with ⟨htb_enc, heb_enc⟩
          simp only [encodeInstrSimd, List.cons_append, List.append_assoc, List.nil_append] at hlen hfuel ⊢
          have htb_lt : (encodeInstrsSimd tb).length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have htb_fuel : (encodeInstrsSimd tb).length + 1 ≤ fuel' := by
            simp only [List.length_cons, List.length_append] at hfuel; omega
          have heb_lt : (encodeInstrsSimd eb).length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          have heb_fuel : (encodeInstrsSimd eb).length + 1 ≤ fuel' := by
            simp only [List.length_cons, List.length_append] at hfuel; omega
          rw [decodeInstrsSimd_if, decodeBlockTypeSimd_encodeBlockTypeSimd bt]
          simp only [bind, Except.bind]
          rw [ih (encodeInstrsSimd tb).length htb_lt tb fuel' true 0x05
                (encodeInstrsSimd eb ++ 0x0B :: (encodeInstrsSimd more ++ term :: rest))
                rfl htb_enc (Or.inr ⟨rfl, rfl⟩) htb_fuel]
          dsimp only [bind, Except.bind]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih (encodeInstrsSimd eb).length heb_lt eb fuel' false 0x0B
                (encodeInstrsSimd more ++ term :: rest) rfl heb_enc (Or.inl rfl) heb_fuel]
          dsimp only [bind, Except.bind]
          simp only [pure, Except.pure, hih_more]
      | br l | br_if l | call l | local_get l | local_set l | local_tee l =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimpleInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb l hi_enc]; rfl), hih_more]
        rfl
      | i32_load m | i64_load m
      | i32_load8_s m | i32_load8_u m | i32_load16_s m | i32_load16_u m
      | i64_load8_s m | i64_load8_u m | i64_load16_s m | i64_load16_u m
      | i64_load32_s m | i64_load32_u m
      | i32_store m | i64_store m
      | i32_store8 m | i32_store16 m
      | i64_store8 m | i64_store16 m | i64_store32 m =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimpleInstr; dsimp only
                  rw [decodeMemArg_encodeMemArg_simd m hi_enc.1 hi_enc.2]; rfl), hih_more]
        rfl
      | i32_const v =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimpleInstr; dsimp only
                  rw [decodeI32Leb_encodeI32Leb v]; rfl), hih_more]
        rfl
      | i64_const v =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimpleInstr; dsimp only
                  rw [decodeI64Leb_encodeI64Leb v]; rfl), hih_more]
        rfl
      | v128_load m =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb 0 (by omega)]
                  simp only [Except.mapError, bind, Except.bind]
                  rw [decodeMemArg_encodeMemArg_simd m hi_enc.1 hi_enc.2]; rfl), hih_more]
        rfl
      | v128_store m =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb 11 (by omega)]
                  simp only [Except.mapError, bind, Except.bind]
                  rw [decodeMemArg_encodeMemArg_simd m hi_enc.1 hi_enc.2]; rfl), hih_more]
        rfl
      | v128_const v =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb 12 (by omega)]
                  simp only [Except.mapError, bind, Except.bind]
                  rw [decodeV128Bytes_encodeV128Bytes v]; rfl), hih_more]
        rfl
      | i32x4_extract_lane l =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb 27 (by omega)]
                  simp only [Except.mapError, bind, Except.bind]
                  rw [decodeLaneByte_ofNat 4 l hi_enc (by omega)]; rfl), hih_more]
        rfl
      | i64x2_extract_lane l =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb 29 (by omega)]
                  simp only [Except.mapError, bind, Except.bind]
                  rw [decodeLaneByte_ofNat 2 l hi_enc (by omega)]; rfl), hih_more]
        rfl
      | i64x2_replace_lane l =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb 30 (by omega)]
                  simp only [Except.mapError, bind, Except.bind]
                  rw [decodeLaneByte_ofNat 2 l hi_enc (by omega)]; rfl), hih_more]
        rfl
      | i64x2_splat | i32x4_eq | v128_not | v128_and | v128_andnot | v128_or | v128_xor
      | i64x2_shl | i64x2_shr_u | i64x2_add | i64x2_sub | i64x2_mul =>
        simp only [encodeInstrSimd, List.cons_append, List.nil_append]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold decodeSimpleInstrSimd decodeSimdInstr; dsimp only
                  rw [decodeU32Leb_encodeU32Leb _ (by omega)]; rfl), hih_more]
        rfl
      | memory_size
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
        simp only [encodeInstrSimd, List.cons_append, List.nil_append]
        rw [decodeInstrsSimd_simple_ok _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl, hih_more]
        rfl

private theorem decodeFuncBodySimd_encodeFuncBodySimd (fb : FuncBodySimd) (h : fb.Encodable)
    (rest : List UInt8) :
    decodeFuncBodySimd (encodeFuncBodySimd fb ++ rest) = .ok (fb, rest) := by
  rcases h with ⟨hlocLen, hlocCnt, hbodyEnc, hpayLen⟩
  unfold decodeFuncBodySimd encodeFuncBodySimd
  rw [List.append_assoc, decodeU32Leb_encodeU32Leb _ hpayLen]
  simp only [Except.mapError, bind, Except.bind]
  have htake : takeExact (encodeFuncBodySimdPayload fb).length (encodeFuncBodySimdPayload fb ++ rest) =
      .ok (encodeFuncBodySimdPayload fb, rest) := by simp [takeExact]
  rw [htake]
  dsimp only
  unfold encodeFuncBodySimdPayload
  rw [List.append_assoc]
  have hdecLoc : decodeVecSimd decodeLocalDeclSimd
      (encodeVec encodeLocalDeclSimd fb.locals ++ (encodeInstrsSimd fb.body ++ [0x0B])) =
      .ok (fb.locals, encodeInstrsSimd fb.body ++ [0x0B]) := by
    apply decodeVecSimd_encode encodeLocalDeclSimd decodeLocalDeclSimd (fun d => d.count < 2 ^ 32)
    · intro d r hc
      unfold decodeLocalDeclSimd encodeLocalDeclSimd
      rw [List.append_assoc, decodeU32Leb_encodeU32Leb d.count hc]
      simp only [Except.mapError, bind, Except.bind, List.cons_append, List.nil_append]
      rw [decodeValTypeSimd_encodeValTypeSimd]; rfl
    · exact hlocLen
    · exact hlocCnt
  rw [hdecLoc]
  dsimp only
  have hlen : (encodeInstrsSimd fb.body).length + 1 ≤ (encodeInstrsSimd fb.body ++ [0x0B]).length := by simp
  have hdi := decodeInstrsSimd_encodeInstrsSimd_gen (encodeInstrsSimd fb.body).length fb.body
    (encodeInstrsSimd fb.body ++ [0x0B]).length false 0x0B [] rfl hbodyEnc (Or.inl rfl) hlen
  rw [hdi]
  rfl

private theorem decodeFuncTypeSimd_encodeFuncTypeSimd (ft : FuncTypeSimd)
    (hp : ft.params.length < 2 ^ 32) (hr : ft.results.length < 2 ^ 32) (rest : List UInt8) :
    decodeFuncTypeSimd (encodeFuncTypeSimd ft ++ rest) = .ok (ft, rest) := by
  unfold decodeFuncTypeSimd encodeFuncTypeSimd
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have h1 : decodeVecSimd decodeValTypeSimd
      (encodeVec (fun t => [encodeValTypeSimd t]) ft.params ++
        (encodeVec (fun t => [encodeValTypeSimd t]) ft.results ++ rest)) =
      .ok (ft.params, encodeVec (fun t => [encodeValTypeSimd t]) ft.results ++ rest) := by
    apply decodeVecSimd_encode _ decodeValTypeSimd (fun _ => True)
    · intro t r _; exact decodeValTypeSimd_encodeValTypeSimd t r
    · exact hp
    · intro _ _; trivial
  rw [h1]; simp only [bind, Except.bind]
  have h2 : decodeVecSimd decodeValTypeSimd
      (encodeVec (fun t => [encodeValTypeSimd t]) ft.results ++ rest) =
      .ok (ft.results, rest) := by
    apply decodeVecSimd_encode _ decodeValTypeSimd (fun _ => True)
    · intro t r _; exact decodeValTypeSimd_encodeValTypeSimd t r
    · exact hr
    · intro _ _; trivial
  rw [h2]; rfl

private theorem decodeMemLimits_encodeMemLimits_simd (lim : MemLimits)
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

private theorem decodeExport_encodeExport_simd (e : Export)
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
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      unfold decodeName
      rw [decodeU32Leb_encodeU32Leb _ hlistLen]
      simp only [bind, Except.bind]
      have htake : takeExact name.toUTF8.toList.length
          (name.toUTF8.toList ++ (0x00 : UInt8) :: (encodeU32Leb idx ++ rest)) =
          .ok (name.toUTF8.toList, (0x00 : UInt8) :: (encodeU32Leb idx ++ rest)) := by simp [takeExact]
      rw [htake]
      simp only [hutf8, pure, Except.pure]
      rw [decodeU32Leb_encodeU32Leb idx hidx]
    | mem idx =>
      simp only [ExportDesc.index] at hidx
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      unfold decodeName
      rw [decodeU32Leb_encodeU32Leb _ hlistLen]
      simp only [bind, Except.bind]
      have htake : takeExact name.toUTF8.toList.length
          (name.toUTF8.toList ++ (0x02 : UInt8) :: (encodeU32Leb idx ++ rest)) =
          .ok (name.toUTF8.toList, (0x02 : UInt8) :: (encodeU32Leb idx ++ rest)) := by simp [takeExact]
      rw [htake]
      simp only [hutf8, pure, Except.pure]
      rw [decodeU32Leb_encodeU32Leb idx hidx]

/-- Canonical binary module round-trip theorem for `wasm_simd128`. -/
theorem decodeSimdModule_encodeSimdModule (m : WasmSimdModule) (h : m.Encodable) :
    decodeSimdModule (encodeSimdModule m) = .ok m := by
  rcases h with ⟨htLen, htAll, htSecLen, hfLen, hfAll, hfSecLen, hmem,
                 heLen, heAll, heSecLen, hcLen, hcAll, hcSecLen⟩
  unfold decodeSimdModule encodeSimdModule
  have hprefix : WASM_MAGIC ++ WASM_VERSION ++ encodeTypeSecSimd m ++ encodeFuncSecSimd m ++
      encodeMemSecSimd m ++ encodeExportSecSimd m ++ encodeCodeSecSimd m =
      0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (encodeTypeSecSimd m ++ (encodeFuncSecSimd m ++ (encodeMemSecSimd m ++
        (encodeExportSecSimd m ++ encodeCodeSecSimd m)))) := by
    simp [WASM_MAGIC, WASM_VERSION, List.append_assoc]
  rw [hprefix]
  have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (encodeTypeSecSimd m ++ (encodeFuncSecSimd m ++ (encodeMemSecSimd m ++
        (encodeExportSecSimd m ++ encodeCodeSecSimd m))))).length < 8) := by simp
  simp only [hlen8, ↓reduceIte]
  change decodeSectionsSimd 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
    (encodeTypeSecSimd m ++ (encodeFuncSecSimd m ++ (encodeMemSecSimd m ++
      (encodeExportSecSimd m ++ encodeCodeSecSimd m)))) = .ok m
  have stepCode : ∀ (fuel prev : Nat) (acc : WasmSimdModule),
      1 ≤ fuel → prev < 10 →
      acc = { m with codes := [] } →
      decodeSectionsSimd fuel prev acc (encodeCodeSecSimd m) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hcodes : m.codes with
    | nil =>
      have hcs : encodeCodeSecSimd m = [] := by simp [encodeCodeSecSimd, hcodes]
      rw [hcs, decodeSectionsSimd, hacc]
      cases m; simp_all
    | cons c cs =>
      have hcs : encodeCodeSecSimd m = encodeSection 10 (encodeVec encodeFuncBodySimd m.codes) := by
        simp [encodeCodeSecSimd, hcodes]
      rw [hcs]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold decodeSectionsSimd
        have hnotle : ¬ ((10 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hcSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htake : takeExact (encodeVec encodeFuncBodySimd m.codes).length
            (encodeVec encodeFuncBodySimd m.codes) = .ok (encodeVec encodeFuncBodySimd m.codes, []) := by
          simp [takeExact]
        rw [htake]
        dsimp only
        have hdec : decodeVecSimd decodeFuncBodySimd (encodeVec encodeFuncBodySimd m.codes) = .ok (m.codes, []) := by
          have := decodeVecSimd_encode encodeFuncBodySimd decodeFuncBodySimd FuncBodySimd.Encodable
            (fun fb r hfb => decodeFuncBodySimd_encodeFuncBodySimd fb hfb r) m.codes [] hcLen hcAll
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeSectionsSimd]
        rw [hacc]; cases m; rfl
  have stepExport : ∀ (fuel prev : Nat) (acc : WasmSimdModule),
      2 ≤ fuel → prev < 7 →
      acc = { m with exports := [], codes := [] } →
      decodeSectionsSimd fuel prev acc (encodeExportSecSimd m ++ encodeCodeSecSimd m) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hexp : m.exports with
    | nil =>
      have hes : encodeExportSecSimd m = [] := by simp [encodeExportSecSimd, hexp]
      rw [hes, List.nil_append]
      apply stepCode fuel prev acc (by omega) (by omega)
      rw [hacc]; cases m; simp_all
    | cons e es =>
      have hes : encodeExportSecSimd m = encodeSection 7 (encodeVec encodeExport m.exports) := by
        simp [encodeExportSecSimd, hexp]
      rw [hes]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSectionsSimd
        have hnotle : ¬ ((7 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ heSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htake : takeExact (encodeVec encodeExport m.exports).length
            (encodeVec encodeExport m.exports ++ encodeCodeSecSimd m) =
            .ok (encodeVec encodeExport m.exports, encodeCodeSecSimd m) := by simp [takeExact]
        rw [htake]
        dsimp only
        have hdec : decodeVec decodeExport (encodeVec encodeExport m.exports) = .ok (m.exports, []) := by
          have := decodeVec_base_encode encodeExport decodeExport
            (fun ex => ex.name.toUTF8.toList.length < 2 ^ 32 ∧ ex.desc.index < 2 ^ 32 ∧
                       String.fromUTF8? (ByteArray.mk ex.name.toUTF8.toList.toArray) = some ex.name)
            (fun ex r hex => decodeExport_encodeExport_simd ex hex.1 hex.2.1 hex.2.2 r) m.exports [] heLen heAll
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepCode fuel' 7 { acc with exports := m.exports } (by omega) (by omega)
        rw [hacc]
  have stepMem : ∀ (fuel prev : Nat) (acc : WasmSimdModule),
      3 ≤ fuel → prev < 5 →
      acc = { m with memory := none, exports := [], codes := [] } →
      decodeSectionsSimd fuel prev acc
        (encodeMemSecSimd m ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m)) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hmemCase : m.memory with
    | none =>
      have hms : encodeMemSecSimd m = [] := by simp [encodeMemSecSimd, hmemCase]
      rw [hms, List.nil_append]
      apply stepExport fuel prev acc (by omega) (by omega)
      rw [hacc]; cases m; simp_all
    | some lim =>
      have hms : encodeMemSecSimd m = encodeSection 5 (encodeVec encodeMemLimits [lim]) := by
        simp [encodeMemSecSimd, hmemCase]
      rw [hms]
      rcases hmem lim hmemCase with ⟨hmin, hmax, hmSecLen⟩
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSectionsSimd
        have hnotle : ¬ ((5 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hmSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htake : takeExact (encodeVec encodeMemLimits [lim]).length
            (encodeVec encodeMemLimits [lim] ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m)) =
            .ok (encodeVec encodeMemLimits [lim], encodeExportSecSimd m ++ encodeCodeSecSimd m) := by
          simp [takeExact]
        rw [htake]
        dsimp only
        have hdec : decodeVec decodeMemLimits (encodeVec encodeMemLimits [lim]) = .ok ([lim], []) := by
          have := decodeVec_base_encode encodeMemLimits decodeMemLimits
            (fun l => l.minPages < 2 ^ 32 ∧ l.maxPages < 2 ^ 32)
            (fun l r hl => decodeMemLimits_encodeMemLimits_simd l hl.1 hl.2 r)
            [lim] [] (by simp) (by intro l hl; simp at hl; subst hl; exact ⟨hmin, hmax⟩)
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepExport fuel' 5 { acc with memory := some lim } (by omega) (by omega)
        rw [hacc]; cases m; simp_all
  have stepFunc : ∀ (fuel prev : Nat) (acc : WasmSimdModule),
      4 ≤ fuel → prev < 3 →
      acc = { m with funcs := [], memory := none, exports := [], codes := [] } →
      decodeSectionsSimd fuel prev acc
        (encodeFuncSecSimd m ++ (encodeMemSecSimd m ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m))) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hfs : m.funcs with
    | nil =>
      have hfs0 : encodeFuncSecSimd m = [] := by simp [encodeFuncSecSimd, hfs]
      rw [hfs0, List.nil_append]
      apply stepMem fuel prev acc (by omega) (by omega)
      rw [hacc]; cases m; simp_all
    | cons f fs =>
      have hfs0 : encodeFuncSecSimd m = encodeSection 3 (encodeVec encodeU32Leb m.funcs) := by
        simp [encodeFuncSecSimd, hfs]
      rw [hfs0]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSectionsSimd
        have hnotle : ¬ ((3 : UInt8).toNat ≤ prev) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hfSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htake : takeExact (encodeVec encodeU32Leb m.funcs).length
            (encodeVec encodeU32Leb m.funcs ++ (encodeMemSecSimd m ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m))) =
            .ok (encodeVec encodeU32Leb m.funcs, encodeMemSecSimd m ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m)) := by
          simp [takeExact]
        rw [htake]
        dsimp only
        have hdec : decodeVec decodeU32Leb (encodeVec encodeU32Leb m.funcs) = .ok (m.funcs, []) := by
          have := decodeVec_base_encode encodeU32Leb decodeU32Leb (fun x => x < 2 ^ 32)
            (fun x r hx => decodeU32Leb_encodeU32Leb x hx r) m.funcs [] hfLen hfAll
          simpa using this
        rw [hdec]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepMem fuel' 3 { acc with funcs := m.funcs } (by omega) (by omega)
        rw [hacc]
  cases hts : m.types with
  | nil =>
    have hts0 : encodeTypeSecSimd m = [] := by simp [encodeTypeSecSimd, hts]
    rw [hts0, List.nil_append]
    apply stepFunc 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
      (by omega) (by omega)
    cases m; simp_all
  | cons t ts =>
    have hts0 : encodeTypeSecSimd m = encodeSection 1 (encodeVec encodeFuncTypeSimd m.types) := by
      simp [encodeTypeSecSimd, hts]
    rw [hts0]
    unfold encodeSection
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    conv => lhs; unfold decodeSectionsSimd
    have hnotle : ¬ ((1 : UInt8).toNat ≤ 0) := by decide
    simp only [hnotle, ↓reduceIte]
    rw [decodeU32Leb_encodeU32Leb _ htSecLen]
    simp only [Except.mapError, bind, Except.bind]
    have htake : takeExact (encodeVec encodeFuncTypeSimd m.types).length
        (encodeVec encodeFuncTypeSimd m.types ++ (encodeFuncSecSimd m ++ (encodeMemSecSimd m ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m)))) =
        .ok (encodeVec encodeFuncTypeSimd m.types, encodeFuncSecSimd m ++ (encodeMemSecSimd m ++ (encodeExportSecSimd m ++ encodeCodeSecSimd m))) := by
      simp [takeExact]
    rw [htake]
    dsimp only
    have hdec : decodeVecSimd decodeFuncTypeSimd (encodeVec encodeFuncTypeSimd m.types) = .ok (m.types, []) := by
      have := decodeVecSimd_encode encodeFuncTypeSimd decodeFuncTypeSimd
        (fun ft => ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32)
        (fun ft r hft => decodeFuncTypeSimd_encodeFuncTypeSimd ft hft.1 hft.2 r) m.types [] htLen htAll
      simpa using this
    rw [hdec]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply stepFunc 5 1 { types := m.types, funcs := [], memory := none, exports := [], codes := [] }
      (by omega) (by omega)
    cases m; rfl

/-! ### 7.6 Strict Negative Rejection Theorems -/

/-- Out-of-range lane index (`lane >= 4`) on `i32x4.extract_lane` (`0xFD 0x1B`) is strictly rejected. -/
theorem decodeSimd_rejects_bad_lane_i32x4 (lane : UInt8) (rest : List UInt8) (h : lane.toNat ≥ 4) :
    decodeSimpleInstrSimd 0xFD (0x1B :: lane :: rest) = .error (.invalidLaneIndex lane.toNat 4) := by
  unfold decodeSimpleInstrSimd decodeSimdInstr
  have hsub : decodeU32Leb (0x1B :: lane :: rest) = .ok (27, lane :: rest) :=
    decodeU32Leb_encodeU32Leb 27 (by omega) (lane :: rest)
  rw [hsub]
  simp only [Except.mapError, bind, Except.bind]
  unfold decodeLaneByte
  have hnot : ¬ (lane.toNat < 4) := by omega
  simp [hnot]

/-- Out-of-range lane index (`lane >= 2`) on `i64x2.extract_lane` (`0xFD 0x1D`) and
    `i64x2.replace_lane` (`0xFD 0x1E`) is strictly rejected. -/
theorem decodeSimd_rejects_bad_lane_i64x2 (lane : UInt8) (rest : List UInt8) (h : lane.toNat ≥ 2) :
    decodeSimpleInstrSimd 0xFD (0x1D :: lane :: rest) = .error (.invalidLaneIndex lane.toNat 2) ∧
    decodeSimpleInstrSimd 0xFD (0x1E :: lane :: rest) = .error (.invalidLaneIndex lane.toNat 2) := by
  have hnot : ¬ (lane.toNat < 2) := by omega
  constructor
  · unfold decodeSimpleInstrSimd decodeSimdInstr
    have hsub : decodeU32Leb (0x1D :: lane :: rest) = .ok (29, lane :: rest) :=
      decodeU32Leb_encodeU32Leb 29 (by omega) (lane :: rest)
    rw [hsub]
    simp only [Except.mapError, bind, Except.bind]
    unfold decodeLaneByte
    simp [hnot]
  · unfold decodeSimpleInstrSimd decodeSimdInstr
    have hsub : decodeU32Leb (0x1E :: lane :: rest) = .ok (30, lane :: rest) :=
      decodeU32Leb_encodeU32Leb 30 (by omega) (lane :: rest)
    rw [hsub]
    simp only [Except.mapError, bind, Except.bind]
    unfold decodeLaneByte
    simp [hnot]

/-- Every relaxed SIMD sub-opcode (`subOp >= 0x100`) is strictly rejected. -/
theorem decodeSimd_rejects_relaxed_simd (subOp : Nat) (rest : List UInt8)
    (hge : 256 ≤ subOp) (hlt : subOp < 2 ^ 32) :
    decodeSimpleInstrSimd 0xFD (encodeU32Leb subOp ++ rest) = .error (.relaxedSimdForbidden subOp) := by
  unfold decodeSimpleInstrSimd decodeSimdInstr
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [decodeU32Leb_encodeU32Leb subOp hlt]
  simp only [Except.mapError, bind, Except.bind, ge_iff_le, hge, ↓reduceIte]

/-- Floating-point SIMD sub-opcodes (`f32x4.*`, `f64x2.*`) are strictly rejected. -/
theorem decodeSimd_rejects_float_simd (rest : List UInt8) :
    decodeSimpleInstrSimd 0xFD (encodeU32Leb 0xE4 ++ rest) = .error (.floatSimdForbidden 0xE4) ∧
    decodeSimpleInstrSimd 0xFD (encodeU32Leb 0xF0 ++ rest) = .error (.floatSimdForbidden 0xF0) ∧
    decodeSimpleInstrSimd 0xFD (encodeU32Leb 0x13 ++ rest) = .error (.floatSimdForbidden 0x13) ∧
    decodeSimpleInstrSimd 0xFD (encodeU32Leb 0x14 ++ rest) = .error (.floatSimdForbidden 0x14) ∧
    (∀ subOp, subOp < 256 → isFloatSimdSubOp subOp = true →
      decodeSimpleInstrSimd 0xFD (encodeU32Leb subOp ++ rest) = .error (.floatSimdForbidden subOp)) := by
  have hgen : ∀ subOp, subOp < 256 → isFloatSimdSubOp subOp = true →
      decodeSimpleInstrSimd 0xFD (encodeU32Leb subOp ++ rest) = .error (.floatSimdForbidden subOp) := by
    intro subOp hlt hfl
    unfold decodeSimpleInstrSimd decodeSimdInstr
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [decodeU32Leb_encodeU32Leb subOp (by omega)]
    simp only [Except.mapError, bind, Except.bind]
    have hnot : ¬ (subOp ≥ 256) := by omega
    simp only [hnot, ↓reduceIte]
    -- Show subOp cannot be any of the 18 accepted integer SIMD sub-opcodes
    have hne : subOp ≠ 0 ∧ subOp ≠ 11 ∧ subOp ≠ 12 ∧ subOp ≠ 18 ∧ subOp ≠ 27 ∧ subOp ≠ 29 ∧
               subOp ≠ 30 ∧ subOp ≠ 55 ∧ subOp ≠ 77 ∧ subOp ≠ 78 ∧ subOp ≠ 79 ∧ subOp ≠ 80 ∧
               subOp ≠ 81 ∧ subOp ≠ 203 ∧ subOp ≠ 205 ∧ subOp ≠ 206 ∧ subOp ≠ 209 ∧ subOp ≠ 213 := by
      unfold isFloatSimdSubOp at hfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; subst h; simp at hfl)
    split <;> simp_all
  refine ⟨hgen 0xE4 (by omega) rfl, hgen 0xF0 (by omega) rfl,
          hgen 0x13 (by omega) rfl, hgen 0x14 (by omega) rfl, hgen⟩

/-- Any exported function whose signature contains `v128` (param or result) is strictly rejected. -/
theorem validateSimd_rejects_v128_export (m : WasmSimdModule) (e : Export) (idx : Nat)
    (fty : FuncTypeSimd)
    (hdesc : e.desc = .func idx)
    (hlt : idx < m.funcs.length)
    (hfty : funcTypeOfSimd? m idx = some fty)
    (hv128 : fty.isHostAbiScalar = false) :
    validateExportSimd m e = .error (.exportUsesV128 e.name) := by
  unfold validateExportSimd
  rw [hdesc]
  simp [hlt, hfty, hv128]

/-- Bad alignment (`align > 4`, i.e., `2^align > 16`) on `v128.load` / `v128.store` is rejected. -/
theorem validateSimd_rejects_bad_align_v128 (m : WasmSimdModule) (ma : MemArg)
    (hmem : m.memory.isSome = true) (halign : ma.align > 4) :
    checkMemOpSimd m ma V128_NAT_ALIGN = .error (.badAlignment ma.align 4) := by
  unfold checkMemOpSimd V128_NAT_ALIGN
  simp [hmem, halign]

/-- Forbidden non-SIMD features (shared memory, atomics, `memory.grow`, imports, start, tables,
    scalar floats) remain strictly rejected in `wasm_simd128`. -/
theorem decodeSimd_rejects_forbidden_features (rest : List UInt8) :
    decodeSimdModule (WASM_MAGIC ++ WASM_VERSION ++ (0x02 :: rest)) = .error (.base .forbiddenImportSection) ∧
    decodeSimdModule (WASM_MAGIC ++ WASM_VERSION ++ (0x04 :: rest)) = .error (.base .forbiddenTableSection) ∧
    decodeSimdModule (WASM_MAGIC ++ WASM_VERSION ++ (0x08 :: rest)) = .error (.base .forbiddenStartSection) ∧
    decodeSimpleInstrSimd 0xFE rest = .error (.base .atomicsForbidden) ∧
    decodeSimpleInstrSimd 0x40 rest = .error (.base .memoryGrowForbidden) ∧
    decodeSimpleInstrSimd 0x43 rest = .error (.base (.floatForbidden 0x43)) ∧
    decodeValTypeSimd (0x7D :: rest) = .error (.base (.floatForbidden 0x7D)) ∧
    decodeValTypeSimd (0x7C :: rest) = .error (.base (.floatForbidden 0x7C)) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  all_goals (unfold decodeSimdModule WASM_MAGIC WASM_VERSION; simp [decodeSectionsSimd])

/-! ### 7.7 Conservative Extension Theorem (`conservative_scalar_embed`) -/

private theorem ValTypeSimd_ofScalar_inj {a b : ValType}
    (h : ValTypeSimd.ofScalar a = ValTypeSimd.ofScalar b) : a = b := by
  cases a <;> cases b <;> simp [ValTypeSimd.ofScalar] at h ⊢

private theorem ValTypeSimd_ofScalar_isScalar (t : ValType) :
    (ValTypeSimd.ofScalar t).isScalar = true := by
  cases t <;> rfl

private theorem FuncTypeSimd_ofScalar_isHostAbiScalar (ft : FuncType) :
    (FuncTypeSimd.ofScalar ft).isHostAbiScalar = true := by
  unfold FuncTypeSimd.isHostAbiScalar FuncTypeSimd.ofScalar
  simp [List.all_map, ValTypeSimd_ofScalar_isScalar]

private theorem encodeValTypeSimd_ofScalar (t : ValType) :
    encodeValTypeSimd (ValTypeSimd.ofScalar t) = encodeValType t := by
  cases t <;> rfl

private theorem encodeBlockTypeSimd_ofScalar (bt : BlockType) :
    encodeBlockTypeSimd (BlockTypeSimd.ofScalar bt) = encodeBlockType bt := by
  cases bt with
  | empty => rfl
  | val t => exact encodeValTypeSimd_ofScalar t

private theorem encodeFuncTypeSimd_ofScalar (ft : FuncType) :
    encodeFuncTypeSimd (FuncTypeSimd.ofScalar ft) = encodeFuncType ft := by
  unfold encodeFuncTypeSimd encodeFuncType FuncTypeSimd.ofScalar encodeVec
  simp [List.flatMap_map, encodeValTypeSimd_ofScalar]

private theorem encodeLocalDeclSimd_ofScalar (d : LocalDecl) :
    encodeLocalDeclSimd (LocalDeclSimd.ofScalar d) = encodeLocalDecl d := by
  unfold encodeLocalDeclSimd encodeLocalDecl LocalDeclSimd.ofScalar
  rw [encodeValTypeSimd_ofScalar]

mutual
private theorem encodeInstrSimd_embedScalar (i : Instr) :
    encodeInstrSimd (embedScalarInstr i) = encodeInstr i := by
  cases i with
  | block bt body =>
    simp [embedScalarInstr, encodeInstrSimd, encodeInstr, encodeBlockTypeSimd_ofScalar,
          encodeInstrsSimd_embedScalar body]
  | loop bt body =>
    simp [embedScalarInstr, encodeInstrSimd, encodeInstr, encodeBlockTypeSimd_ofScalar,
          encodeInstrsSimd_embedScalar body]
  | if_ bt tb eb =>
    cases eb with
    | none =>
      simp [embedScalarInstr, encodeInstrSimd, encodeInstr, encodeBlockTypeSimd_ofScalar,
            encodeInstrsSimd_embedScalar tb]
    | some e =>
      simp [embedScalarInstr, encodeInstrSimd, encodeInstr, encodeBlockTypeSimd_ofScalar,
            encodeInstrsSimd_embedScalar tb, encodeInstrsSimd_embedScalar e]
  | _ => rfl

private theorem encodeInstrsSimd_embedScalar (xs : List Instr) :
    encodeInstrsSimd (embedScalarInstrs xs) = encodeInstrs xs := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp [embedScalarInstrs, encodeInstrsSimd, encodeInstrs,
          encodeInstrSimd_embedScalar x, encodeInstrsSimd_embedScalar rest]
end

private theorem encodeFuncBodySimd_embedScalar (fb : FuncBody) :
    encodeFuncBodySimd (embedScalarFuncBody fb) = encodeFuncBody fb := by
  unfold encodeFuncBodySimd encodeFuncBody encodeFuncBodySimdPayload encodeFuncBodyPayload
         embedScalarFuncBody encodeVec
  simp [List.flatMap_map, encodeLocalDeclSimd_ofScalar, encodeInstrsSimd_embedScalar]

/-- Embedding a scalar `wasm_int` module produces BYTE-FOR-BYTE IDENTICAL encoding. -/
theorem encodeSimdModule_embedScalar (m : WasmModule) :
    encodeSimdModule (embedScalar m) = encodeModule m := by
  unfold encodeSimdModule encodeModule embedScalar
         encodeTypeSecSimd encodeTypeSec encodeFuncSecSimd encodeFuncSec
         encodeMemSecSimd encodeMemSec encodeExportSecSimd encodeExportSec
         encodeCodeSecSimd encodeCodeSec encodeVec
  simp [List.isEmpty_map, List.flatMap_map, encodeFuncTypeSimd_ofScalar, encodeFuncBodySimd_embedScalar]
  cases m.memory <;> rfl

mutual
private theorem embedScalarInstr_encodable (i : Instr) (h : i.Encodable) :
    (embedScalarInstr i).Encodable := by
  cases i with
  | block _ body => exact embedScalarInstrs_encodable body h
  | loop _ body => exact embedScalarInstrs_encodable body h
  | if_ _ tb eb =>
    cases eb with
    | none => exact embedScalarInstrs_encodable tb h
    | some e => exact ⟨embedScalarInstrs_encodable tb h.1, embedScalarInstrs_encodable e h.2⟩
  | _ => exact h

private theorem embedScalarInstrs_encodable (xs : List Instr) (h : InstrsEncodable xs) :
    InstrsSimdEncodable (embedScalarInstrs xs) := by
  cases xs with
  | nil => trivial
  | cons x rest =>
    exact ⟨embedScalarInstr_encodable x h.1, embedScalarInstrs_encodable rest h.2⟩
end

private theorem embedScalar_encodable (m : WasmModule) (h : m.Encodable) :
    (embedScalar m).Encodable := by
  rcases h with ⟨htLen, htAll, htSecLen, hfLen, hfAll, hfSecLen, hmem,
                 heLen, heAll, heSecLen, hcLen, hcAll, hcSecLen⟩
  unfold WasmSimdModule.Encodable embedScalar
  have htEq : encodeVec encodeFuncTypeSimd (m.types.map FuncTypeSimd.ofScalar) =
      encodeVec encodeFuncType m.types := by
    unfold encodeVec; simp [List.flatMap_map, encodeFuncTypeSimd_ofScalar]
  have hcEq : encodeVec encodeFuncBodySimd (m.codes.map embedScalarFuncBody) =
      encodeVec encodeFuncBody m.codes := by
    unfold encodeVec; simp [List.flatMap_map, encodeFuncBodySimd_embedScalar]
  refine ⟨by simpa using htLen, ?_, by rw [htEq]; exact htSecLen,
          hfLen, hfAll, hfSecLen, hmem, heLen, heAll, heSecLen,
          by simpa using hcLen, ?_, by rw [hcEq]; exact hcSecLen⟩
  · intro ft hft
    rcases List.mem_map.mp hft with ⟨ft0, hmem0, rfl⟩
    have h0 := htAll ft0 hmem0
    simpa [FuncTypeSimd.ofScalar] using h0
  · intro fb hfb
    rcases List.mem_map.mp hfb with ⟨fb0, hmem0, rfl⟩
    rcases hcAll fb0 hmem0 with ⟨hl1, hl2, hb, hp⟩
    refine ⟨by simpa [embedScalarFuncBody] using hl1, ?_, embedScalarInstrs_encodable _ hb, ?_⟩
    · intro d hd
      rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
      exact hl2 d0 hd0
    · have hpayEq : encodeFuncBodySimdPayload (embedScalarFuncBody fb0) = encodeFuncBodyPayload fb0 := by
        unfold encodeFuncBodySimdPayload encodeFuncBodyPayload embedScalarFuncBody encodeVec
        simp [List.flatMap_map, encodeLocalDeclSimd_ofScalar, encodeInstrsSimd_embedScalar]
      rw [hpayEq]; exact hp

/-- Decoding any canonical scalar `wasm_int` binary in `WasmSimd` yields `embedScalar m`. -/
theorem decodeSimdModule_of_scalar (m : WasmModule) (h : m.Encodable) :
    decodeSimdModule (encodeModule m) = .ok (embedScalar m) := by
  rw [← encodeSimdModule_embedScalar m]
  exact decodeSimdModule_encodeSimdModule (embedScalar m) (embedScalar_encodable m h)

/-! #### Validation Preservation Under `embedScalar` -/

private theorem pushVal_ofScalar (st : ValState) (t : Option ValType) :
    (ValStateSimd.ofScalar st).pushVal (t.map ValTypeSimd.ofScalar) =
      ValStateSimd.ofScalar (st.pushVal t) := rfl

private theorem pushVals_ofScalar (st : ValState) (ts : List ValType) :
    (ValStateSimd.ofScalar st).pushVals (ts.map ValTypeSimd.ofScalar) =
      ValStateSimd.ofScalar (st.pushVals ts) := by
  induction ts generalizing st with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, ValStateSimd.pushVals, ValState.pushVals, List.foldl_cons]
    exact ih (st.pushVal (some t))

private theorem popVal_ofScalar {st st' : ValState} {t : Option ValType}
    (h : st.popVal = .ok (t, st')) :
    (ValStateSimd.ofScalar st).popVal = .ok (t.map ValTypeSimd.ofScalar, ValStateSimd.ofScalar st') := by
  unfold ValState.popVal at h
  unfold ValStateSimd.popVal ValStateSimd.ofScalar
  cases hctrls : st.ctrls with
  | nil => rw [hctrls] at h; cases h
  | cons fr rest =>
    rw [hctrls] at h
    simp only [List.map_cons, List.length_map, CtrlFrameSimd.ofScalar] at h ⊢
    by_cases hlen : st.vals.length == fr.height
    · simp only [hlen, ↓reduceIte] at h ⊢
      cases hunr : fr.unreachable
      · simp [hunr] at h
      · simp [hunr] at h
        rcases h with ⟨rfl, rfl⟩
        simp [CtrlFrameSimd.ofScalar, hctrls, hunr]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hvals : st.vals with
      | nil => simp [hvals] at h
      | cons v vs =>
        simp [hvals] at h
        rcases h with ⟨rfl, rfl⟩
        simp [CtrlFrameSimd.ofScalar]

private theorem popValExpect_ofScalar {st st' : ValState} {expect res : Option ValType}
    (h : st.popValExpect expect = .ok (res, st')) :
    (ValStateSimd.ofScalar st).popValExpect (expect.map ValTypeSimd.ofScalar) =
      .ok (res.map ValTypeSimd.ofScalar, ValStateSimd.ofScalar st') := by
  unfold ValState.popValExpect at h
  unfold ValStateSimd.popValExpect
  cases hp : st.popVal with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rcases p with ⟨actual, st1⟩
    rw [hp] at h
    rw [popVal_ofScalar hp]
    simp only [bind, Except.bind] at h ⊢
    cases actual <;> cases expect <;> simp only [Option.map_none, Option.map_some] at h ⊢
    · injection h with h1; injection h1 with hr hs; subst hr hs; rfl
    · injection h with h1; injection h1 with hr hs; subst hr hs; rfl
    · injection h with h1; injection h1 with hr hs; subst hr hs; rfl
    · rename_i a e
      by_cases heq : (a == e) = true
      · have hEq' : (ValTypeSimd.ofScalar a == ValTypeSimd.ofScalar e) = true := by
          cases a <;> cases e <;> first | rfl | cases heq
        simp only [heq, ↓reduceIte] at h
        simp only [hEq', ↓reduceIte]
        injection h with h1; injection h1 with hr hs; subst hr hs; rfl
      · simp [heq] at h

private theorem popVals_ofScalar {st st' : ValState} {ts : List ValType}
    (h : st.popVals ts = .ok st') :
    (ValStateSimd.ofScalar st).popVals (ts.map ValTypeSimd.ofScalar) =
      .ok (ValStateSimd.ofScalar st') := by
  unfold ValState.popVals at h
  unfold ValStateSimd.popVals
  rw [← List.map_reverse]
  generalize ts.reverse = rs at h ⊢
  induction rs generalizing st with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, List.map_nil] at h ⊢
    injection h with hs; subst hs; rfl
  | cons t rest ih =>
    simp only [List.foldlM_cons, List.map_cons, bind, Except.bind] at h ⊢
    cases hp : st.popValExpect (some t) with
    | error e => rw [hp] at h; cases h
    | ok p =>
      rcases p with ⟨_, s1⟩
      rw [hp] at h
      have hp' := popValExpect_ofScalar hp
      simp only [Option.map_some] at hp'
      rw [hp']
      exact ih h

private theorem markUnreachable_ofScalar {st st' : ValState}
    (h : st.markUnreachable = .ok st') :
    (ValStateSimd.ofScalar st).markUnreachable = .ok (ValStateSimd.ofScalar st') := by
  unfold ValState.markUnreachable at h
  unfold ValStateSimd.markUnreachable ValStateSimd.ofScalar
  cases hctrls : st.ctrls with
  | nil => rw [hctrls] at h; cases h
  | cons fr rest =>
    rw [hctrls] at h
    injection h with hs; subst hs
    simp [CtrlFrameSimd.ofScalar, List.map_drop]

private theorem popCtrl_ofScalar {st st' : ValState} {fr : CtrlFrame}
    (h : st.popCtrl = .ok (fr, st')) :
    (ValStateSimd.ofScalar st).popCtrl = .ok (CtrlFrameSimd.ofScalar fr, ValStateSimd.ofScalar st') := by
  unfold ValState.popCtrl at h
  unfold ValStateSimd.popCtrl ValStateSimd.ofScalar
  cases hctrls : st.ctrls with
  | nil => rw [hctrls] at h; cases h
  | cons f rest =>
    rw [hctrls] at h
    dsimp only at h
    simp only [List.map_cons, CtrlFrameSimd.ofScalar]
    cases hp : st.popVals f.endTypes with
    | error e => rw [hp] at h; cases h
    | ok st1 =>
      rw [hp] at h
      have hp' := popVals_ofScalar hp
      dsimp only [ValStateSimd.ofScalar, CtrlFrameSimd.ofScalar] at hp'
      rw [hctrls] at hp'
      simp only [List.map_cons, CtrlFrameSimd.ofScalar] at hp'
      rw [hp']
      simp only [bind, Except.bind] at h ⊢
      by_cases hne : (st1.vals.length != f.height) = true
      · simp [hne] at h
      · simp only [hne] at h
        have hne'' : ¬ ((st1.vals.map (Option.map ValTypeSimd.ofScalar)).length != f.height) = true := by
          simpa using hne
        simp only [hne'']
        injection h with h1; injection h1 with hf hs; subst hf hs
        rfl

private theorem funcTypeOfSimd?_embedScalar (m : WasmModule) (fidx : Nat) :
    funcTypeOfSimd? (embedScalar m) fidx = (funcTypeOf? m fidx).map FuncTypeSimd.ofScalar := by
  unfold funcTypeOfSimd? funcTypeOf? embedScalar
  cases m.funcs[fidx]? with
  | none => rfl
  | some tidx => simp

private theorem checkMemOpSimd_embedScalar {m : WasmModule} {ma : MemArg} {na : Nat}
    (h : checkMemOp m ma na = .ok ()) :
    checkMemOpSimd (embedScalar m) ma na = .ok () := by
  unfold checkMemOp at h
  unfold checkMemOpSimd embedScalar
  dsimp only
  by_cases h1 : (!m.memory.isSome) = true
  · simp [h1] at h
  · by_cases h2 : ma.align > na
    · simp [h1, h2] at h
    · simp [h1, h2]

private theorem validateUnOpSimd_ofScalar {st st' : ValState} {a r : ValType}
    (h : validateUnOp st a r = .ok st') :
    validateUnOpSimd (ValStateSimd.ofScalar st) (ValTypeSimd.ofScalar a) (ValTypeSimd.ofScalar r) =
      .ok (ValStateSimd.ofScalar st') := by
  unfold validateUnOp at h; unfold validateUnOpSimd
  cases hp : st.popValExpect (some a) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rcases p with ⟨_, s1⟩
    rw [hp] at h
    have hp' := popValExpect_ofScalar hp
    simp only [Option.map_some] at hp'
    rw [hp']
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    injection h with hs; subst hs; rfl

private theorem validateBinOpSimd_ofScalar {st st' : ValState} {a b r : ValType}
    (h : validateBinOp st a b r = .ok st') :
    validateBinOpSimd (ValStateSimd.ofScalar st) (ValTypeSimd.ofScalar a)
      (ValTypeSimd.ofScalar b) (ValTypeSimd.ofScalar r) = .ok (ValStateSimd.ofScalar st') := by
  unfold validateBinOp at h; unfold validateBinOpSimd
  cases hp1 : st.popValExpect (some b) with
  | error e => rw [hp1] at h; cases h
  | ok p1 =>
    rcases p1 with ⟨_, s1⟩
    rw [hp1] at h
    have hp1' := popValExpect_ofScalar hp1; simp only [Option.map_some] at hp1'
    rw [hp1']; simp only [bind, Except.bind] at h ⊢
    cases hp2 : s1.popValExpect (some a) with
    | error e => rw [hp2] at h; cases h
    | ok p2 =>
      rcases p2 with ⟨_, s2⟩
      rw [hp2] at h
      have hp2' := popValExpect_ofScalar hp2; simp only [Option.map_some] at hp2'
      rw [hp2']; simp only [pure, Except.pure] at h ⊢
      injection h with hs; subst hs; rfl

private theorem validateLoadSimd_ofScalar {m : WasmModule} {st st' : ValState} {ma : MemArg}
    {na : Nat} {res : ValType} (h : validateLoad m st ma na res = .ok st') :
    validateLoadSimd (embedScalar m) (ValStateSimd.ofScalar st) ma na (ValTypeSimd.ofScalar res) =
      .ok (ValStateSimd.ofScalar st') := by
  unfold validateLoad at h; unfold validateLoadSimd
  cases hc : checkMemOp m ma na with
  | error e => rw [hc] at h; cases h
  | ok u =>
    cases u
    rw [hc] at h
    rw [checkMemOpSimd_embedScalar hc]
    simp only [bind, Except.bind] at h ⊢
    cases hp : st.popValExpect (some .i32) with
    | error e => rw [hp] at h; cases h
    | ok p =>
      rcases p with ⟨_, s1⟩
      rw [hp] at h
      have hp' := popValExpect_ofScalar hp
      simp only [Option.map_some, ValTypeSimd.ofScalar] at hp'
      rw [hp']; simp only [pure, Except.pure] at h ⊢
      injection h with hs; subst hs; rfl

private theorem validateStoreSimd_ofScalar {m : WasmModule} {st st' : ValState} {ma : MemArg}
    {na : Nat} {valTy : ValType} (h : validateStore m st ma na valTy = .ok st') :
    validateStoreSimd (embedScalar m) (ValStateSimd.ofScalar st) ma na (ValTypeSimd.ofScalar valTy) =
      .ok (ValStateSimd.ofScalar st') := by
  unfold validateStore at h; unfold validateStoreSimd
  cases hc : checkMemOp m ma na with
  | error e => rw [hc] at h; cases h
  | ok u =>
    cases u
    rw [hc] at h
    rw [checkMemOpSimd_embedScalar hc]
    simp only [bind, Except.bind] at h ⊢
    cases hp1 : st.popValExpect (some valTy) with
    | error e => rw [hp1] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨_, s1⟩
      rw [hp1] at h
      have hp1' := popValExpect_ofScalar hp1; simp only [Option.map_some] at hp1'
      rw [hp1']; dsimp only at h ⊢
      cases hp2 : s1.popValExpect (some .i32) with
      | error e => rw [hp2] at h; cases h
      | ok p2 =>
        rcases p2 with ⟨_, s2⟩
        rw [hp2] at h
        have hp2' := popValExpect_ofScalar hp2
        simp only [Option.map_some, ValTypeSimd.ofScalar] at hp2'
        rw [hp2']; simp only [pure, Except.pure] at h ⊢
        injection h with hs; subst hs; rfl

private theorem blockType_resultTypes_ofScalar (bt : BlockType) :
    (BlockTypeSimd.ofScalar bt).resultTypes = bt.resultTypes.map ValTypeSimd.ofScalar := by
  cases bt <;> rfl

private theorem labelTypes_ofScalar (fr : CtrlFrame) :
    (CtrlFrameSimd.ofScalar fr).labelTypes = fr.labelTypes.map ValTypeSimd.ofScalar := by
  cases fr with
  | mk k _ _ _ => cases k <;> rfl

mutual
private theorem validateInstrSimd_embedScalar (m : WasmModule) (locals : Array ValType)
    (st st' : ValState) (i : Instr)
    (h : validateInstr m locals st i = .ok st') :
    validateInstrSimd (embedScalar m) (locals.map ValTypeSimd.ofScalar)
      (ValStateSimd.ofScalar st) (embedScalarInstr i) = .ok (ValStateSimd.ofScalar st') := by
  cases i with
  | unreachable => exact markUnreachable_ofScalar h
  | nop =>
    unfold validateInstr at h; injection h with hs; subst hs; rfl
  | block bt body =>
    unfold validateInstr at h
    unfold embedScalarInstr validateInstrSimd
    dsimp only at h ⊢
    have hctrlEq : (ValStateSimd.ofScalar st).pushCtrl .block (BlockTypeSimd.ofScalar bt).resultTypes =
        ValStateSimd.ofScalar (st.pushCtrl .block bt.resultTypes) := by
      simp [ValStateSimd.pushCtrl, ValState.pushCtrl, ValStateSimd.ofScalar,
            CtrlFrameSimd.ofScalar, blockType_resultTypes_ofScalar]
    cases hb : validateInstrs m locals (st.pushCtrl .block bt.resultTypes) body with
    | error e => rw [hb] at h; cases h
    | ok s2 =>
      rw [hb] at h
      rw [hctrlEq, validateInstrsSimd_embedScalar m locals (st.pushCtrl .block bt.resultTypes) s2 body hb]
      simp only [bind, Except.bind] at h ⊢
      cases hp : s2.popCtrl with
      | error e => rw [hp] at h; cases h
      | ok p =>
        rcases p with ⟨fr, s3⟩
        rw [hp] at h
        rw [popCtrl_ofScalar hp]
        simp only [pure, Except.pure] at h ⊢
        injection h with hs; subst hs
        exact congrArg Except.ok (pushVals_ofScalar s3 fr.endTypes)
  | loop bt body =>
    unfold validateInstr at h
    unfold embedScalarInstr validateInstrSimd
    dsimp only at h ⊢
    have hctrlEq : (ValStateSimd.ofScalar st).pushCtrl .loop (BlockTypeSimd.ofScalar bt).resultTypes =
        ValStateSimd.ofScalar (st.pushCtrl .loop bt.resultTypes) := by
      simp [ValStateSimd.pushCtrl, ValState.pushCtrl, ValStateSimd.ofScalar,
            CtrlFrameSimd.ofScalar, blockType_resultTypes_ofScalar]
    cases hb : validateInstrs m locals (st.pushCtrl .loop bt.resultTypes) body with
    | error e => rw [hb] at h; cases h
    | ok s2 =>
      rw [hb] at h
      rw [hctrlEq, validateInstrsSimd_embedScalar m locals (st.pushCtrl .loop bt.resultTypes) s2 body hb]
      simp only [bind, Except.bind] at h ⊢
      cases hp : s2.popCtrl with
      | error e => rw [hp] at h; cases h
      | ok p =>
        rcases p with ⟨fr, s3⟩
        rw [hp] at h
        rw [popCtrl_ofScalar hp]
        simp only [pure, Except.pure] at h ⊢
        injection h with hs; subst hs
        exact congrArg Except.ok (pushVals_ofScalar s3 fr.endTypes)
  | if_ bt tb eb =>
    cases eb with
    | none =>
      unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
      cases hp0 : st.popValExpect (some .i32) with
      | error e => rw [hp0] at h; cases h
      | ok p0 =>
        rcases p0 with ⟨_, s0⟩
        rw [hp0] at h
        have hp0' := popValExpect_ofScalar hp0
        simp only [Option.map_some, ValTypeSimd.ofScalar] at hp0'
        rw [hp0']; simp only [bind, Except.bind] at h ⊢
        cases hb : validateInstrs m locals (s0.pushCtrl .if_ bt.resultTypes) tb with
        | error e => rw [hb] at h; cases h
        | ok s2 =>
          rw [hb] at h
          have hb' := validateInstrsSimd_embedScalar m locals (s0.pushCtrl .if_ bt.resultTypes) s2 tb hb
          have hctrlEq : (ValStateSimd.ofScalar s0).pushCtrl .if_ (BlockTypeSimd.ofScalar bt).resultTypes =
              ValStateSimd.ofScalar (s0.pushCtrl .if_ bt.resultTypes) := by
            simp [ValStateSimd.pushCtrl, ValState.pushCtrl, ValStateSimd.ofScalar,
                  CtrlFrameSimd.ofScalar, blockType_resultTypes_ofScalar]
          rw [hctrlEq, hb']; dsimp only at h ⊢
          cases hpc : s2.popCtrl with
          | error e => rw [hpc] at h; cases h
          | ok pc =>
            rcases pc with ⟨fr, s3⟩
            rw [hpc] at h; rw [popCtrl_ofScalar hpc]
            simp only [pure, Except.pure, CtrlFrameSimd.ofScalar, List.isEmpty_map] at h ⊢
            split at h
            · cases h
            · rename_i hne; simp only [hne]
              injection h with hs; subst hs; rfl
    | some eb =>
      unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
      cases hp0 : st.popValExpect (some .i32) with
      | error e => rw [hp0] at h; cases h
      | ok p0 =>
        rcases p0 with ⟨_, s0⟩
        rw [hp0] at h
        have hp0' := popValExpect_ofScalar hp0
        simp only [Option.map_some, ValTypeSimd.ofScalar] at hp0'
        rw [hp0']; simp only [bind, Except.bind] at h ⊢
        have hctrlEq : ∀ sx, (ValStateSimd.ofScalar sx).pushCtrl .if_ (BlockTypeSimd.ofScalar bt).resultTypes =
            ValStateSimd.ofScalar (sx.pushCtrl .if_ bt.resultTypes) := by
          intro sx
          simp [ValStateSimd.pushCtrl, ValState.pushCtrl, ValStateSimd.ofScalar,
                CtrlFrameSimd.ofScalar, blockType_resultTypes_ofScalar]
        cases hb : validateInstrs m locals (s0.pushCtrl .if_ bt.resultTypes) tb with
        | error e => rw [hb] at h; cases h
        | ok s2 =>
          rw [hb] at h
          rw [hctrlEq s0, validateInstrsSimd_embedScalar m locals _ s2 tb hb]
          dsimp only at h ⊢
          cases hpc : s2.popCtrl with
          | error e => rw [hpc] at h; cases h
          | ok pc =>
            rcases pc with ⟨fr, s3⟩
            rw [hpc] at h; rw [popCtrl_ofScalar hpc]
            dsimp only at h ⊢
            cases heb : validateInstrs m locals (s3.pushCtrl .if_ bt.resultTypes) eb with
            | error e => rw [heb] at h; cases h
            | ok sElse1 =>
              rw [heb] at h
              rw [hctrlEq s3, validateInstrsSimd_embedScalar m locals _ sElse1 eb heb]
              dsimp only at h ⊢
              cases hpc2 : sElse1.popCtrl with
              | error e => rw [hpc2] at h; cases h
              | ok pc2 =>
                rcases pc2 with ⟨fr2, sElse2⟩
                rw [hpc2] at h; rw [popCtrl_ofScalar hpc2]
                simp only [pure, Except.pure] at h ⊢
                injection h with hs; subst hs
                exact congrArg Except.ok (pushVals_ofScalar sElse2 fr2.endTypes)
  | br l =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    simp only [ValStateSimd.ofScalar, List.getElem?_map]
    cases hfr : st.ctrls[l]? with
    | none => rw [hfr] at h; cases h
    | some fr =>
      rw [hfr] at h; dsimp only [Option.map_some] at h ⊢
      rw [labelTypes_ofScalar]
      cases hp : st.popVals fr.labelTypes with
      | error e => rw [hp] at h; cases h
      | ok s1 =>
        rw [hp] at h
        have hp' := popVals_ofScalar hp
        dsimp only [ValStateSimd.ofScalar] at hp'
        rw [hp']; simp only [bind, Except.bind] at h ⊢
        exact markUnreachable_ofScalar h
  | br_if l =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    simp only [ValStateSimd.ofScalar, List.getElem?_map]
    cases hfr : st.ctrls[l]? with
    | none => rw [hfr] at h; cases h
    | some fr =>
      rw [hfr] at h; dsimp only [Option.map_some] at h ⊢
      rw [labelTypes_ofScalar]
      cases hp1 : st.popValExpect (some .i32) with
      | error e => rw [hp1] at h; cases h
      | ok p1 =>
        rcases p1 with ⟨_, s1⟩
        rw [hp1] at h
        have hp1' := popValExpect_ofScalar hp1
        simp only [Option.map_some, ValTypeSimd.ofScalar, ValStateSimd.ofScalar] at hp1'
        rw [hp1']; simp only [bind, Except.bind] at h ⊢
        cases hp2 : s1.popVals fr.labelTypes with
        | error e => rw [hp2] at h; cases h
        | ok s2 =>
          rw [hp2] at h
          have hp2' := popVals_ofScalar hp2
          dsimp only [ValStateSimd.ofScalar] at hp2'
          rw [hp2']
          simp only [pure, Except.pure] at h ⊢
          injection h with hs; subst hs
          exact congrArg Except.ok (pushVals_ofScalar s2 fr.labelTypes)
  | return_ =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    simp only [ValStateSimd.ofScalar, List.getLast?_map]
    cases hfr : st.ctrls.getLast? with
    | none => rw [hfr] at h; cases h
    | some fr =>
      rw [hfr] at h; dsimp only [Option.map_some, CtrlFrameSimd.ofScalar] at h ⊢
      cases hp : st.popVals fr.endTypes with
      | error e => rw [hp] at h; cases h
      | ok s1 =>
        rw [hp] at h
        have hp' := popVals_ofScalar hp
        dsimp only [ValStateSimd.ofScalar] at hp'
        rw [hp']; simp only [bind, Except.bind] at h ⊢
        exact markUnreachable_ofScalar h
  | call fidx =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    rw [funcTypeOfSimd?_embedScalar]
    cases hft : funcTypeOf? m fidx with
    | none => rw [hft] at h; cases h
    | some fty =>
      rw [hft] at h; dsimp only [Option.map_some, FuncTypeSimd.ofScalar] at h ⊢
      cases hp : st.popVals fty.params with
      | error e => rw [hp] at h; cases h
      | ok s1 =>
        rw [hp] at h
        rw [popVals_ofScalar hp]
        simp only [bind, Except.bind, pure, Except.pure] at h ⊢
        injection h with hs; subst hs
        exact congrArg Except.ok (pushVals_ofScalar s1 fty.results)
  | drop =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    cases hp : st.popVal with
    | error e => rw [hp] at h; cases h
    | ok p =>
      rcases p with ⟨_, s1⟩
      rw [hp] at h; rw [popVal_ofScalar hp]
      simp only [bind, Except.bind, pure, Except.pure] at h ⊢
      injection h with hs; subst hs; rfl
  | select =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    cases hp1 : st.popValExpect (some .i32) with
    | error e => rw [hp1] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨_, s1⟩
      rw [hp1] at h
      have hp1' := popValExpect_ofScalar hp1
      simp only [Option.map_some, ValTypeSimd.ofScalar] at hp1'
      rw [hp1']; simp only [bind, Except.bind] at h ⊢
      cases hp2 : s1.popVal with
      | error e => rw [hp2] at h; cases h
      | ok p2 =>
        rcases p2 with ⟨t1, s2⟩
        rw [hp2] at h; rw [popVal_ofScalar hp2]
        dsimp only at h ⊢
        cases hp3 : s2.popValExpect t1 with
        | error e => rw [hp3] at h; cases h
        | ok p3 =>
          rcases p3 with ⟨t2, s3⟩
          rw [hp3] at h; rw [popValExpect_ofScalar hp3]
          simp only [pure, Except.pure] at h ⊢
          injection h with hs; subst hs; rfl
  | local_get idx =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    simp only [Array.getElem?_map]
    cases hl : locals[idx]? with
    | none => rw [hl] at h; cases h
    | some ty =>
      rw [hl] at h; dsimp only [Option.map_some] at h ⊢
      injection h with hs; subst hs; rfl
  | local_set idx =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    simp only [Array.getElem?_map]
    cases hl : locals[idx]? with
    | none => rw [hl] at h; cases h
    | some ty =>
      rw [hl] at h; dsimp only [Option.map_some] at h ⊢
      cases hp : st.popValExpect (some ty) with
      | error e => rw [hp] at h; cases h
      | ok p =>
        rcases p with ⟨_, s1⟩
        rw [hp] at h
        have hp' := popValExpect_ofScalar hp; simp only [Option.map_some] at hp'
        rw [hp']; simp only [bind, Except.bind, pure, Except.pure] at h ⊢
        injection h with hs; subst hs; rfl
  | local_tee idx =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd
    simp only [Array.getElem?_map]
    cases hl : locals[idx]? with
    | none => rw [hl] at h; cases h
    | some ty =>
      rw [hl] at h; dsimp only [Option.map_some] at h ⊢
      cases hp : st.popValExpect (some ty) with
      | error e => rw [hp] at h; cases h
      | ok p =>
        rcases p with ⟨_, s1⟩
        rw [hp] at h
        have hp' := popValExpect_ofScalar hp; simp only [Option.map_some] at hp'
        rw [hp']; simp only [bind, Except.bind, pure, Except.pure] at h ⊢
        injection h with hs; subst hs; rfl
  | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
  | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
    exact validateLoadSimd_ofScalar h
  | i32_store _ | i64_store _ | i32_store8 _ | i32_store16 _
  | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
    exact validateStoreSimd_ofScalar h
  | memory_size =>
    unfold validateInstr at h; unfold embedScalarInstr validateInstrSimd embedScalar
    dsimp only at h ⊢
    cases hm : m.memory.isSome <;> simp [hm] at h ⊢
    subst h; rfl
  | i32_const _ | i64_const _ =>
    unfold validateInstr at h; injection h with hs; subst hs; rfl
  | i32_eqz | i64_eqz | i32_clz | i32_ctz | i32_popcnt | i64_clz | i64_ctz | i64_popcnt
  | i32_wrap_i64 | i64_extend_i32_s | i64_extend_i32_u
  | i32_extend8_s | i32_extend16_s | i64_extend8_s | i64_extend16_s | i64_extend32_s =>
    exact validateUnOpSimd_ofScalar h
  | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
  | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
  | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
  | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
  | i32_add | i32_sub | i32_mul | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u
  | i32_and | i32_or | i32_xor | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
  | i64_add | i64_sub | i64_mul | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u
  | i64_and | i64_or | i64_xor | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr =>
    exact validateBinOpSimd_ofScalar h

private theorem validateInstrsSimd_embedScalar (m : WasmModule) (locals : Array ValType)
    (st st' : ValState) (xs : List Instr)
    (h : validateInstrs m locals st xs = .ok st') :
    validateInstrsSimd (embedScalar m) (locals.map ValTypeSimd.ofScalar)
      (ValStateSimd.ofScalar st) (embedScalarInstrs xs) = .ok (ValStateSimd.ofScalar st') := by
  cases xs with
  | nil =>
    unfold validateInstrs at h; injection h with hs; subst hs; rfl
  | cons i rest =>
    unfold validateInstrs at h
    unfold embedScalarInstrs validateInstrsSimd
    cases hi : validateInstr m locals st i with
    | error e => rw [hi] at h; cases h
    | ok s1 =>
      rw [hi] at h
      rw [validateInstrSimd_embedScalar m locals st s1 i hi]
      simp only [bind, Except.bind] at h ⊢
      exact validateInstrsSimd_embedScalar m locals s1 st' rest h
end

private theorem foldl_localDecl_count (decls : List LocalDecl) (acc : Nat) :
    (decls.map LocalDeclSimd.ofScalar).foldl (fun a d => a + d.count) acc =
      decls.foldl (fun a d => a + d.count) acc := by
  induction decls generalizing acc with
  | nil => rfl
  | cons d rest ih => exact ih (acc + d.count)

private theorem flatMap_localDecl_ofScalar (decls : List LocalDecl) :
    (decls.map LocalDeclSimd.ofScalar).flatMap (fun d => List.replicate d.count d.ty) =
      (decls.flatMap (fun d => List.replicate d.count d.ty)).map ValTypeSimd.ofScalar := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp [LocalDeclSimd.ofScalar, List.map_replicate, List.map_append, ih]

private theorem expandLocalTypesSimd_embedScalar {params : List ValType} {decls : List LocalDecl}
    {arr : Array ValType} (h : expandLocalTypes params decls = .ok arr) :
    expandLocalTypesSimd (params.map ValTypeSimd.ofScalar) (decls.map LocalDeclSimd.ofScalar) =
      .ok (arr.map ValTypeSimd.ofScalar) := by
  unfold expandLocalTypes at h
  unfold expandLocalTypesSimd
  rw [List.length_map, foldl_localDecl_count]
  by_cases hgt : params.length + decls.foldl (fun acc d => acc + d.count) 0 > MAX_LOCALS
  · simp [hgt] at h
  · simp only [hgt, ↓reduceIte, pure, Except.pure] at h ⊢
    injection h with harr; subst harr
    congr 1
    rw [flatMap_localDecl_ofScalar, ← List.map_append, List.map_toArray]

private theorem validateFuncSimd_embedScalar {m : WasmModule} {tidx : Nat} {fb : FuncBody}
    (h : validateFunc m tidx fb = .ok ()) :
    validateFuncSimd (embedScalar m) tidx (embedScalarFuncBody fb) = .ok () := by
  unfold validateFunc at h
  unfold validateFuncSimd embedScalar embedScalarFuncBody
  simp only [List.getElem?_map]
  cases ht : m.types[tidx]? with
  | none => rw [ht] at h; cases h
  | some fty =>
    rw [ht] at h; dsimp only [Option.map_some, FuncTypeSimd.ofScalar] at h ⊢
    cases hexp : expandLocalTypes fty.params fb.locals with
    | error e => rw [hexp] at h; cases h
    | ok locs =>
      rw [hexp] at h
      rw [expandLocalTypesSimd_embedScalar hexp]
      simp only [bind, Except.bind] at h ⊢
      let st0 : ValState :=
        { vals := [], ctrls := [{ kind := .func, endTypes := fty.results, height := 0, unreachable := false }] }
      cases hi : validateInstrs m locs st0 fb.body with
      | error e => rw [hi] at h; cases h
      | ok st1 =>
        rw [hi] at h
        have hi' := validateInstrsSimd_embedScalar m locs st0 st1 fb.body hi
        change (do let st1' ← validateInstrsSimd (embedScalar m) (locs.map ValTypeSimd.ofScalar)
                     (ValStateSimd.ofScalar st0) (embedScalarInstrs fb.body)
                   let _ ← st1'.popCtrl
                   return ()) = .ok ()
        rw [hi']; simp only [bind, Except.bind] at h ⊢
        cases hp : st1.popCtrl with
        | error e => rw [hp] at h; cases h
        | ok p =>
          rw [popCtrl_ofScalar hp]; rfl

private theorem validateFuncListSimd_embedScalar {m : WasmModule} {fs : List Nat} {cs : List FuncBody}
    (h : validateFuncList m fs cs = .ok ()) :
    validateFuncListSimd (embedScalar m) fs (cs.map embedScalarFuncBody) = .ok () := by
  induction fs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons _ _ => cases h
  | cons t ts ih =>
    cases cs with
    | nil => cases h
    | cons b bs =>
      unfold validateFuncList at h
      unfold validateFuncListSimd
      simp only [List.map_cons]
      cases hf : validateFunc m t b with
      | error e => rw [hf] at h; cases h
      | ok u =>
        cases u; rw [hf] at h
        rw [validateFuncSimd_embedScalar hf]
        simp only [bind, Except.bind] at h ⊢
        exact ih h

private theorem checkUniqueExportsSimd_of_scalar {seen : List String} {exps : List Export}
    (h : checkUniqueExports seen exps = .ok ()) :
    checkUniqueExportsSimd seen exps = .ok () := by
  induction exps generalizing seen with
  | nil => rfl
  | cons e rest ih =>
    unfold checkUniqueExports at h
    unfold checkUniqueExportsSimd
    cases hc : seen.contains e.name
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h
    · have hmem : e.name ∈ seen := List.contains_iff_mem.mp hc
      simp [hmem] at h

private theorem forIn_funcs_to_range {n : Nat} {fs : List Nat}
    (h : (forIn fs PUnit.unit (fun tidx _ =>
            if tidx ≥ n then do
              Except.error (ValidateErr.invalidTypeIdx tidx)
              pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit)) : Except ValidateErr PUnit) = .ok PUnit.unit) :
    validateFuncTypesInRange n fs = .ok () ∧ (∀ tidx ∈ fs, tidx < n) := by
  induction fs with
  | nil => exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons t ts ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    by_cases hge : t ≥ n
    · simp [hge] at h
    · simp only [hge, ↓reduceIte, pure, Except.pure] at h
      rcases ih h with ⟨hval, hall⟩
      refine ⟨?_, ?_⟩
      · unfold validateFuncTypesInRange
        simp [hge, hval]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · omega
        · exact hall x hmem

private theorem forIn_exports_to_simd {m : WasmModule} {es : List Export}
    (htypes : ∀ tidx ∈ m.funcs, tidx < m.types.length)
    (h : (forIn es PUnit.unit (fun e _ => do
            validateExport m e
            pure (ForInStep.yield PUnit.unit)) : Except ValidateErr PUnit) = .ok PUnit.unit) :
    validateExportsSimd (embedScalar m) es = .ok () := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases he : validateExport m e with
    | error err => rw [he] at h; cases h
    | ok u =>
      cases u
      rw [he] at h
      simp only [pure, Except.pure] at h
      unfold validateExportsSimd
      have he' : validateExportSimd (embedScalar m) e = .ok () := by
        unfold validateExport at he
        unfold validateExportSimd
        cases hdesc : e.desc with
        | func idx =>
          rw [hdesc] at he
          have hlenEq : (embedScalar m).funcs.length = m.funcs.length := rfl
          rw [hlenEq]
          by_cases hlt : idx < m.funcs.length
          · simp only [hlt, ↓reduceIte]
            rw [funcTypeOfSimd?_embedScalar]
            have hget : ∃ tidx, m.funcs[idx]? = some tidx ∧ tidx ∈ m.funcs :=
              ⟨m.funcs[idx]'hlt, List.getElem?_eq_getElem hlt, List.getElem_mem hlt⟩
            rcases hget with ⟨tidx, hgetF, hmemF⟩
            have htlt : tidx < m.types.length := htypes tidx hmemF
            have hfty : funcTypeOf? m idx = some (m.types[tidx]'htlt) := by
              unfold funcTypeOf?; rw [hgetF]; dsimp only; rw [List.getElem?_eq_getElem htlt]
            rw [hfty]
            simp [FuncTypeSimd_ofScalar_isHostAbiScalar]
          · simp [hlt] at he
        | mem idx =>
          rw [hdesc] at he
          have hmemEq : (embedScalar m).memory = m.memory := rfl
          rw [hmemEq]
          by_cases h0 : (idx == 0 && m.memory.isSome) = true
          · simp [h0]
          · by_cases h1 : (!m.memory.isSome) = true <;> simp [h0, h1] at he
      rw [he']; simp only [bind, Except.bind]
      exact ih h

private theorem validateTail_embedScalar (m : WasmModule) (vm : ValidatedModule)
    (hallTypes : ∀ tidx ∈ m.funcs, tidx < m.types.length)
    (htail : (do
      checkUniqueExports [] m.exports
      for e in m.exports do validateExport m e
      validateFuncList m m.funcs m.codes
      return ValidatedModule.mk m : Except ValidateErr ValidatedModule) = Except.ok vm) :
    (do
      checkUniqueExportsSimd [] (embedScalar m).exports
      validateExportsSimd (embedScalar m) (embedScalar m).exports
      validateFuncListSimd (embedScalar m) (embedScalar m).funcs (embedScalar m).codes
      return ValidatedSimdModule.mk (embedScalar m) : Except ValidateSimdErr ValidatedSimdModule) =
      Except.ok (ValidatedSimdModule.mk (embedScalar m)) := by
  cases huniq : checkUniqueExports [] m.exports with
  | error e => rw [huniq] at htail; cases htail
  | ok u2 =>
    cases u2
    rw [huniq] at htail
    have htail2 : (do
      for e in m.exports do validateExport m e
      validateFuncList m m.funcs m.codes
      return ValidatedModule.mk m : Except ValidateErr ValidatedModule) = Except.ok vm := htail
    have huniqS : checkUniqueExportsSimd [] (embedScalar m).exports = Except.ok () :=
      checkUniqueExportsSimd_of_scalar huniq
    rw [huniqS]
    change (do
      validateExportsSimd (embedScalar m) (embedScalar m).exports
      validateFuncListSimd (embedScalar m) (embedScalar m).funcs (embedScalar m).codes
      return ValidatedSimdModule.mk (embedScalar m) : Except ValidateSimdErr ValidatedSimdModule) =
      Except.ok (ValidatedSimdModule.mk (embedScalar m))
    cases hfor2 : (forIn m.exports PUnit.unit (fun e _ => do validateExport m e; pure (ForInStep.yield PUnit.unit)) : Except ValidateErr PUnit) with
    | error e => rw [hfor2] at htail2; cases htail2
    | ok u3 =>
      cases u3
      rw [hfor2] at htail2
      have htail3 : (do
        validateFuncList m m.funcs m.codes
        return ValidatedModule.mk m : Except ValidateErr ValidatedModule) = Except.ok vm := htail2
      have hexpS : validateExportsSimd (embedScalar m) (embedScalar m).exports = Except.ok () :=
        forIn_exports_to_simd hallTypes hfor2
      rw [hexpS]
      change (do
        validateFuncListSimd (embedScalar m) (embedScalar m).funcs (embedScalar m).codes
        return ValidatedSimdModule.mk (embedScalar m) : Except ValidateSimdErr ValidatedSimdModule) =
        Except.ok (ValidatedSimdModule.mk (embedScalar m))
      cases hfl : validateFuncList m m.funcs m.codes with
      | error e => rw [hfl] at htail3; cases htail3
      | ok u4 =>
        cases u4
        have hflS : validateFuncListSimd (embedScalar m) (embedScalar m).funcs (embedScalar m).codes = Except.ok () :=
          validateFuncListSimd_embedScalar hfl
        rw [hflS]; rfl

/-- Every valid scalar `wasm_int` module validates cleanly in `wasm_simd128`. -/
theorem validateSimdModule_embedScalar (m : WasmModule) (vm : ValidatedModule)
    (h : validateModule m = .ok vm) :
    validateSimdModule (embedScalar m) = .ok { mod := embedScalar m } := by
  unfold validateModule at h
  unfold validateSimdModule
  by_cases hfc : m.funcs.length != m.codes.length
  · simp [hfc] at h
  · simp only [hfc, Bool.false_eq_true, ↓reduceIte] at h
    have hfc' : ¬ ((embedScalar m).funcs.length != (embedScalar m).codes.length) := by
      simpa [embedScalar] using hfc
    simp only [hfc', Bool.false_eq_true, ↓reduceIte]
    cases hfor1 : (forIn m.funcs PUnit.unit (fun tidx _ =>
        if tidx ≥ m.types.length then do
          Except.error (ValidateErr.invalidTypeIdx tidx)
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) : Except ValidateErr PUnit) with
    | error e => rw [hfor1] at h; cases h
    | ok u1 =>
      cases u1
      rw [hfor1] at h
      rcases forIn_funcs_to_range hfor1 with ⟨hrange, hallTypes⟩
      have hrange' : validateFuncTypesInRange (embedScalar m).types.length (embedScalar m).funcs = .ok () := by
        simpa [embedScalar] using hrange
      rw [hrange']
      change (match (embedScalar m).memory with
              | none => do
                checkUniqueExportsSimd [] (embedScalar m).exports
                validateExportsSimd (embedScalar m) (embedScalar m).exports
                validateFuncListSimd (embedScalar m) (embedScalar m).funcs (embedScalar m).codes
                return ValidatedSimdModule.mk (embedScalar m)
              | some lim =>
                if lim.minPages > lim.maxPages then
                  Except.error (ValidateSimdErr.memoryMinExceedsMax lim.minPages lim.maxPages)
                else if lim.maxPages > MAX_WASM_PAGES then
                  Except.error (ValidateSimdErr.memoryExceedsLimit lim.maxPages)
                else do
                  checkUniqueExportsSimd [] (embedScalar m).exports
                  validateExportsSimd (embedScalar m) (embedScalar m).exports
                  validateFuncListSimd (embedScalar m) (embedScalar m).funcs (embedScalar m).codes
                  return ValidatedSimdModule.mk (embedScalar m)) = Except.ok (ValidatedSimdModule.mk (embedScalar m))
      change (match m.memory with
              | none => do
                checkUniqueExports [] m.exports
                for e in m.exports do validateExport m e
                validateFuncList m m.funcs m.codes
                return ValidatedModule.mk m
              | some lim =>
                if lim.minPages > lim.maxPages then
                  Except.error (ValidateErr.memoryMinExceedsMax lim.minPages lim.maxPages)
                else if lim.maxPages > MAX_WASM_PAGES then
                  Except.error (ValidateErr.memoryExceedsLimit lim.maxPages)
                else do
                  checkUniqueExports [] m.exports
                  for e in m.exports do validateExport m e
                  validateFuncList m m.funcs m.codes
                  return ValidatedModule.mk m) = Except.ok vm at h
      have hmeq : (embedScalar m).memory = m.memory := rfl
      rw [hmeq]
      cases hmem : m.memory with
      | none =>
        rw [hmem] at h
        exact validateTail_embedScalar m vm hallTypes h
      | some lim =>
        rw [hmem] at h; dsimp only at h ⊢
        by_cases h1 : lim.minPages > lim.maxPages
        · simp [h1] at h
        · by_cases h2 : lim.maxPages > MAX_WASM_PAGES
          · simp [h1, h2] at h
          · simp only [h1, h2, ↓reduceIte] at h ⊢
            exact validateTail_embedScalar m vm hallTypes h

/-! #### Exact Execution Simulation Under `embedScalar` -/

private theorem cost_add_ofScalar (a b : WasmCostVec) :
    (WasmSimdCostVec.ofScalar a).add (WasmSimdCostVec.ofScalar b) =
      WasmSimdCostVec.ofScalar (a.add b) := by
  cases a; cases b; rfl

private theorem finishCallFrameSimd_ofScalar (mem : WasmMem) (cost : WasmCostVec)
    (carry : List Val) (callers : List CallFrame) (preObs : List WasmObsEvent) :
    finishCallFrameSimd mem (WasmSimdCostVec.ofScalar cost) (carry.map ValSimd.ofScalar)
      (callers.map CallFrameSimd.ofScalar) (preObs.map liftObsEvent) =
      liftStepOutcome (finishCallFrame mem cost carry callers preObs) := by
  cases callers with
  | nil =>
    simp [finishCallFrameSimd, finishCallFrame, liftStepOutcome, liftObsEvent, List.map_reverse]
  | cons caller outer =>
    cases caller with
    | mk locs resArity labels =>
      unfold finishCallFrameSimd finishCallFrame
      simp only [List.map_cons, CallFrameSimd.ofScalar]
      cases labels with
      | nil => simp [liftStepOutcome, liftObsEvent]
      | cons cl restCl =>
        cases cl
        simp [liftStepOutcome, liftObsEvent, LabelFrameSimd.ofScalar, CallFrameSimd.ofScalar,
              ExecStateSimd.ofScalar, List.map_append]

private theorem execBranchSimd_ofScalar (l : Nat) (curVals : List Val) (labels : List LabelFrame)
    (cf : CallFrame) (callers : List CallFrame) (mem : WasmMem) (cost : WasmCostVec)
    (preObs : List WasmObsEvent) :
    execBranchSimd l (curVals.map ValSimd.ofScalar) (labels.map LabelFrameSimd.ofScalar)
      (CallFrameSimd.ofScalar cf) (callers.map CallFrameSimd.ofScalar) mem
      (WasmSimdCostVec.ofScalar cost) (preObs.map liftObsEvent) =
      liftStepOutcome (execBranch l curVals labels cf callers mem cost preObs) := by
  unfold execBranchSimd execBranch
  simp only [List.getElem?_map, List.length_map]
  cases labels[l]? with
  | none => simp [liftStepOutcome, liftObsEvent]
  | some target =>
    dsimp only [Option.map_some, LabelFrameSimd.ofScalar]
    by_cases hlt : curVals.length < target.arity
    · simp [hlt, liftStepOutcome, liftObsEvent]
    · simp only [hlt, ↓reduceIte, ← List.map_take, ← List.map_drop]
      cases hk : target.kind with
      | loop body =>
        simp [LabelKindSimd.ofScalar, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
              ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent]
      | block =>
        simp only [LabelKindSimd.ofScalar]
        cases hdrop : labels.drop (l + 1) with
        | nil =>
          have h := finishCallFrameSimd_ofScalar mem cost (curVals.take target.arity) callers (preObs ++ [.br l])
          simpa [List.map_append, liftObsEvent] using h
        | cons parent restP =>
          simp [CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                liftStepOutcome, liftObsEvent, List.map_append]
      | if_ =>
        simp only [LabelKindSimd.ofScalar]
        cases hdrop : labels.drop (l + 1) with
        | nil =>
          have h := finishCallFrameSimd_ofScalar mem cost (curVals.take target.arity) callers (preObs ++ [.br l])
          simpa [List.map_append, liftObsEvent] using h
        | cons parent restP =>
          simp [CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                liftStepOutcome, liftObsEvent, List.map_append]
      | func =>
        have h := finishCallFrameSimd_ofScalar mem cost (curVals.take target.arity) callers (preObs ++ [.br l])
        simpa [LabelKindSimd.ofScalar, List.map_append, liftObsEvent] using h

private theorem execLoadSimd_ofScalar (mem : WasmMem) (cost : WasmCostVec) (cf : CallFrame)
    (lf : LabelFrame) (restLabels : List LabelFrame) (callers : List CallFrame)
    (restInstrs : List Instr) (ma : MemArg) (w : Nat) (conv : Nat → Val) :
    execLoadSimd mem (WasmSimdCostVec.ofScalar cost) (CallFrameSimd.ofScalar cf)
      (LabelFrameSimd.ofScalar lf) (restLabels.map LabelFrameSimd.ofScalar)
      (callers.map CallFrameSimd.ofScalar) (embedScalarInstrs restInstrs) ma w
      (fun raw => ValSimd.ofScalar (conv raw)) =
      liftStepOutcome (execLoad mem cost cf lf restLabels callers restInstrs ma w conv) := by
  cases cf; cases lf
  unfold execLoadSimd execLoad
  dsimp only [LabelFrameSimd.ofScalar]
  rename_i lfKind lfArity lfResArity lfVals lfRest
  cases lfVals with
  | nil => rfl
  | cons v vs =>
    cases v with
    | i64 _ => rfl
    | i32 addr =>
      simp only [List.map_cons, ValSimd.ofScalar]
      cases mem.loadBytesNat (addr.toNat + ma.offset) w with
      | ok raw =>
        simp [updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
              ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent, WasmSimdCostVec.ofScalar,
              WasmSimdCostVec.add, WasmCostVec.add]
        cases conv raw <;> rfl
      | error tk =>
        simp [stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent,
              WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]

private theorem execStore32Simd_ofScalar (mem : WasmMem) (cost : WasmCostVec) (cf : CallFrame)
    (lf : LabelFrame) (restLabels : List LabelFrame) (callers : List CallFrame)
    (restInstrs : List Instr) (ma : MemArg) (w : Nat) :
    execStore32Simd mem (WasmSimdCostVec.ofScalar cost) (CallFrameSimd.ofScalar cf)
      (LabelFrameSimd.ofScalar lf) (restLabels.map LabelFrameSimd.ofScalar)
      (callers.map CallFrameSimd.ofScalar) (embedScalarInstrs restInstrs) ma w =
      liftStepOutcome (execStore32 mem cost cf lf restLabels callers restInstrs ma w) := by
  unfold execStore32Simd execStore32
  dsimp only [LabelFrameSimd.ofScalar]
  cases lf.vals with
  | nil => rfl
  | cons v1 r1 =>
    cases v1 with
    | i64 _ => rfl
    | i32 val =>
      cases r1 with
      | nil => rfl
      | cons v2 vs =>
        cases v2 with
        | i64 _ => rfl
        | i32 addr =>
          simp only [List.map_cons, ValSimd.ofScalar]
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
          | ok mem' =>
            simp [updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                  ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent, WasmSimdCostVec.ofScalar,
                  WasmSimdCostVec.add, WasmCostVec.add]
          | error tk =>
            simp [stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent,
                  WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]

private theorem execStore64Simd_ofScalar (mem : WasmMem) (cost : WasmCostVec) (cf : CallFrame)
    (lf : LabelFrame) (restLabels : List LabelFrame) (callers : List CallFrame)
    (restInstrs : List Instr) (ma : MemArg) (w : Nat) :
    execStore64Simd mem (WasmSimdCostVec.ofScalar cost) (CallFrameSimd.ofScalar cf)
      (LabelFrameSimd.ofScalar lf) (restLabels.map LabelFrameSimd.ofScalar)
      (callers.map CallFrameSimd.ofScalar) (embedScalarInstrs restInstrs) ma w =
      liftStepOutcome (execStore64 mem cost cf lf restLabels callers restInstrs ma w) := by
  unfold execStore64Simd execStore64
  dsimp only [LabelFrameSimd.ofScalar]
  cases lf.vals with
  | nil => rfl
  | cons v1 r1 =>
    cases v1 with
    | i32 _ => rfl
    | i64 val =>
      cases r1 with
      | nil => rfl
      | cons v2 vs =>
        cases v2 with
        | i64 _ => rfl
        | i32 addr =>
          simp only [List.map_cons, ValSimd.ofScalar]
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
          | ok mem' =>
            simp [updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                  ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent, WasmSimdCostVec.ofScalar,
                  WasmSimdCostVec.add, WasmCostVec.add]
          | error tk =>
            simp [stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent,
                  WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]

private theorem default_ofScalar (ty : ValType) :
    ValSimd.default (ValTypeSimd.ofScalar ty) = ValSimd.ofScalar (Val.default ty) := by
  cases ty <;> rfl

private theorem defaultLocs_ofScalar (decls : List LocalDecl) :
    (decls.map LocalDeclSimd.ofScalar).flatMap (fun d => List.replicate d.count (ValSimd.default d.ty)) =
      (decls.flatMap (fun d => List.replicate d.count (Val.default d.ty))).map ValSimd.ofScalar := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp [LocalDeclSimd.ofScalar, default_ofScalar, List.map_replicate, List.map_append, ih]

private theorem blockType_arity_ofScalar (bt : BlockType) :
    (BlockTypeSimd.ofScalar bt).arity = bt.arity := by
  cases bt <;> rfl

private theorem array_set!_map {α β : Type} [Inhabited α] [Inhabited β] (f : α → β)
    (arr : Array α) (idx : Nat) (v : α) :
    (arr.map f).set! idx (f v) = (arr.set! idx v).map f := by
  by_cases h : idx < arr.size
  · simp [Array.set!, Array.setIfInBounds, h]
  · simp [Array.set!, Array.setIfInBounds, h]

/-- Single-step exact simulation of scalar `Wasm.stepWasmObs` by `WasmSimd.stepSimdObs`. -/
theorem stepSimdObs_embedScalar (m : WasmModule) (st : ExecState) :
    stepSimdObs (embedScalar m) (ExecStateSimd.ofScalar st) =
      liftStepOutcome (stepWasmObs m st) := by
  cases st with
  | mk mem cost frames =>
    unfold stepSimdObs stepWasmObs
    dsimp only [ExecStateSimd.ofScalar]
    cases frames with
    | nil => rfl
    | cons cf callers =>
      cases cf with
      | mk cfLocals cfResArity cfLabels =>
        simp only [List.map_cons, CallFrameSimd.ofScalar]
        cases cfLabels with
        | nil => rfl
        | cons lf restLabels =>
          cases lf with
          | mk lfKind lfArity lfResArity lfVals lfRest =>
            simp only [List.map_cons, LabelFrameSimd.ofScalar]
            cases lfRest with
            | nil =>
              simp only [embedScalarInstrs, List.length_map]
              by_cases hlt : lfVals.length < lfResArity
              · simp [hlt, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent]
              · simp only [hlt, ↓reduceIte, ← List.map_take]
                cases restLabels with
                | nil =>
                  exact finishCallFrameSimd_ofScalar mem cost (lfVals.take lfResArity) callers []
                | cons parent moreLabels =>
                  cases parent
                  simp [CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                        liftStepOutcome, List.map_append]
            | cons ins restInstrs =>
              let cf : CallFrame := { locals := cfLocals, resultArity := cfResArity, labels := { kind := lfKind, arity := lfArity, resultArity := lfResArity, vals := lfVals, rest := ins :: restInstrs } :: restLabels }
              let lf : LabelFrame := { kind := lfKind, arity := lfArity, resultArity := lfResArity, vals := lfVals, rest := ins :: restInstrs }
              simp only [embedScalarInstrs]
              cases ins with
              | unreachable =>
                simp [embedScalarInstr, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent,
                      WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | nop | memory_size | i32_const _ | i64_const _ =>
                simp [embedScalarInstr, updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar,
                      LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar, liftStepOutcome, ValSimd.ofScalar,
                      WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | block bt body =>
                simp [embedScalarInstr, blockType_arity_ofScalar, CallFrameSimd.ofScalar,
                      LabelFrameSimd.ofScalar, LabelKindSimd.ofScalar, ExecStateSimd.ofScalar,
                      liftStepOutcome, WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | loop bt body =>
                simp [embedScalarInstr, blockType_arity_ofScalar, CallFrameSimd.ofScalar,
                      LabelFrameSimd.ofScalar, LabelKindSimd.ofScalar, ExecStateSimd.ofScalar,
                      liftStepOutcome, WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | if_ bt tb eb =>
                cases eb with
                | none =>
                  simp only [embedScalarInstr]
                  cases lfVals with
                  | nil => rfl
                  | cons v vs =>
                    cases v with
                    | i64 _ => rfl
                    | i32 c =>
                      by_cases hc : (c != 0#32) = true <;>
                        simp [hc, ValSimd.ofScalar, blockType_arity_ofScalar, CallFrameSimd.ofScalar,
                              LabelFrameSimd.ofScalar, LabelKindSimd.ofScalar, ExecStateSimd.ofScalar,
                              liftStepOutcome, liftObsEvent, embedScalarInstrs,
                              WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
                | some e =>
                  simp only [embedScalarInstr]
                  cases lfVals with
                  | nil => rfl
                  | cons v vs =>
                    cases v with
                    | i64 _ => rfl
                    | i32 c =>
                      by_cases hc : (c != 0#32) = true <;>
                        simp [hc, ValSimd.ofScalar, blockType_arity_ofScalar, CallFrameSimd.ofScalar,
                              LabelFrameSimd.ofScalar, LabelKindSimd.ofScalar, ExecStateSimd.ofScalar,
                              liftStepOutcome, liftObsEvent,
                              WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | br l =>
                simp only [embedScalarInstr]
                have h := execBranchSimd_ofScalar l lfVals ({ lf with rest := restInstrs } :: restLabels)
                  cf callers mem (cost.add { branch := 1 }) []
                simpa [cf, lf, embedScalarInstrs, embedScalarInstr, CallFrameSimd.ofScalar,
                       LabelFrameSimd.ofScalar, WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add] using h
              | br_if l =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v vs =>
                  cases v with
                  | i64 _ => rfl
                  | i32 c =>
                    simp only [List.map_cons, ValSimd.ofScalar]
                    by_cases hc : (c != 0#32) = true
                    · simp only [hc, ↓reduceIte]
                      have h := execBranchSimd_ofScalar l vs ({ lf with vals := vs, rest := restInstrs } :: restLabels)
                        cf callers mem (cost.add { branch := 1 }) [.branch true]
                      simpa [cf, lf, ValSimd.ofScalar, embedScalarInstrs, embedScalarInstr, CallFrameSimd.ofScalar,
                             LabelFrameSimd.ofScalar, liftObsEvent, WasmSimdCostVec.ofScalar,
                             WasmSimdCostVec.add, WasmCostVec.add] using h
                    · simp [hc, updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar,
                            LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent,
                            WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | return_ =>
                simp only [embedScalarInstr, List.length_map]
                by_cases hlt : lfVals.length < cfResArity
                · simp [hlt, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent]
                · simp only [hlt, ↓reduceIte, ← List.map_take]
                  have h := finishCallFrameSimd_ofScalar mem (cost.add { branch := 1 })
                    (lfVals.take cfResArity) callers []
                  simpa [WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add] using h
              | call fidx =>
                simp only [embedScalarInstr, List.length_cons, List.length_map]
                by_cases hdep : callers.length + 1 ≥ MAX_CALL_DEPTH
                · simp [hdep, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent,
                        WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
                · simp only [hdep, ↓reduceIte]
                  rw [funcTypeOfSimd?_embedScalar]
                  simp only [embedScalar, List.getElem?_map]
                  cases funcTypeOf? m fidx with
                  | none => rfl
                  | some fty =>
                    cases m.codes[fidx]? with
                    | none => rfl
                    | some fb =>
                      simp only [Option.map_some, FuncTypeSimd.ofScalar, embedScalarFuncBody, List.length_map]
                      by_cases hlt : lfVals.length < fty.params.length
                      · simp [hlt, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent]
                      · simp [hlt, ← List.map_take, ← List.map_drop, ← List.map_reverse,
                              defaultLocs_ofScalar, ← List.map_append, List.map_toArray,
                              CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, LabelKindSimd.ofScalar,
                              ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent,
                              WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | drop =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons _ _ =>
                  simp [updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                        ExecStateSimd.ofScalar, liftStepOutcome, WasmSimdCostVec.ofScalar,
                        WasmSimdCostVec.add, WasmCostVec.add]
              | select =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i64 _ => rfl
                  | i32 c =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 r2 =>
                      cases r2 with
                      | nil => rfl
                      | cons v3 vs =>
                        by_cases hc : (c != 0#32) = true <;>
                          simp [hc, updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar,
                                LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar, liftStepOutcome,
                                ValSimd.ofScalar, WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | local_get idx =>
                simp only [embedScalarInstr, Array.getElem?_map]
                cases cfLocals[idx]? with
                | none => rfl
                | some _ =>
                  simp [updateTopLabelSimd, updateTopLabel, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                        ExecStateSimd.ofScalar, liftStepOutcome, WasmSimdCostVec.ofScalar,
                        WasmSimdCostVec.add, WasmCostVec.add]
              | local_set idx =>
                simp only [embedScalarInstr, Array.size_map]
                cases lfVals with
                | nil => rfl
                | cons v vs =>
                  by_cases hlt : idx < cfLocals.size
                  · simp [hlt, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                          ExecStateSimd.ofScalar, liftStepOutcome, WasmSimdCostVec.ofScalar,
                          WasmSimdCostVec.add, WasmCostVec.add]
                  · simp [hlt, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent]
              | local_tee idx =>
                simp only [embedScalarInstr, Array.size_map]
                cases lfVals with
                | nil => rfl
                | cons v vs =>
                  by_cases hlt : idx < cfLocals.size
                  · simp [hlt, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                          ExecStateSimd.ofScalar, liftStepOutcome, WasmSimdCostVec.ofScalar,
                          WasmSimdCostVec.add, WasmCostVec.add]
                  · simp [hlt, stepWithTrapSimd, stepWithTrap, liftStepOutcome, liftObsEvent]
              | i32_load ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 4
                  (fun raw => .i32 (BitVec.ofNat 32 raw))
              | i64_load ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 8
                  (fun raw => .i64 (BitVec.ofNat 64 raw))
              | i32_load8_s ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 1
                  (fun raw => .i32 (BitVec.signExtend 32 (BitVec.ofNat 8 raw)))
              | i32_load8_u ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 1
                  (fun raw => .i32 (BitVec.ofNat 32 raw))
              | i32_load16_s ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 2
                  (fun raw => .i32 (BitVec.signExtend 32 (BitVec.ofNat 16 raw)))
              | i32_load16_u ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 2
                  (fun raw => .i32 (BitVec.ofNat 32 raw))
              | i64_load8_s ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 1
                  (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 8 raw)))
              | i64_load8_u ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 1
                  (fun raw => .i64 (BitVec.ofNat 64 raw))
              | i64_load16_s ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 2
                  (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 16 raw)))
              | i64_load16_u ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 2
                  (fun raw => .i64 (BitVec.ofNat 64 raw))
              | i64_load32_s ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 4
                  (fun raw => .i64 (BitVec.signExtend 64 (BitVec.ofNat 32 raw)))
              | i64_load32_u ma =>
                simp only [embedScalarInstr]
                exact execLoadSimd_ofScalar mem cost cf lf restLabels callers restInstrs ma 4
                  (fun raw => .i64 (BitVec.ofNat 64 raw))
              | i32_store _ | i32_store8 _ | i32_store16 _ =>
                simp only [embedScalarInstr]
                exact execStore32Simd_ofScalar mem cost cf lf restLabels callers restInstrs _ _
              | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
                simp only [embedScalarInstr]
                exact execStore64Simd_ofScalar mem cost cf lf restLabels callers restInstrs _ _
              | i32_eqz | i64_eqz | i32_clz | i32_ctz | i32_popcnt | i64_clz | i64_ctz | i64_popcnt
              | i32_wrap_i64 | i64_extend_i32_s | i64_extend_i32_u
              | i32_extend8_s | i32_extend16_s | i64_extend8_s | i64_extend16_s | i64_extend32_s =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v vs =>
                  cases v <;>
                    simp [ValSimd.ofScalar, boolToI32Simd, boolToI32, updateTopLabelSimd, updateTopLabel,
                          stepWithTrapSimd, stepWithTrap, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                          ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent,
                          WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
              | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
              | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
              | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
              | i32_add | i32_sub | i32_mul | i32_and | i32_or | i32_xor
              | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
              | i64_add | i64_sub | i64_mul | i64_and | i64_or | i64_xor
              | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 <;> (cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 <;>
                        simp [ValSimd.ofScalar, boolToI32Simd, boolToI32, updateTopLabelSimd, updateTopLabel,
                              stepWithTrapSimd, stepWithTrap, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
                              ExecStateSimd.ofScalar, liftStepOutcome, liftObsEvent,
                              WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add])
              | i32_div_s =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i64 _ => rfl
                  | i32 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i64 _ => rfl
                      | i32 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmDivS32 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i32_div_u =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i64 _ => rfl
                  | i32 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i64 _ => rfl
                      | i32 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmDivU32 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i32_rem_s =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i64 _ => rfl
                  | i32 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i64 _ => rfl
                      | i32 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmRemS32 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i32_rem_u =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i64 _ => rfl
                  | i32 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i64 _ => rfl
                      | i32 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmRemU32 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i64_div_s =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i32 _ => rfl
                  | i64 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i32 _ => rfl
                      | i64 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmDivS64 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i64_div_u =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i32 _ => rfl
                  | i64 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i32 _ => rfl
                      | i64 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmDivU64 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i64_rem_s =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i32 _ => rfl
                  | i64 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i32 _ => rfl
                      | i64 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmRemS64 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]
              | i64_rem_u =>
                simp only [embedScalarInstr]
                cases lfVals with
                | nil => rfl
                | cons v1 r1 =>
                  cases v1 with
                  | i32 _ => rfl
                  | i64 b =>
                    cases r1 with
                    | nil => rfl
                    | cons v2 vs =>
                      cases v2 with
                      | i32 _ => rfl
                      | i64 a =>
                        simp only [List.map_cons, ValSimd.ofScalar]
                        cases wasmRemU64 a b <;>
                          simp [updateTopLabelSimd, updateTopLabel, stepWithTrapSimd, stepWithTrap,
                                CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar, ExecStateSimd.ofScalar,
                                liftStepOutcome, liftObsEvent, ValSimd.ofScalar,
                                WasmSimdCostVec.ofScalar, WasmSimdCostVec.add, WasmCostVec.add]

private theorem runSimdObsAux_embedScalar (m : WasmModule) (fuel : Nat) (st : ExecState)
    (revObs : List WasmObsEvent) :
    runSimdObsAux (embedScalar m) fuel (ExecStateSimd.ofScalar st) (revObs.map liftObsEvent) =
      liftExecOutcomeObs (runWasmObsAux m fuel st revObs) := by
  induction fuel generalizing st revObs with
  | zero =>
    simp [runSimdObsAux, runWasmObsAux, liftExecOutcomeObs, ExecStateSimd.ofScalar, List.map_reverse]
  | succ fuel' ih =>
    unfold runSimdObsAux runWasmObsAux
    rw [stepSimdObs_embedScalar m st]
    cases stepWasmObs m st with
    | cont st' evs =>
      simp only [liftStepOutcome, ← List.map_reverse, ← List.map_append]
      exact ih st' (evs.reverse ++ revObs)
    | halt vals mem cost evs =>
      simp [liftStepOutcome, liftExecOutcomeObs, List.map_reverse, List.map_append]
    | trap kind mem cost evs =>
      simp [liftStepOutcome, liftExecOutcomeObs, List.map_reverse, List.map_append]

private theorem list_map_ofScalar_beq (a b : List ValType) :
    (a.map ValTypeSimd.ofScalar == b.map ValTypeSimd.ofScalar) = (a == b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons]
      change (ValTypeSimd.ofScalar x == ValTypeSimd.ofScalar y &&
              (xs.map ValTypeSimd.ofScalar == ys.map ValTypeSimd.ofScalar)) =
             (x == y && (xs == ys))
      have hxy : (ValTypeSimd.ofScalar x == ValTypeSimd.ofScalar y) = (x == y) := by
        cases x <;> cases y <;> rfl
      rw [hxy, ih ys]

private theorem initExecStateSimd_embedScalar (m : WasmModule) (fidx : Nat) (args : List Val)
    (initMem : WasmMem) :
    initExecStateSimd (embedScalar m) fidx args initMem =
      (initExecState m fidx args initMem).map ExecStateSimd.ofScalar := by
  unfold initExecStateSimd initExecState
  rw [funcTypeOfSimd?_embedScalar]
  simp only [embedScalar, List.getElem?_map]
  cases funcTypeOf? m fidx with
  | none => rfl
  | some fty =>
    cases m.codes[fidx]? with
    | none => rfl
    | some fb =>
      simp only [Option.map_some]
      rw [FuncTypeSimd_ofScalar_isHostAbiScalar]
      simp only [Bool.true_and, FuncTypeSimd.ofScalar, embedScalarFuncBody]
      have hmap : args.map (fun v => ValTypeSimd.ofScalar v.typeOf) =
          (args.map Val.typeOf).map ValTypeSimd.ofScalar := by
        rw [List.map_map]; rfl
      rw [hmap, list_map_ofScalar_beq]
      by_cases hty : (args.map Val.typeOf == fty.params) = true
      · simp [hty, ExecStateSimd.ofScalar, CallFrameSimd.ofScalar, LabelFrameSimd.ofScalar,
              LabelKindSimd.ofScalar, defaultLocs_ofScalar, ← List.map_append, List.map_toArray,
              WasmSimdCostVec.ofScalar, WasmSimdCostVec.zero, WasmCostVec.zero]
      · simp [hty]

theorem execSimdModuleObs_embedScalar (m : WasmModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) :
    execSimdModuleObs (embedScalar m) exportName args initMem fuel =
      liftExecOutcomeObs (execModuleObs m exportName args initMem fuel) := by
  unfold execSimdModuleObs execModuleObs findExportedFuncSimd findExportedFunc
  dsimp only [embedScalar]
  cases m.exports.find? (fun e => e.name == exportName) with
  | none => rfl
  | some e =>
    cases e with
    | mk ename desc =>
      cases desc with
      | mem _ => rfl
      | func fidx =>
        dsimp only
        have hinit := initExecStateSimd_embedScalar m fidx args initMem
        dsimp only [embedScalar] at hinit
        rw [hinit]
        cases initExecState m fidx args initMem with
        | none => rfl
        | some st0 =>
          dsimp only [Option.map_some, runSimdObs, runWasmObs]
          exact runSimdObsAux_embedScalar m fuel st0 []

theorem execSimdModule_embedScalar (m : WasmModule) (exportName : String) (args : List Val)
    (initMem : WasmMem) (fuel : Nat) :
    execSimdModule (embedScalar m) exportName args initMem fuel =
      liftExecOutcome (execModule m exportName args initMem fuel) := by
  unfold execSimdModule execModule
  rw [execSimdModuleObs_embedScalar]
  cases execModuleObs m exportName args initMem fuel <;> rfl

/-- Master Conservative Extension Theorem (`conservative_scalar_embed`):
    Every scalar `wasm_int` module embeds into `wasm_simd128` with:
    1. Byte-for-byte identical binary encoding;
    2. Canonical decode round-trip from its scalar bytes;
    3. Validation acceptance preserved (including scalar host-ABI compliance);
    4. Identical observed AND erased execution semantics (values, memory, traps, costs, observations). -/
theorem conservative_scalar_embed (m : WasmModule) :
    encodeSimdModule (embedScalar m) = encodeModule m ∧
    (m.Encodable → decodeSimdModule (encodeModule m) = .ok (embedScalar m)) ∧
    (∀ vm, validateModule m = .ok vm →
      validateSimdModule (embedScalar m) = .ok { mod := embedScalar m }) ∧
    (∀ exportName args initMem fuel,
      execSimdModuleObs (embedScalar m) exportName args initMem fuel =
        liftExecOutcomeObs (execModuleObs m exportName args initMem fuel) ∧
      execSimdModule (embedScalar m) exportName args initMem fuel =
        liftExecOutcome (execModule m exportName args initMem fuel)) :=
  ⟨ encodeSimdModule_embedScalar m
  , decodeSimdModule_of_scalar m
  , validateSimdModule_embedScalar m
  , fun exportName args initMem fuel =>
      ⟨ execSimdModuleObs_embedScalar m exportName args initMem fuel
      , execSimdModule_embedScalar m exportName args initMem fuel ⟩
  ⟩

end WrelaTargets.Isa.WasmSimd
