/-
  WrelaTargets.Isa.WasmSeqTarget: Tier 0B Scalar `wasm_int` Private-ABI Sequence Codec
  and Canonical Obligation Bridge (`TotalCorrectWasmSeqCanon`, `WithinBudgetWasmSeqCanon`).

  CRITICAL TARGET-ISOLATION DESIGN:
  - Imports ONLY `WrelaCore.Core.Canonical`, `WrelaTargets.Isa.Wasm`, and
    `WrelaTargets.Isa.WasmTarget` — NEVER imports `WrelaTargets.Isa.WasmSimd`!
  - Therefore any edit to `WasmSimd.lean` or `WasmSimdTarget.lean` triggers ZERO
    rebuilds of `WasmSeqTarget.lean` and leaves every scalar `wasm_int` receipt's
    `target_cone_id` 100% invariant.
  - Shares the exact packed little-endian sequence wire encoding with
    `WrelaTargets.Isa.WasmSimdTarget` so scalar (`wasm_int`) and vector
    (`wasm_simd128`) binaries prove against the IDENTICAL `CanonBehavior` and
    share the EXACT same `BehaviorId`.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
      ZERO `implemented_by`, ZERO `Float`.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget

namespace WrelaTargets.Isa.WasmSeqTarget

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract

/-! ## 1. Packed Little-Endian Sequence Wire Codecs -/

/-- Encode an unsigned 16-bit integer in canonical little-endian byte order (2 bytes). -/
def encodeU16LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256)
  , UInt8.ofNat ((v / 256) % 256) ]

/-- Decode 2 little-endian bytes into a `Nat < 65536`. -/
def decodeU16LE : List UInt8 → Except AbiErr (Nat × List UInt8)
  | b0 :: b1 :: rest => .ok (b0.toNat + b1.toNat * 256, rest)
  | _ => .error .truncated

private theorem uint8_ofNat_mod256_toNat (k : Nat) :
    (UInt8.ofNat (k % 256)).toNat = k % 256 := by
  have h : k % 256 < 256 := Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt h]

theorem encodeU16LE_length (v : Nat) : (encodeU16LE v).length = 2 := rfl

theorem decodeU16LE_encodeU16LE (v : Nat) (hv : v < 65536) (rest : List UInt8) :
    decodeU16LE (encodeU16LE v ++ rest) = .ok (v, rest) := by
  unfold encodeU16LE decodeU16LE
  simp only [List.cons_append, List.nil_append, uint8_ofNat_mod256_toNat]
  have hrec : v % 256 + v / 256 % 256 * 256 = v := by omega
  rw [hrec]

/-- Element types permitted inside packed private-ABI `Seq<T>` wire buffers. -/
def isWasmSeqElemType : CanonType → Bool
  | .u8        => true
  | .bitVec 16 => true
  | .bitVec 32 => true
  | .u64       => true
  | .bitVec 64 => true
  | _          => false

/-- Pure parameter types supported by the private-ABI sequence framing codec.
    Strictly matches `isWasmSeqElemType` for both scalar parameters and `Seq` element types
    (rejecting `.i64`, `.bool`, `.unit`, and `.bitVec w` for `w ∉ {16, 32, 64}`). -/
def isWasmSeqPureParamType : CanonType → Bool
  | .seq elem _ _ => isWasmSeqElemType elem
  | other         => isWasmSeqElemType other

/-- Pure return types supported by the private-ABI sequence framing codec.
    Strictly matches `isWasmSeqElemType` for both scalar returns and `Seq` element types. -/
def isWasmSeqPureRetType : CanonType → Bool
  | .seq elem _ _ => isWasmSeqElemType elem
  | other         => isWasmSeqElemType other

/-- Packed byte width of a supported private-ABI element type (`0` for unsupported types). -/
def wasmSeqElemByteWidth : CanonType → Nat
  | .u8        => 1
  | .bitVec 16 => 2
  | .bitVec 32 => 4
  | .u64       => 8
  | .bitVec 64 => 8
  | _          => 0

/-- Decidable well-formedness of a private-ABI parameter or return type:
    scalars must satisfy `isWasmSeqElemType`, and sequences must have a valid element
    type with `minLen ≤ maxLen` and `maxLen < 2 ^ 32`. -/
def wasmSeqTypeValid : CanonType → Bool
  | .seq elem mn mx =>
    isWasmSeqElemType elem && decide (mn ≤ mx) && decide (mx < 2 ^ 32)
  | other => isWasmSeqElemType other

/-- Worst-case encoded wire byte length of a single parameter or return value. -/
def wasmSeqMaxEncodedBytes : CanonType → Nat
  | .seq elem _ mx => 4 + mx * wasmSeqElemByteWidth elem
  | other          => wasmSeqElemByteWidth other

/-- Worst-case encoded wire byte length of a full parameter list. -/
def wasmSeqParamsMaxBytes : List CanonParam → Nat
  | []      => 0
  | p :: ps => wasmSeqMaxEncodedBytes p.ty + wasmSeqParamsMaxBytes ps

/-- Required `(minN, maxN)` problem-size envelope for a `CanonBehavior` (matching
    Tier 0A `CanonBehavior.required_size_range()` and `wasmPureInputSize`). -/
def wasmSeqRequiredSizeRange : CanonBehavior → Nat × Nat
  | .pure p =>
    let rec go (hasSeq : Bool) (lo hi : Nat) : List CanonParam → Nat × Nat
      | [] => if hasSeq then (lo, hi) else (1, 1)
      | pm :: rest =>
        match pm.ty with
        | .seq _ mn mx =>
          if hasSeq then go true (max lo mn) (max hi mx) rest
          else go true mn mx rest
        | _ => go hasSeq lo hi rest
    go false 0 0 p.params
  | .transition t => (t.states.length, t.states.length)
  | .birel _      => (1, 1)
  | .compose _    => (1, 1)

/-- Encode a single typed element value into packed little-endian bytes. -/
def encodeWasmElemVal (ty : CanonType) (v : CanonVal) : Option (List UInt8) :=
  match ty, v with
  | .u8, .u64 n =>
    if n < 256 then some [UInt8.ofNat n] else none
  | .bitVec 16, .u64 n =>
    if n < 65536 then some (encodeU16LE n) else none
  | .bitVec 32, .u64 n =>
    if n < 2 ^ 32 then some (encodeU32LE (BitVec.ofNat 32 n)) else none
  | .u64, .u64 n =>
    if n < 2 ^ 64 then some (encodeU64LE (BitVec.ofNat 64 n)) else none
  | .bitVec 64, .u64 n =>
    if n < 2 ^ 64 then some (encodeU64LE (BitVec.ofNat 64 n)) else none
  | _, _ => none

/-- Encode a list of typed elements into contiguous packed little-endian bytes. -/
def encodeWasmElemList (elemTy : CanonType) : List CanonVal → Option (List UInt8)
  | [] => some []
  | x :: xs => do
    let bx ← encodeWasmElemVal elemTy x
    let rest ← encodeWasmElemList elemTy xs
    return bx ++ rest

/-- Encode a single parameter value (scalar or length-prefixed packed sequence):
    - Scalar (`U8`, `BitVec<16>`, `BitVec<32>`, `U64`, `BitVec<64>`): exact packed width.
    - `Seq<elemTy>[minLen..maxLen]`: `[len : u32_le] ++ packed_elems`. -/
def encodeWasmParamVal (ty : CanonType) (v : CanonVal) : Option (List UInt8) :=
  match ty, v with
  | .seq elemTy mn mx, .seq xs =>
    if mn ≤ xs.length && xs.length ≤ mx && xs.length < 2 ^ 32 then do
      let payload ← encodeWasmElemList elemTy xs
      return encodeU32LE (BitVec.ofNat 32 xs.length) ++ payload
    else
      none
  | other, val => encodeWasmElemVal other val

/-- Encode a full argument list matching `params` into contiguous private-ABI `inputRegion` bytes. -/
def encodeWasmPureArgs : List CanonParam → List CanonVal → Option (List UInt8)
  | [], [] => some []
  | p :: ps, v :: vs => do
    let bv ← encodeWasmParamVal p.ty v
    let rest ← encodeWasmPureArgs ps vs
    return bv ++ rest
  | _, _ => none

/-- Decode `k` packed elements of type `elemTy` from `bs`, failing closed on truncation
    or trailing bytes. -/
def decodeWasmElemList (elemTy : CanonType) : Nat → List UInt8 → Option (List CanonVal)
  | 0, [] => some []
  | k + 1, bs =>
    match elemTy with
    | .u8 =>
      match bs with
      | b :: rest => (decodeWasmElemList .u8 k rest).map (fun tl => .u64 b.toNat :: tl)
      | [] => none
    | .bitVec 16 =>
      match decodeU16LE bs with
      | .ok (n, rest) => (decodeWasmElemList (.bitVec 16) k rest).map (fun tl => .u64 n :: tl)
      | .error _ => none
    | .bitVec 32 =>
      match decodeU32LE bs with
      | .ok (w, rest) => (decodeWasmElemList (.bitVec 32) k rest).map (fun tl => .u64 w.toNat :: tl)
      | .error _ => none
    | .u64 | .bitVec 64 =>
      match decodeU64LE bs with
      | .ok (w, rest) => (decodeWasmElemList elemTy k rest).map (fun tl => .u64 w.toNat :: tl)
      | .error _ => none
    | _ => none
  | _, _ => none

/-- Decode a return value of type `retTy` from exact `outputRegion` bytes (zero trailing bytes). -/
def decodeWasmRetVal (retTy : CanonType) (bs : List UInt8) : Option CanonVal :=
  match retTy with
  | .u64 | .bitVec 64 =>
    match decodeU64LE bs with
    | .ok (w, []) => some (.u64 w.toNat)
    | _ => none
  | .bitVec 32 =>
    match decodeU32LE bs with
    | .ok (w, []) => some (.u64 w.toNat)
    | _ => none
  | .bitVec 16 =>
    match decodeU16LE bs with
    | .ok (n, []) => some (.u64 n)
    | _ => none
  | .u8 =>
    match bs with
    | [b] => some (.u64 b.toNat)
    | _ => none
  | .seq elemTy mn mx =>
    match decodeU32LE bs with
    | .ok (lenBv, rest) =>
      let n := lenBv.toNat
      if mn ≤ n && n ≤ mx then
        (decodeWasmElemList elemTy n rest).map CanonVal.seq
      else
        none
    | .error _ => none
  | _ => none

/-- Decode a canonical `Outcome` for a sequence-or-scalar pure return type from `handle_frame`'s
    return code and `outputRegion` slice. -/
def decodeWasmSeqOutcome (retTy : CanonType) (retVal : BitVec 32) (outBytes : List UInt8) :
    Option (Outcome CanonVal CanonVal) :=
  if retVal.toInt < 0 then
    some (.reject (wordToCanonVal (BitVec.ofNat 64 retVal.toNat)))
  else
    (decodeWasmRetVal retTy outBytes).map Outcome.ok

/-- Representative problem size `n` for a pure call (maximum length among `.seq` arguments,
    or `1` when all parameters are scalar — matching `CanonBehavior.required_size_range()`). -/
def wasmPureInputSize (params : List CanonParam) (argVals : List CanonVal) : Nat :=
  let rec go (hasSeq : Bool) (curMax : Nat) : List CanonParam → List CanonVal → Nat
    | p :: ps, v :: vs =>
      match p.ty, v with
      | .seq _ _ _, .seq xs =>
        go true (if hasSeq then max curMax xs.length else xs.length) ps vs
      | _, _ => go hasSeq curMax ps vs
    | _, _ => if hasSeq then curMax else 1
  go false 1 params argVals

/-! ## 2. Packed Element Codec Lemmas -/

theorem decodeWasmElemList_u8_exact (bs : List UInt8) :
    decodeWasmElemList .u8 bs.length bs = some (bs.map (fun b => CanonVal.u64 b.toNat)) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, decodeWasmElemList, ih, Option.map_some, List.map_cons]

theorem encodeWasmElemList_u16_length (xs : List CanonVal) (bs : List UInt8)
    (h : encodeWasmElemList (.bitVec 16) xs = some bs) :
    bs.length = 2 * xs.length := by
  induction xs generalizing bs with
  | nil =>
    simp [encodeWasmElemList] at h
    subst h; rfl
  | cons x rest ih =>
    unfold encodeWasmElemList at h
    cases hx : encodeWasmElemVal (.bitVec 16) x with
    | none => simp [hx] at h
    | some bx =>
      simp only [hx, bind, Option.bind] at h
      cases hrest : encodeWasmElemList (.bitVec 16) rest with
      | none => simp [hrest] at h
      | some br =>
        simp only [hrest, pure, Option.some.injEq] at h
        subst h
        have hbxLen : bx.length = 2 := by
          cases x with
          | u64 n =>
            simp only [encodeWasmElemVal] at hx
            by_cases hn : n < 65536
            · simp only [hn, ↓reduceIte, Option.some.injEq] at hx
              subst hx; rfl
            · simp [hn] at hx
          | _ => simp [encodeWasmElemVal] at hx
        have hbrLen := ih br hrest
        simp only [List.length_append, List.length_cons, hbxLen, hbrLen]
        omega

theorem encodeWasmElemList_u32_length (xs : List CanonVal) (bs : List UInt8)
    (h : encodeWasmElemList (.bitVec 32) xs = some bs) :
    bs.length = 4 * xs.length := by
  induction xs generalizing bs with
  | nil =>
    simp [encodeWasmElemList] at h
    subst h; rfl
  | cons x rest ih =>
    unfold encodeWasmElemList at h
    cases hx : encodeWasmElemVal (.bitVec 32) x with
    | none => simp [hx] at h
    | some bx =>
      simp only [hx, bind, Option.bind] at h
      cases hrest : encodeWasmElemList (.bitVec 32) rest with
      | none => simp [hrest] at h
      | some br =>
        simp only [hrest, pure, Option.some.injEq] at h
        subst h
        have hbxLen : bx.length = 4 := by
          cases x with
          | u64 n =>
            simp only [encodeWasmElemVal] at hx
            by_cases hn : n < 2 ^ 32
            · simp only [hn, ↓reduceIte, Option.some.injEq] at hx
              subst hx; rfl
            · simp [hn] at hx
          | _ => simp [encodeWasmElemVal] at hx
        have hbrLen := ih br hrest
        simp only [List.length_append, List.length_cons, hbxLen, hbrLen]
        omega

/-- A `CanonVal` is a valid element value of supported private-ABI element type `ty`. -/
def WasmSeqElemValTyped : CanonType → CanonVal → Prop
  | .u8,        .u64 n => n < 256
  | .bitVec 16, .u64 n => n < 65536
  | .bitVec 32, .u64 n => n < 2 ^ 32
  | .u64,       .u64 n => n < 2 ^ 64
  | .bitVec 64, .u64 n => n < 2 ^ 64
  | _,          _      => False

/-- A `CanonVal` is a valid parameter or return value of private-ABI type `ty`. -/
def WasmSeqValTyped : CanonType → CanonVal → Prop
  | .seq elem mn mx, .seq xs =>
    mn ≤ xs.length ∧ xs.length ≤ mx ∧ ∀ x ∈ xs, WasmSeqElemValTyped elem x
  | other, v => WasmSeqElemValTyped other v

/-- Positional well-typedness of `argVals` against `params`. -/
def WasmSeqArgsTyped : List CanonParam → List CanonVal → Prop
  | [],      []      => True
  | p :: ps, v :: vs => WasmSeqValTyped p.ty v ∧ WasmSeqArgsTyped ps vs
  | _,       _       => False

theorem wasmSeqParamsMaxBytes_ge_of_mem {params : List CanonParam} {pm : CanonParam}
    (hMem : pm ∈ params) :
    wasmSeqMaxEncodedBytes pm.ty ≤ wasmSeqParamsMaxBytes params := by
  induction params with
  | nil => cases hMem
  | cons p ps ih =>
    simp only [wasmSeqParamsMaxBytes]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · omega
    · have hT := ih hTail; omega

theorem encodeWasmElemVal_complete (ty : CanonType) (v : CanonVal)
    (ht : isWasmSeqElemType ty = true) (hv : WasmSeqElemValTyped ty v) :
    ∃ bs, encodeWasmElemVal ty v = some bs ∧ bs.length = wasmSeqElemByteWidth ty := by
  cases ty with
  | u8 =>
    cases v with
    | u64 n =>
      dsimp only [WasmSeqElemValTyped] at hv
      exact ⟨[UInt8.ofNat n], by simp [encodeWasmElemVal, hv], rfl⟩
    | _ => simp [WasmSeqElemValTyped] at hv
  | u64 =>
    cases v with
    | u64 n =>
      dsimp only [WasmSeqElemValTyped] at hv
      exact ⟨encodeU64LE (BitVec.ofNat 64 n), by simp [encodeWasmElemVal, hv], encodeU64LE_length _⟩
    | _ => simp [WasmSeqElemValTyped] at hv
  | bitVec w =>
    by_cases h16 : w = 16
    · subst h16
      cases v with
      | u64 n =>
        simp only [WasmSeqElemValTyped] at hv
        exact ⟨encodeU16LE n, by simp [encodeWasmElemVal, hv], encodeU16LE_length n⟩
      | _ => simp [WasmSeqElemValTyped] at hv
    · by_cases h32 : w = 32
      · subst h32
        cases v with
        | u64 n =>
          simp only [WasmSeqElemValTyped] at hv
          exact ⟨encodeU32LE (BitVec.ofNat 32 n), by simp [encodeWasmElemVal, hv], encodeU32LE_length _⟩
        | _ => simp [WasmSeqElemValTyped] at hv
      · by_cases h64 : w = 64
        · subst h64
          cases v with
          | u64 n =>
            simp only [WasmSeqElemValTyped] at hv
            exact ⟨encodeU64LE (BitVec.ofNat 64 n), by simp [encodeWasmElemVal, hv], encodeU64LE_length _⟩
          | _ => simp [WasmSeqElemValTyped] at hv
        · simp [isWasmSeqElemType, h16, h32, h64] at ht
  | _ => simp [isWasmSeqElemType] at ht

theorem encodeWasmElemList_complete (elemTy : CanonType) (xs : List CanonVal)
    (ht : isWasmSeqElemType elemTy = true)
    (hxs : ∀ x ∈ xs, WasmSeqElemValTyped elemTy x) :
    ∃ bs, encodeWasmElemList elemTy xs = some bs ∧
          bs.length = xs.length * wasmSeqElemByteWidth elemTy := by
  induction xs with
  | nil =>
    exact ⟨[], rfl, by simp⟩
  | cons x rest ih =>
    have hx : WasmSeqElemValTyped elemTy x := hxs x (List.mem_cons_self ..)
    have hr : ∀ y ∈ rest, WasmSeqElemValTyped elemTy y :=
      fun y hy => hxs y (List.mem_cons_of_mem x hy)
    obtain ⟨bx, hbx, hbxLen⟩ := encodeWasmElemVal_complete elemTy x ht hx
    obtain ⟨br, hbr, hbrLen⟩ := ih hr
    refine ⟨bx ++ br, ?_, ?_⟩
    · simp [encodeWasmElemList, hbx, hbr]
    · simp only [List.length_append, List.length_cons, hbxLen, hbrLen, Nat.succ_mul]
      omega

theorem encodeWasmParamVal_complete (ty : CanonType) (v : CanonVal)
    (ht : wasmSeqTypeValid ty = true) (hv : WasmSeqValTyped ty v) :
    ∃ bs, encodeWasmParamVal ty v = some bs ∧ bs.length ≤ wasmSeqMaxEncodedBytes ty := by
  cases ty with
  | seq elem mn mx =>
    cases v with
    | seq xs =>
      simp only [wasmSeqTypeValid, Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ⟨⟨hElem, hMnMx⟩, hMxLt⟩
      rcases hv with ⟨hLo, hHi, hXs⟩
      have hLenLt : xs.length < 2 ^ 32 := by omega
      obtain ⟨payload, hPay, hPayLen⟩ := encodeWasmElemList_complete elem xs hElem hXs
      refine ⟨encodeU32LE (BitVec.ofNat 32 xs.length) ++ payload, ?_, ?_⟩
      · simp [encodeWasmParamVal, hLo, hHi, hLenLt, hPay]
      · simp only [wasmSeqMaxEncodedBytes, List.length_append, encodeU32LE_length, hPayLen]
        have hMul : xs.length * wasmSeqElemByteWidth elem ≤ mx * wasmSeqElemByteWidth elem :=
          Nat.mul_le_mul_right _ hHi
        omega
    | _ => simp [WasmSeqValTyped, WasmSeqElemValTyped] at hv
  | unit | bool | u8 | u64 | i64 | int | rat | bitVec _ | map _ _ _ | result _ _ | option _ | named _ | linear _ | secret _ =>
    dsimp only [wasmSeqTypeValid] at ht
    dsimp only [WasmSeqValTyped] at hv
    obtain ⟨bs, hEnc, hLen⟩ := encodeWasmElemVal_complete _ v ht hv
    exact ⟨bs, hEnc, by simp [wasmSeqMaxEncodedBytes, hLen]⟩

/-- **Codec Completeness & Capacity Theorem (`encodeWasmPureArgs_complete`)**:
    For ANY well-typed argument list `argVals` matching `params` where every parameter
    type satisfies `wasmSeqTypeValid`, `encodeWasmPureArgs params argVals` ALWAYS succeeds
    and produces a wire buffer whose length is bounded by `wasmSeqParamsMaxBytes params`.
    Combined with the mandatory conjunct `wasmSeqParamsMaxBytes p.params ≤ contract.layout.inputRegion.len`,
    this mathematically eliminates `hEnc` / `hFit` vacuity in `TotalCorrectWasmSeqCanon`
    and `TotalCorrectWasmSimdCanon`. -/
theorem encodeWasmPureArgs_complete (params : List CanonParam) (argVals : List CanonVal)
    (hValid : ∀ param ∈ params, wasmSeqTypeValid param.ty = true)
    (hTyped : WasmSeqArgsTyped params argVals) :
    ∃ inputBytes,
      encodeWasmPureArgs params argVals = some inputBytes ∧
      inputBytes.length ≤ wasmSeqParamsMaxBytes params := by
  induction params generalizing argVals with
  | nil =>
    cases argVals with
    | nil => exact ⟨[], rfl, Nat.le_refl 0⟩
    | cons _ _ => simp [WasmSeqArgsTyped] at hTyped
  | cons p ps ih =>
    cases argVals with
    | nil => simp [WasmSeqArgsTyped] at hTyped
    | cons v vs =>
      rcases hTyped with ⟨hv, hvs⟩
      have hpValid : wasmSeqTypeValid p.ty = true := hValid p (List.mem_cons_self ..)
      have hpsValid : ∀ q ∈ ps, wasmSeqTypeValid q.ty = true :=
        fun q hq => hValid q (List.mem_cons_of_mem p hq)
      obtain ⟨bv, hbv, hbvLen⟩ := encodeWasmParamVal_complete p.ty v hpValid hv
      obtain ⟨rest, hrest, hrestLen⟩ := ih vs hpsValid hvs
      refine ⟨bv ++ rest, ?_, ?_⟩
      · simp [encodeWasmPureArgs, hbv, hrest]
      · simp only [wasmSeqParamsMaxBytes, List.length_append]
        omega

theorem encodeWasmPureArgs_fits_layout (params : List CanonParam) (argVals : List CanonVal)
    (cap : Nat)
    (hValid : ∀ param ∈ params, wasmSeqTypeValid param.ty = true)
    (hCap : wasmSeqParamsMaxBytes params ≤ cap)
    (hTyped : WasmSeqArgsTyped params argVals) :
    ∃ inputBytes,
      encodeWasmPureArgs params argVals = some inputBytes ∧
      inputBytes.length ≤ cap := by
  obtain ⟨bs, hEnc, hLe⟩ := encodeWasmPureArgs_complete params argVals hValid hTyped
  exact ⟨bs, hEnc, Nat.le_trans hLe hCap⟩

/-! ## 3. Canonical Scalar `wasm_int` Sequence Admission Predicates -/

/-- **Canonical Scalar `wasm_int` Total Correctness & Secret-Isolation Obligation for
    Sequence-or-Scalar Pure Specs (`TotalCorrectWasmSeqCanon`)**:
    Strictly validates `rawBytes` via `WasmTarget.validatePrivateApp` (scalar `wasm_int`
    decoder/validator — rejecting ALL `0xFD` SIMD opcodes, floats, imports, shared memory!),
    binds the exact `CanonBehavior` and packed private-ABI sequence framing, proves per-input
    dynamic `wasmCostWithinBound cost bound (wasmPureInputSize p.params argVals)`, and
    enforces UNCONDITIONAL secret-region preservation and two-run secret noninterference. -/
def TotalCorrectWasmSeqCanon
    (beh : CanonBehavior)
    (dep : CanonDeploy)
    (contract : WasmAppContract)
    (rawBytes : List UInt8)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) : Prop :=
  ∃ expD,
    expectedDigest = some expD ∧
    expD.length = 32 ∧
    contract.expectedDigest = some expD ∧
    ∃ vm,
      validatePrivateApp contract rawBytes (some expD) = .ok vm ∧
      contract.entryName = "handle_frame" ∧
      contract.entrySig = .i32PairToI32 ∧
      bound.valid ∧
      minN ≤ maxN ∧
      (let (reqMin, reqMax) := wasmSeqRequiredSizeRange beh; minN ≤ reqMin ∧ reqMax ≤ maxN) ∧
      (∀ kv ∈ dep.extraConstraints, SatisfiesWasmExtraConstraint dep contract (some rawBytes) kv) ∧
      match beh with
      | .pure p =>
        (∀ param ∈ p.params, isWasmSeqPureParamType param.ty = true) ∧
        isWasmSeqPureRetType p.retTy = true ∧
        (∀ param ∈ p.params, wasmSeqTypeValid param.ty = true) ∧
        wasmSeqParamsMaxBytes p.params ≤ contract.layout.inputRegion.len ∧
        wasmSeqTypeValid p.retTy = true ∧
        wasmSeqMaxEncodedBytes p.retTy ≤ contract.layout.outputRegion.len ∧
        (∀ (argVals : List CanonVal) (inputBytes entropyBytes : List UInt8) (initMem : WasmMem),
          encodeWasmPureArgs p.params argVals = some inputBytes →
          inputBytes.length ≤ contract.layout.inputRegion.len →
          initMem.pages = contract.layout.pages →
          initMem.bytes.size = contract.layout.memBytes →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          (toTransitionContract (.pure p)).dom [] (p.name, argVals) →
          let m0 := preparePrivateMem contract.layout initMem [] inputBytes entropyBytes
          ∃ retVal finalMem cost out,
            Wasm.execModule vm.mod contract.entryName
              [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
              m0 contract.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
            finalMem.bytes.size = contract.layout.memBytes ∧
            cost.le contract.costBound ∧
            wasmCostWithinBound cost bound (wasmPureInputSize p.params argVals) ∧
            let (_, outLen, effLen) := unpackFrameRet retVal
            outLen ≤ contract.layout.outputRegion.len ∧
            effLen = 0 ∧
            decodeWasmSeqOutcome p.retTy retVal
              (readBytes finalMem contract.layout.outputRegion.base outLen) = some out ∧
            (toTransitionContract (.pure p)).step [] (p.name, argVals) [] out [] ∧
            readBytes finalMem contract.layout.secretRegion.base contract.layout.secretRegion.len =
              readBytes initMem contract.layout.secretRegion.base contract.layout.secretRegion.len) ∧
        (∀ (argVals : List CanonVal) (inputBytes entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
          encodeWasmPureArgs p.params argVals = some inputBytes →
          inputBytes.length ≤ contract.layout.inputRegion.len →
          mem1.pages = contract.layout.pages → mem1.bytes.size = contract.layout.memBytes →
          mem2.pages = contract.layout.pages → mem2.bytes.size = contract.layout.memBytes →
          MemAgreeOutside contract.layout.secretRegion mem1 mem2 →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          (toTransitionContract (.pure p)).dom [] (p.name, argVals) →
          let m1 := preparePrivateMem contract.layout mem1 [] inputBytes entropyBytes
          let m2 := preparePrivateMem contract.layout mem2 [] inputBytes entropyBytes
          ∀ ret1 f1 c1 ret2 f2 c2,
            Wasm.execModule vm.mod contract.entryName
              [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
              m1 contract.fuelLimit = .ok [.i32 ret1] f1 c1 →
            Wasm.execModule vm.mod contract.entryName
              [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
              m2 contract.fuelLimit = .ok [.i32 ret2] f2 c2 →
            ret1 = ret2 ∧
            let (st1, oLen1, eLen1) := unpackFrameRet ret1
            let (st2, oLen2, eLen2) := unpackFrameRet ret2
            extractPublicReplyMem contract.layout f1 st1 0 oLen1 eLen1 =
              extractPublicReplyMem contract.layout f2 st2 0 oLen2 eLen2)
      | _ => False

/-- **Canonical Scalar `wasm_int` Deployment & Budget Compliance (`WithinBudgetWasmSeqCanon`)**:
    Checks every `CanonDeploy` constraint, verifies `contract.costBound` fits within `bound`
    at `maxN`, and proves `bound.totalSteps n ≤ dep.stepBudget.eval n` for ALL `minN ≤ n ≤ maxN`. -/
def WithinBudgetWasmSeqCanon
    (beh : CanonBehavior)
    (dep : CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) : Prop :=
  dep.checkerVersion = CANON_CHECKER_VERSION ∧
  dep.target = "wasm_int" ∧
  dep.memoryMode = .privateMem ∧
  contract.profile = .wasm_int_private ∧
  contract.layout.Valid ∧
  1 ≤ dep.stepBudget.linDen ∧
  bound.valid ∧
  minN ≤ maxN ∧
  (let (reqMin, reqMax) := wasmSeqRequiredSizeRange beh; minN ≤ reqMin ∧ reqMax ≤ maxN) ∧
  contract.layout.memBytes ≤ dep.maxMemBytes ∧
  dep.maxEffects ≤ CANON_MAX_EFFECTS_PER_STEP ∧
  behaviorFitsMaxEffects beh dep.maxEffects ∧
  wasmCostWithinBound contract.costBound bound maxN ∧
  (∀ n, minN ≤ n → n ≤ maxN →
    bound.totalSteps n ≤ dep.stepBudget.toAxisBound.eval n) ∧
  (∀ kv ∈ dep.extraConstraints, SatisfiesWasmExtraConstraint dep contract none kv)

/-- Fail-closed: `TotalCorrectWasmSeqCanon` strictly rejects `expectedDigest = none`. -/
theorem totalCorrectWasmSeqCanon_rejects_none_digest
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat) :
    ¬ TotalCorrectWasmSeqCanon beh dep contract rawBytes bound minN maxN none := by
  rintro ⟨_, hEq, _⟩
  cases hEq

/-- Fail-closed: `TotalCorrectWasmSeqCanon` strictly rejects any pure spec with an `.i64` parameter. -/
theorem totalCorrectWasmSeqCanon_rejects_i64_param
    (p : CanonPure) (dep : CanonDeploy) (contract : WasmAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) (expectedDigest : Option (List UInt8))
    (hHasI64 : ∃ pm ∈ p.params, pm.ty = .i64) :
    ¬ TotalCorrectWasmSeqCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hParamTy, _⟩
  rcases hHasI64 with ⟨pm, hMem, hTy⟩
  have hOk := hParamTy pm hMem
  rw [hTy] at hOk
  cases hOk

/-- Fail-closed: `TotalCorrectWasmSeqCanon` strictly rejects any pure spec with a `.bitVec 8` parameter. -/
theorem totalCorrectWasmSeqCanon_rejects_bitvec8_param
    (p : CanonPure) (dep : CanonDeploy) (contract : WasmAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) (expectedDigest : Option (List UInt8))
    (hHasBv8 : ∃ pm ∈ p.params, pm.ty = .bitVec 8) :
    ¬ TotalCorrectWasmSeqCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hParamTy, _⟩
  rcases hHasBv8 with ⟨pm, hMem, hTy⟩
  have hOk := hParamTy pm hMem
  rw [hTy] at hOk
  cases hOk

/-- Fail-closed: `TotalCorrectWasmSeqCanon` strictly rejects an oversized `Seq<U64>[200000..200000]`
    parameter whose worst-case wire encoding (`1600004` bytes) exceeds `standardPrivateLayout.inputRegion.len`. -/
theorem totalCorrectWasmSeqCanon_rejects_oversized_seq_param
    (p : CanonPure) (dep : CanonDeploy) (contract : WasmAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) (expectedDigest : Option (List UInt8))
    (hLay : contract.layout = standardPrivateLayout)
    (hHasOver : ∃ pm ∈ p.params, pm.ty = .seq .u64 200000 200000) :
    ¬ TotalCorrectWasmSeqCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCap, _⟩
  rcases hHasOver with ⟨pm, hMem, hTy⟩
  have hGe := wasmSeqParamsMaxBytes_ge_of_mem hMem
  rw [hTy] at hGe
  rw [hLay] at hCap
  have hElem : wasmSeqMaxEncodedBytes (.seq .u64 200000 200000) = 1600004 := rfl
  have hInCap : standardPrivateLayout.inputRegion.len = 1048576 := rfl
  omega

/-- Fail-closed: `WithinBudgetWasmSeqCanon` strictly rejects non-`wasm_int` targets. -/
theorem withinBudgetWasmSeqCanon_rejects_wrong_target
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hNe : dep.target ≠ "wasm_int") :
    ¬ WithinBudgetWasmSeqCanon beh dep contract bound minN maxN :=
  fun h => hNe h.2.1

/-- Fail-closed: `WithinBudgetWasmSeqCanon` strictly rejects a size range `(minN, maxN)` that
    does not cover `wasmSeqRequiredSizeRange beh`. -/
theorem withinBudgetWasmSeqCanon_rejects_narrow_size_range
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hBad : ¬ (minN ≤ (wasmSeqRequiredSizeRange beh).1 ∧ (wasmSeqRequiredSizeRange beh).2 ≤ maxN)) :
    ¬ WithinBudgetWasmSeqCanon beh dep contract bound minN maxN := by
  rintro ⟨_, _, _, _, _, _, _, _, hCov, _⟩
  exact hBad hCov

end WrelaTargets.Isa.WasmSeqTarget
