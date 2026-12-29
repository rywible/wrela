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

/-- Pure parameter types supported by the private-ABI sequence framing codec. -/
def isWasmSeqPureParamType : CanonType → Bool
  | .seq elem _ _ => isWasmSeqElemType elem
  | other         => isWasmScalarType other

/-- Pure return types supported by the private-ABI sequence framing codec. -/
def isWasmSeqPureRetType : CanonType → Bool
  | .seq elem _ _ => isWasmSeqElemType elem
  | other         => isWasmScalarType other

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
  | .bool, .bool b =>
    some (encodeU64LE (if b then 1#64 else 0#64))
  | .unit, .unit =>
    some (encodeU64LE 0#64)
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
      (∀ kv ∈ dep.extraConstraints, SatisfiesWasmExtraConstraint dep contract (some rawBytes) kv) ∧
      match beh with
      | .pure p =>
        (∀ param ∈ p.params, isWasmSeqPureParamType param.ty = true) ∧
        isWasmSeqPureRetType p.retTy = true ∧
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

/-- Fail-closed: `WithinBudgetWasmSeqCanon` strictly rejects non-`wasm_int` targets. -/
theorem withinBudgetWasmSeqCanon_rejects_wrong_target
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hNe : dep.target ≠ "wasm_int") :
    ¬ WithinBudgetWasmSeqCanon beh dep contract bound minN maxN :=
  fun h => hNe h.2.1

end WrelaTargets.Isa.WasmSeqTarget
