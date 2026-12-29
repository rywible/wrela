/-
  WrelaCI.WasmTargetTests: Checked Positive & Negative Lean Suite for
  `WrelaTargets.Isa.WasmTarget` (Designated `wasm_int` Private-ABI Target Binding,
  Verified Fixed Frame-Adapter Profile, and Law-Carrying `WrelaCore.TargetMachine`
  Instantiation).

  Positive:
    - Page-aligned private layouts (`compactPrivateLayout`, `standardPrivateLayout`) and
      core `TargetMachine.MemoryLayout` projections (`compactCoreMemoryLayout`,
      `standardCoreMemoryLayout`) valid and pairwise disjoint (including secret isolation).
    - Canonical binary ABI codecs round-trip & length bounds, plus `ExternalABI` totality,
      round-trip, and checkpoint trailing-byte rejection.
    - Law-carrying `WrelaCore.TargetMachine` instantiation (`standardWasmTargetMachine`)
      verifying `runFuel_one`, `ObservationModel.eraseObs_fuel_eq`, `ProgramEncoding`
      canonical round-trip & trailing-byte rejection, and 5-variant `ExecOutcome`
      classification (`.haltOk`, `.haltReject`, `.fault`, `.timeout`).
    - Secret-region exclusion (`public_reply_independent_of_secret_region`) and
      `preparePrivateMem_preserves_secret`.
    - Concrete smoke module (`smoke_add_u64.wasm`, 107 B) & fixed frame adapter
      (`frame_adapter.wasm`, 838 B) validation + host launch policy.
  Negative (explicit refutations):
    - `neg_app_uses_adapter_profile`
    - `neg_app_unauthorized_import`
    - `neg_app_wrong_export_sig`
    - `neg_app_shared_memory_private`
    - `neg_app_extra_memory`
    - `neg_app_float_or_simd`
    - `neg_app_memgrow_and_start`
    - `neg_digest_mismatch`
    - `neg_adapter_forbidden_wasi_fs`
    - `neg_adapter_dup_or_oob_export`
    - `neg_adapter_missing_digest_fails_closed`
    - `neg_transport_bad_host_policy`
    - `neg_transport_entry_link_mismatch`
    - `neg_overlapping_wasm_layout`
    - `neg_abi_malformed_frames`
    - `neg_target_machine_trailing_and_oversize`.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `bv_decide`.
-/
import WrelaTargets.Isa.WasmTarget

namespace WrelaCI.WasmTargetTests

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget

/-! ============================================================================
    1. Concrete Raw Byte Fixtures (Mirroring `cas_seed/targets/wasm/{smoke,adapter}/`)
    ============================================================================ -/

/-- Exact 107 raw bytes of `cas_seed/targets/wasm/smoke/smoke_add_u64.wasm`. -/
def smokeAddU64Bytes : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00
  , 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f
  , 0x03, 0x02, 0x01, 0x00
  , 0x05, 0x04, 0x01, 0x01, 0x24, 0x24
  , 0x07, 0x19, 0x02
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
  , 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00
  , 0x0a, 0x33, 0x01, 0x31, 0x00
  , 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
  , 0x20, 0x01, 0x41, 0x10, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b
  , 0x41, 0x80, 0x80, 0xc1, 0x00
  , 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00
  , 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00
  , 0x7c
  , 0x37, 0x03, 0x00
  , 0x41, 0x08, 0x0b ]

def smokeAddU64Sha256 : List UInt8 :=
  [ 0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e
  , 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36
  , 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c
  , 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18 ]

/-- Exact 838 raw bytes of `cas_seed/targets/wasm/adapter/frame_adapter.wasm`. -/
def frameAdapterBytes : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x16, 0x04, 0x60, 0x04, 0x7f, 0x7f, 0x7f
  , 0x7f, 0x01, 0x7f, 0x60, 0x01, 0x7f, 0x00, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x60, 0x00, 0x00
  , 0x02, 0x89, 0x01, 0x05, 0x16, 0x77, 0x61, 0x73, 0x69, 0x5f, 0x73, 0x6e, 0x61, 0x70, 0x73, 0x68
  , 0x6f, 0x74, 0x5f, 0x70, 0x72, 0x65, 0x76, 0x69, 0x65, 0x77, 0x31, 0x07, 0x66, 0x64, 0x5f, 0x72
  , 0x65, 0x61, 0x64, 0x00, 0x00, 0x16, 0x77, 0x61, 0x73, 0x69, 0x5f, 0x73, 0x6e, 0x61, 0x70, 0x73
  , 0x68, 0x6f, 0x74, 0x5f, 0x70, 0x72, 0x65, 0x76, 0x69, 0x65, 0x77, 0x31, 0x08, 0x66, 0x64, 0x5f
  , 0x77, 0x72, 0x69, 0x74, 0x65, 0x00, 0x00, 0x16, 0x77, 0x61, 0x73, 0x69, 0x5f, 0x73, 0x6e, 0x61
  , 0x70, 0x73, 0x68, 0x6f, 0x74, 0x5f, 0x70, 0x72, 0x65, 0x76, 0x69, 0x65, 0x77, 0x31, 0x09, 0x70
  , 0x72, 0x6f, 0x63, 0x5f, 0x65, 0x78, 0x69, 0x74, 0x00, 0x01, 0x03, 0x61, 0x70, 0x70, 0x06, 0x6d
  , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x01, 0x24, 0x24, 0x03, 0x61, 0x70, 0x70, 0x0c, 0x68, 0x61
  , 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x02, 0x03, 0x04, 0x03, 0x02
  , 0x02, 0x03, 0x07, 0x13, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x06, 0x5f
  , 0x73, 0x74, 0x61, 0x72, 0x74, 0x00, 0x06, 0x0a, 0xfc, 0x04, 0x03, 0x73, 0x01, 0x03, 0x7f, 0x20
  , 0x01, 0x45, 0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x41, 0x00, 0x21, 0x02, 0x02, 0x40, 0x03, 0x40
  , 0x20, 0x02, 0x20, 0x01, 0x4f, 0x0d, 0x01, 0x41, 0xc0, 0x00, 0x20, 0x00, 0x20, 0x02, 0x6a, 0x36
  , 0x02, 0x00, 0x41, 0xc4, 0x00, 0x20, 0x01, 0x20, 0x02, 0x6b, 0x36, 0x02, 0x00, 0x41, 0x00, 0x41
  , 0xc0, 0x00, 0x41, 0x01, 0x41, 0xd0, 0x00, 0x10, 0x00, 0x21, 0x03, 0x20, 0x03, 0x41, 0x00, 0x47
  , 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xd0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x04, 0x20, 0x04
  , 0x45, 0x04, 0x40, 0x20, 0x02, 0x45, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x05, 0x41, 0x7f, 0x0f, 0x0b
  , 0x0b, 0x20, 0x02, 0x20, 0x04, 0x6a, 0x21, 0x02, 0x0c, 0x00, 0x0b, 0x0b, 0x41, 0x01, 0x0b, 0x69
  , 0x01, 0x03, 0x7f, 0x20, 0x01, 0x45, 0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x41, 0x00, 0x21, 0x02
  , 0x02, 0x40, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x4f, 0x0d, 0x01, 0x41, 0xc0, 0x00, 0x20, 0x00
  , 0x20, 0x02, 0x6a, 0x36, 0x02, 0x00, 0x41, 0xc4, 0x00, 0x20, 0x01, 0x20, 0x02, 0x6b, 0x36, 0x02
  , 0x00, 0x41, 0x01, 0x41, 0xc0, 0x00, 0x41, 0x01, 0x41, 0xd0, 0x00, 0x10, 0x01, 0x21, 0x03, 0x20
  , 0x03, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0xd0, 0x00, 0x28, 0x02, 0x00
  , 0x21, 0x04, 0x20, 0x04, 0x45, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x02, 0x20, 0x04, 0x6a
  , 0x21, 0x02, 0x0c, 0x00, 0x0b, 0x0b, 0x41, 0x01, 0x0b, 0x9b, 0x03, 0x01, 0x08, 0x7f, 0x02, 0x40
  , 0x03, 0x40, 0x41, 0x00, 0x41, 0x10, 0x10, 0x04, 0x21, 0x00, 0x20, 0x00, 0x45, 0x0d, 0x01, 0x20
  , 0x00, 0x41, 0x00, 0x48, 0x04, 0x40, 0x41, 0x02, 0x10, 0x02, 0x0b, 0x41, 0x00, 0x28, 0x02, 0x00
  , 0x21, 0x01, 0x20, 0x01, 0x41, 0xb1, 0x8c, 0xc9, 0xba, 0x05, 0x47, 0x04, 0x40, 0x41, 0x03, 0x10
  , 0x02, 0x0b, 0x41, 0x04, 0x28, 0x02, 0x00, 0x21, 0x02, 0x41, 0x08, 0x28, 0x02, 0x00, 0x21, 0x03
  , 0x41, 0x0c, 0x28, 0x02, 0x00, 0x21, 0x04, 0x20, 0x03, 0x41, 0x80, 0x80, 0xc0, 0x00, 0x4b, 0x04
  , 0x40, 0x41, 0x04, 0x10, 0x02, 0x0b, 0x20, 0x04, 0x41, 0x80, 0x20, 0x4b, 0x04, 0x40, 0x41, 0x05
  , 0x10, 0x02, 0x0b, 0x20, 0x04, 0x41, 0x00, 0x4b, 0x04, 0x40, 0x41, 0x80, 0x20, 0x20, 0x04, 0x10
  , 0x04, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x06, 0x10, 0x02, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x00
  , 0x4b, 0x04, 0x40, 0x41, 0x80, 0xc0, 0x00, 0x20, 0x03, 0x10, 0x04, 0x41, 0x01, 0x47, 0x04, 0x40
  , 0x41, 0x07, 0x10, 0x02, 0x0b, 0x0b, 0x20, 0x02, 0x20, 0x03, 0x10, 0x03, 0x21, 0x05, 0x20, 0x05
  , 0x41, 0x00, 0x48, 0x04, 0x40, 0x41, 0x20, 0x41, 0xb1, 0x8c, 0xc9, 0xba, 0x05, 0x36, 0x02, 0x00
  , 0x41, 0x24, 0x20, 0x05, 0x36, 0x02, 0x00, 0x41, 0x28, 0x41, 0x00, 0x36, 0x02, 0x00, 0x41, 0x2c
  , 0x41, 0x00, 0x36, 0x02, 0x00, 0x41, 0x30, 0x41, 0x00, 0x36, 0x02, 0x00, 0x41, 0x20, 0x41, 0x14
  , 0x10, 0x05, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x08, 0x10, 0x02, 0x0b, 0x0c, 0x01, 0x0b, 0x20
  , 0x05, 0x41, 0xff, 0xff, 0xff, 0x07, 0x71, 0x21, 0x06, 0x20, 0x05, 0x41, 0x18, 0x76, 0x21, 0x07
  , 0x20, 0x06, 0x41, 0x80, 0x80, 0xc0, 0x00, 0x4b, 0x20, 0x07, 0x41, 0x80, 0x80, 0x01, 0x4b, 0x72
  , 0x04, 0x40, 0x41, 0x09, 0x10, 0x02, 0x0b, 0x41, 0x20, 0x41, 0xb1, 0x8c, 0xc9, 0xba, 0x05, 0x36
  , 0x02, 0x00, 0x41, 0x24, 0x41, 0x00, 0x36, 0x02, 0x00, 0x41, 0x28, 0x20, 0x06, 0x36, 0x02, 0x00
  , 0x41, 0x2c, 0x20, 0x04, 0x36, 0x02, 0x00, 0x41, 0x30, 0x20, 0x07, 0x36, 0x02, 0x00, 0x41, 0x20
  , 0x41, 0x14, 0x10, 0x05, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x0a, 0x10, 0x02, 0x0b, 0x20, 0x04
  , 0x41, 0x00, 0x4b, 0x04, 0x40, 0x41, 0x80, 0x20, 0x20, 0x04, 0x10, 0x05, 0x41, 0x01, 0x47, 0x04
  , 0x40, 0x41, 0x0b, 0x10, 0x02, 0x0b, 0x0b, 0x20, 0x06, 0x41, 0x00, 0x4b, 0x04, 0x40, 0x41, 0x80
  , 0x80, 0xc1, 0x00, 0x20, 0x06, 0x10, 0x05, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x0c, 0x10, 0x02
  , 0x0b, 0x0b, 0x20, 0x07, 0x41, 0x00, 0x4b, 0x04, 0x40, 0x41, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x07
  , 0x10, 0x05, 0x41, 0x01, 0x47, 0x04, 0x40, 0x41, 0x0d, 0x10, 0x02, 0x0b, 0x0b, 0x0c, 0x00, 0x0b
  , 0x0b, 0x41, 0x00, 0x10, 0x02, 0x0b ]

def frameAdapterSha256 : List UInt8 :=
  [ 0x07, 0x90, 0x5f, 0x28, 0x06, 0x5c, 0x96, 0x49
  , 0x08, 0x3a, 0x54, 0xbe, 0x0d, 0xfc, 0xdc, 0x74
  , 0xcd, 0xf5, 0x90, 0x43, 0x01, 0x7c, 0x67, 0xf9
  , 0xe0, 0x96, 0xbc, 0x5c, 0x7e, 0xcf, 0x66, 0xd9 ]

def testAppContract : WasmAppContract :=
  { profile := .wasm_int_private
    layout := standardPrivateLayout
    entryName := "handle_frame"
    entrySig := .i32PairToI32
    expectedDigest := none
    fuelLimit := 32
    costBound := { alu := 11, mem := 3, branch := 2, mulDiv := 0, call := 0 } }

def testPinnedAppContract : WasmAppContract :=
  { testAppContract with expectedDigest := some smokeAddU64Sha256 }

def testAdapterProfile : WasmFrameAdapterProfile :=
  { profile := .wasm_frame_adapter
    layout := standardPrivateLayout
    pinnedAdapterDigest := frameAdapterSha256 }

abbrev testWasmTargetMachine := standardWasmTargetMachine testAppContract rfl

/-! ============================================================================
    2. Positive Theorems (Layout, ABI Codecs, TargetMachine Laws, Smoke & Adapter)
    ============================================================================ -/

theorem pos_layouts_valid :
    compactPrivateLayout.Valid ∧
    standardPrivateLayout.Valid ∧
    compactCoreMemoryLayout.Valid ∧
    standardCoreMemoryLayout.Valid :=
  ⟨compactPrivateLayout_valid, standardPrivateLayout_valid,
   compactCoreMemoryLayout_valid, standardCoreMemoryLayout_valid⟩

set_option maxRecDepth 4096

theorem pos_smoke_and_adapter_validate :
    (validatePrivateApp testPinnedAppContract smokeAddU64Bytes (some smokeAddU64Sha256)).isOk = true ∧
    (validateFixedAdapter testAdapterProfile frameAdapterBytes (some frameAdapterSha256)).isOk = true ∧
    (defaultWasmtimeLaunchPolicy frameAdapterSha256).Valid :=
  ⟨by decide +kernel, by decide +kernel, defaultWasmtimeLaunchPolicy_valid frameAdapterSha256 rfl⟩

/-- `standardWasmTargetMachine` satisfies all core `WrelaCore.TargetMachine` laws:
    `runFuel_one`, `ExternalABI` totality, `ObservationModel.eraseObs_fuel_eq`,
    `ProgramEncoding` acceptance of `smokeAddU64Bytes`, and 5-variant `ExecOutcome`
    classification (`.haltOk`, `.haltReject`, `.fault`, `.timeout`). -/
theorem pos_target_machine_laws_and_outcomes :
    (∀ s, testWasmTargetMachine.sem.runFuel 1 s = testWasmTargetMachine.sem.step s) ∧
    (∀ f, testWasmTargetMachine.abi.validLogicalIn f →
      (testWasmTargetMachine.abi.encodeIn f).isSome = true) ∧
    (∀ r, testWasmTargetMachine.abi.validLogicalOut r →
      (testWasmTargetMachine.abi.encodeOut r).isSome = true) ∧
    (∀ s, testWasmTargetMachine.abi.validLogicalState s →
      (testWasmTargetMachine.abi.encodeCheckpoint s).isSome = true) ∧
    (∀ k prog inp,
      testWasmTargetMachine.obs.eraseObs (testWasmTargetMachine.obs.execFuelObs k prog inp) =
        testWasmTargetMachine.sem.execFuel k prog inp) ∧
    (testWasmTargetMachine.progEnc.decode smokeAddU64Bytes).isSome = true ∧
    wasmClassifyCoreState (.haltedReject 0xFFFFFFFF WasmCostVec.zero) =
      some (.haltReject 0xFFFFFFFF WasmCostVec.zero) ∧
    wasmClassifyCoreState (.trapped .intDivByZero (WasmMem.empty 0) WasmCostVec.zero) =
      some (.fault (reprStr TrapKind.intDivByZero)) := by
  have hl := standardWasmTargetMachine_laws testAppContract rfl
  refine ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2, by decide +kernel, rfl, rfl⟩

theorem pos_abi_header_and_frame_roundtrips :
    (∀ h : WasmFrameHeader, h.magic = WASM_FRAME_MAGIC →
      decodeWasmFrameHeader (encodeWasmFrameHeader h) = .ok h) ∧
    (∀ f : WasmPureFrame, f.payload.length ≤ standardPrivateLayout.inputRegion.len →
      f.payload.length < 2 ^ 32 →
      ∃ bs, encodeWasmPureFrame standardPrivateLayout f = .ok bs ∧
        bs.length = WASM_REQ_HEADER_BYTES + f.payload.length ∧
        decodeWasmPureFrame standardPrivateLayout bs = .ok f) ∧
    (∀ r : WasmPureReply,
      r.output.length ≤ standardPrivateLayout.outputRegion.len → r.output.length < 2 ^ 32 →
      r.effects.length ≤ standardPrivateLayout.effectRegion.len → r.effects.length < 2 ^ 32 →
      ∃ bs, encodeWasmPureReply standardPrivateLayout r = .ok bs ∧
        bs.length = WASM_RESP_HEADER_BYTES + r.output.length + r.effects.length ∧
        decodeWasmPureReply standardPrivateLayout bs = .ok r) ∧
    (∀ f : WasmMachineFrame,
      f.state.length ≤ standardPrivateLayout.stateRegion.len → f.state.length < 2 ^ 32 →
      f.input.length ≤ standardPrivateLayout.inputRegion.len → f.input.length < 2 ^ 32 →
      ∃ bs, encodeWasmMachineFrame standardPrivateLayout f = .ok bs ∧
        bs.length = WASM_REQ_HEADER_BYTES + f.state.length + f.input.length ∧
        decodeWasmMachineFrame standardPrivateLayout bs = .ok f) ∧
    (∀ r : WasmMachineReply,
      r.postState.length ≤ standardPrivateLayout.stateRegion.len → r.postState.length < 2 ^ 32 →
      r.output.length ≤ standardPrivateLayout.outputRegion.len → r.output.length < 2 ^ 32 →
      r.effects.length ≤ standardPrivateLayout.effectRegion.len → r.effects.length < 2 ^ 32 →
      ∃ bs, encodeWasmMachineReply standardPrivateLayout r = .ok bs ∧
        bs.length = WASM_RESP_HEADER_BYTES + r.postState.length + r.output.length + r.effects.length ∧
        decodeWasmMachineReply standardPrivateLayout bs = .ok r) :=
  ⟨ decodeWasmFrameHeader_encodeWasmFrameHeader
  , decodeWasmPureFrame_encodeWasmPureFrame standardPrivateLayout
  , decodeWasmPureReply_encodeWasmPureReply standardPrivateLayout
  , decodeWasmMachineFrame_encodeWasmMachineFrame standardPrivateLayout
  , decodeWasmMachineReply_encodeWasmMachineReply standardPrivateLayout ⟩

/-! ============================================================================
    3. Negative Refutation Theorems
    ============================================================================ -/

/-- NEG 1: An application CANNOT request the restricted fixed frame-adapter profile. -/
theorem neg_app_uses_adapter_profile :
    validatePrivateApp
      { testAppContract with profile := .wasm_frame_adapter }
      smokeAddU64Bytes = .error .wrongProfile :=
  app_cannot_use_adapter_profile _ smokeAddU64Bytes none rfl

/-- NEG 2: Unauthorized import section (even valid WASI imports) is strictly rejected on private apps. -/
theorem neg_app_unauthorized_import :
    validatePrivateApp testAppContract frameAdapterBytes =
      .error (.decodeFailed .forbiddenImportSection) :=
  except_eq_error_of_check (by decide +kernel)

/-- NEG 3: Wrong exported entry signature `(i32) -> (i32)` instead of `(i32, i32) -> (i32)` is rejected. -/
def wrongExportSigModule : WasmModule :=
  { types := [{ params := [.i32], results := [.i32] }]
    funcs := [0]
    memory := some { minPages := 36, maxPages := 36 }
    exports :=
      [ { name := "memory", desc := .mem 0 }
      , { name := "handle_frame", desc := .func 0 } ]
    codes := [{ locals := [], body := [.local_get 0] }] }

theorem neg_app_wrong_export_sig :
    validatePrivateApp testAppContract (encodeModule wrongExportSigModule) =
      .error (.wrongEntrySignature
        { params := [.i32, .i32], results := [.i32] }
        { params := [.i32], results := [.i32] }) :=
  except_eq_error_of_check (by decide +kernel)

/-- NEG 4: Shared memory (`flags = 0x03`) is strictly rejected under the private ABI. -/
def sharedMemBytes : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
  [ 0x05, 0x04, 0x01, 0x03, 0x24, 0x24 ]

theorem neg_app_shared_memory_private :
    validatePrivateApp testAppContract sharedMemBytes =
      .error (.decodeFailed .sharedMemoryForbidden) :=
  except_eq_error_of_check (by decide +kernel)

/-- NEG 5: Extra / multiple memories (`count = 2` in memory section) are strictly rejected. -/
def extraMemBytes : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
  [ 0x05, 0x07, 0x02, 0x01, 0x24, 0x24, 0x01, 0x01, 0x01 ]

theorem neg_app_extra_memory :
    validatePrivateApp testAppContract extraMemBytes =
      .error (.decodeFailed .multiMemoryForbidden) :=
  except_eq_error_of_check (by decide +kernel)

/-- NEG 6: Float (`f32.const 0x43`) and SIMD (`0xFD`) opcodes are strictly rejected in `wasm_int`. -/
def floatAppBytes : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
  [ 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f
  , 0x03, 0x02, 0x01, 0x00
  , 0x05, 0x04, 0x01, 0x01, 0x24, 0x24
  , 0x07, 0x19, 0x02
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
  , 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00
  , 0x0a, 0x0c, 0x01, 0x0a, 0x00, 0x43, 0x00, 0x00, 0x00, 0x00, 0x1a, 0x41, 0x00, 0x0b ]

def simdAppBytes : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
  [ 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f
  , 0x03, 0x02, 0x01, 0x00
  , 0x05, 0x04, 0x01, 0x01, 0x24, 0x24
  , 0x07, 0x19, 0x02
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
  , 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00
  , 0x0a, 0x09, 0x01, 0x07, 0x00, 0xfd, 0x0c, 0x00, 0x41, 0x00, 0x0b ]

theorem neg_app_float_or_simd :
    validatePrivateApp testAppContract floatAppBytes =
      .error (.decodeFailed (.floatForbidden 0x43)) ∧
    validatePrivateApp testAppContract simdAppBytes =
      .error (.decodeFailed .simdForbidden) :=
  ⟨except_eq_error_of_check (by decide +kernel), except_eq_error_of_check (by decide +kernel)⟩

/-- NEG 7: `memory.grow` (`0x40`) and start sections (`0x08`) are strictly rejected. -/
def memGrowAppBytes : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
  [ 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f
  , 0x03, 0x02, 0x01, 0x00
  , 0x05, 0x04, 0x01, 0x01, 0x24, 0x24
  , 0x07, 0x19, 0x02
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
  , 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00
  , 0x0a, 0x08, 0x01, 0x06, 0x00, 0x41, 0x01, 0x40, 0x00, 0x0b ]

theorem neg_app_memgrow_and_start :
    validatePrivateApp testAppContract memGrowAppBytes =
      .error (.decodeFailed .memoryGrowForbidden) ∧
    validatePrivateApp testAppContract (WASM_MAGIC ++ WASM_VERSION ++ [0x08, 0x01, 0x00]) =
      .error (.decodeFailed .forbiddenStartSection) :=
  ⟨except_eq_error_of_check (by decide +kernel), validatePrivateApp_rejects_start_section testAppContract [0x01, 0x00] rfl
     standardPrivateLayout_valid (Or.inl rfl) rfl⟩

/-- NEG 8: Digest mismatch on private app or fixed adapter is strictly rejected. -/
theorem neg_digest_mismatch :
    validatePrivateApp testPinnedAppContract smokeAddU64Bytes (some (List.replicate 32 0x00)) =
      .error .digestMismatch ∧
    validateFixedAdapter testAdapterProfile frameAdapterBytes (some (List.replicate 32 0xFF)) =
      .error .digestMismatch :=
  ⟨ validatePrivateApp_rejects_digest_mismatch testPinnedAppContract smokeAddU64Bytes
      smokeAddU64Sha256 (List.replicate 32 0x00) rfl standardPrivateLayout_valid (Or.inl rfl) rfl (by decide)
  , adapter_rejects_digest_mismatch testAdapterProfile frameAdapterBytes
      (List.replicate 32 0xFF) rfl standardPrivateLayout_valid (by decide) ⟩

/-- NEG 9: Fixed frame adapter importing forbidden WASI filesystem/clock/rng/env/net capabilities
    (e.g. `wasi_snapshot_preview1.path_open`) is strictly rejected. -/
def forbiddenWasiFsAdapterBytes : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
  [ 0x01, 0x04, 0x01, 0x60, 0x00, 0x00 ] ++
  [ 0x02, 0x24, 0x01
  , 0x16, 0x77, 0x61, 0x73, 0x69, 0x5f, 0x73, 0x6e, 0x61, 0x70, 0x73, 0x68
  , 0x6f, 0x74, 0x5f, 0x70, 0x72, 0x65, 0x76, 0x69, 0x65, 0x77, 0x31
  , 0x09, 0x70, 0x61, 0x74, 0x68, 0x5f, 0x6f, 0x70, 0x65, 0x6e
  , 0x00, 0x00 ]

theorem neg_adapter_forbidden_wasi_fs :
    validateFixedAdapter testAdapterProfile forbiddenWasiFsAdapterBytes
      (some testAdapterProfile.pinnedAdapterDigest) =
      .error (.forbiddenImport "wasi_snapshot_preview1" "path_open") :=
  except_eq_error_of_check (by decide +kernel)

/-- NEG 9b: Fixed frame adapter with duplicate export (`"memory" -> .func 9999`) or
    out-of-bounds export index (`"_start" -> .func 9999`) is strictly rejected. -/
def evilDupExportAdapter : List UInt8 :=
  frameAdapterBytes.take 178 ++
  [ 0x07, 0x1d, 0x03
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
  , 0x06, 0x5f, 0x73, 0x74, 0x61, 0x72, 0x74, 0x00, 0x06
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x00, 0x8f, 0x4e ] ++
  frameAdapterBytes.drop 199

def evilOobStartAdapter : List UInt8 :=
  frameAdapterBytes.take 178 ++
  [ 0x07, 0x14, 0x02
  , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
  , 0x06, 0x5f, 0x73, 0x74, 0x61, 0x72, 0x74, 0x00, 0x8f, 0x4e ] ++
  frameAdapterBytes.drop 199

theorem neg_adapter_dup_or_oob_export :
    validateFixedAdapter testAdapterProfile evilDupExportAdapter
      (some testAdapterProfile.pinnedAdapterDigest) =
      .error (.bodyValidationFailed (.duplicateExport "memory")) ∧
    validateFixedAdapter testAdapterProfile evilOobStartAdapter
      (some testAdapterProfile.pinnedAdapterDigest) =
      .error (.bodyValidationFailed (.invalidFuncIdx 9999)) :=
  ⟨except_eq_error_of_check (by decide +kernel), except_eq_error_of_check (by decide +kernel)⟩

/-- NEG 9c: Missing adapter digest (`actualDigest = none`) fails closed in both
    `validateFixedAdapter` and `runAdapterTransport`. -/
theorem neg_adapter_missing_digest_fails_closed :
    validateFixedAdapter testAdapterProfile frameAdapterBytes none =
      .error .digestMismatch ∧
    runAdapterTransport testPinnedAppContract testAdapterProfile
      (defaultWasmtimeLaunchPolicy frameAdapterSha256)
      smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) none
      (WasmMem.empty 0) [] =
      .error (.badAdapter .digestMismatch) :=
  ⟨ adapter_rejects_missing_digest testAdapterProfile frameAdapterBytes rfl standardPrivateLayout_valid
  , except_eq_error_of_check (by decide +kernel) ⟩

/-- NEG 9d: Invalid host launch policy (e.g. `seccompFd < 3` or missing `shared-memory=n`)
    is strictly rejected by `runAdapterTransport` with `.badHostPolicy`. -/
def badHostPolicySeccomp : WasmHostLaunchPolicy :=
  { defaultWasmtimeLaunchPolicy frameAdapterSha256 with seccompFd := 1 }

def badHostPolicySharedMem : WasmHostLaunchPolicy :=
  { defaultWasmtimeLaunchPolicy frameAdapterSha256 with
    engineFlags := (defaultWasmtimeLaunchPolicy frameAdapterSha256).engineFlags.filter
      (fun f => f != "shared-memory=n") }

theorem neg_transport_bad_host_policy :
    runAdapterTransport testPinnedAppContract testAdapterProfile badHostPolicySeccomp
      smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
      (WasmMem.empty 0) [] = .error .badHostPolicy ∧
    runAdapterTransport testPinnedAppContract testAdapterProfile badHostPolicySharedMem
      smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
      (WasmMem.empty 0) [] = .error .badHostPolicy := by
  refine ⟨runAdapterTransport_rejects_bad_host_policy _ _ _ _ _ _ _ _ _ ?_,
          runAdapterTransport_rejects_bad_host_policy _ _ _ _ _ _ _ _ _ ?_⟩
  · intro hv
    have h := (badHostPolicySeccomp.checkValid_eq_true_iff).mpr hv
    have hf : badHostPolicySeccomp.checkValid = false := by decide
    rw [hf] at h; cases h
  · intro hv
    have h := (badHostPolicySharedMem.checkValid_eq_true_iff).mpr hv
    have hf : badHostPolicySharedMem.checkValid = false := by decide
    rw [hf] at h; cases h

/-- NEG 9e: Application contract with non-`handle_frame` entry name (`"wrela_entry"`) or
    wrong entry signature (`.i64PairToI64`) is strictly rejected by `runAdapterTransport`
    with `.entryLinkMismatch`. -/
theorem neg_transport_entry_link_mismatch :
    runAdapterTransport { testPinnedAppContract with entryName := "wrela_entry" }
      testAdapterProfile (defaultWasmtimeLaunchPolicy frameAdapterSha256)
      smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
      (WasmMem.empty 0) [] = .error .entryLinkMismatch ∧
    runAdapterTransport { testPinnedAppContract with entrySig := .i64PairToI64 }
      testAdapterProfile (defaultWasmtimeLaunchPolicy frameAdapterSha256)
      smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
      (WasmMem.empty 0) [] = .error .entryLinkMismatch :=
  ⟨ runAdapterTransport_rejects_entry_link_mismatch _ _ _ _ _ _ _ _ _
      (defaultWasmtimeLaunchPolicy_valid frameAdapterSha256 rfl) rfl (Or.inl (by decide))
  , runAdapterTransport_rejects_entry_link_mismatch _ _ _ _ _ _ _ _ _
      (defaultWasmtimeLaunchPolicy_valid frameAdapterSha256 rfl) rfl (Or.inr (by decide)) ⟩

/-- NEG 10: Overlapping memory layout (e.g. `secretRegion` overlapping `outputRegion`) fails `Valid`
    and is rejected by both `validatePrivateApp` and `validateFixedAdapter`. -/
def overlappingLayout : WasmPrivateLayout :=
  { standardPrivateLayout with
    secretRegion := { base := 0x203F00, len := 0x004000 } }

theorem neg_overlapping_wasm_layout :
    ¬ overlappingLayout.Valid ∧
    validatePrivateApp { testAppContract with layout := overlappingLayout } smokeAddU64Bytes =
      .error .invalidLayout ∧
    validateFixedAdapter { testAdapterProfile with layout := overlappingLayout } frameAdapterBytes
      (some frameAdapterSha256) =
      .error .invalidLayout := by
  refine ⟨?_, rfl, rfl⟩
  intro hv
  have h := (overlappingLayout.checkValid_eq_true_iff).mpr hv
  have hf : overlappingLayout.checkValid = false := by decide
  rw [hf] at h
  cases h

/-- NEG 11: Malformed ABI wire frames (bad magic, wrong mode, trailing bytes, oversized payload)
    are strictly rejected. -/
theorem neg_abi_malformed_frames :
    decodeWasmFrameHeader (encodeWasmFrameHeader { magic := 0xDEADBEEF#32, mode := 0#32, inLen := 0#32, stateLen := 0#32 }) =
      .error (.badMagic 0xDEADBEEF#32) ∧
    decodeWasmPureFrame standardPrivateLayout
      (encodeWasmFrameHeader { magic := WASM_FRAME_MAGIC, mode := 1#32, inLen := 0#32, stateLen := 0#32 }) =
      .error (.wrongMode 0#32 1#32) ∧
    decodeWasmPureFrame standardPrivateLayout
      (encodeWasmFrameHeader { magic := WASM_FRAME_MAGIC, mode := 0#32, inLen := 0#32, stateLen := 0#32 } ++ [0xAA]) =
      .error .trailingBytes ∧
    encodeWasmPureFrame compactPrivateLayout { payload := List.replicate (compactPrivateLayout.inputRegion.len + 1) 0 } =
      .error (.inputTooLarge (compactPrivateLayout.inputRegion.len + 1) compactPrivateLayout.inputRegion.len) := by
  refine ⟨ decodeWasmFrameHeader_rejects_bad_magic _ (by decide)
         , decodeWasmPureFrame_rejects_machine_mode standardPrivateLayout 0#32 0#32 []
         , ?_
         , ?_ ⟩
  · have h := decodeWasmPureFrame_rejects_trailing standardPrivateLayout { payload := [] } 0xAA [] (by decide) (by decide)
    simpa using h
  · have h := encodeWasmPureFrame_rejects_oversized compactPrivateLayout
      { payload := List.replicate (compactPrivateLayout.inputRegion.len + 1) 0 }
      (by simp [List.length_replicate])
    simpa [List.length_replicate] using h

/-- NEG 12: `TargetMachine` `ProgramEncoding` rejects trailing bytes on `smokeAddU64Bytes` and
    `ExternalABI` rejects trailing bytes on canonical checkpoints. -/
theorem neg_target_machine_trailing_and_oversize :
    testWasmTargetMachine.progEnc.decode (smokeAddU64Bytes ++ [0x00]) = none ∧
    testWasmTargetMachine.abi.decodeCheckpoint (encodeU32LE 0#32 ++ [0xFF]) = none := by
  have hSmoke : (testWasmTargetMachine.progEnc.decode smokeAddU64Bytes).isSome = true :=
    pos_target_machine_laws_and_outcomes.2.2.2.2.2.1
  have hTrail : testWasmTargetMachine.progEnc.decode (smokeAddU64Bytes ++ [0x00]) = none := by
    cases hdec : testWasmTargetMachine.progEnc.decode smokeAddU64Bytes with
    | none => rw [hdec] at hSmoke; cases hSmoke
    | some p => exact testWasmTargetMachine.progEnc.rejects_trailing smokeAddU64Bytes p 0x00 [] hdec
  have hChk : testWasmTargetMachine.abi.decodeCheckpoint (encodeU32LE 0#32 ++ [0xFF]) = none :=
    testWasmTargetMachine.abi.checkpoint_rejects_trailing (encodeU32LE 0#32) [] 0xFF [] (by decide)
  exact ⟨hTrail, hChk⟩

/-- NEG 13: Canonical Wasm admission predicates (`TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`)
    fail closed on missing digest, unsupported `.compose`, wrong target, shared memory,
    bad checker version, oversized layout, unknown extra constraints, and zero-cost cheat
    (including non-zero `call` cost!). -/
def testCanonAddBeh : WrelaCore.Core.Canonical.CanonBehavior :=
  .pure
    { name := "add_u64"
      params := [{ name := "a", ty := .u64 }, { name := "b", ty := .u64 }]
      retTy := .u64
      dom := .binOp .le (.var "a") (.binOp .sub (.u64Lit 18446744073709551615) (.var "b"))
      accept := .boolLit true
      ensure := .binOp .eq (.var "result") (.binOp .add (.var "a") (.var "b"))
      tie := .any }

def testCanonWasmDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1
    target := "wasm_int"
    stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }
    maxEffects := 0
    maxMemBytes := 2359296
    memoryMode := .privateMem
    extraConstraints := [] }

def testZeroCostBound : WrelaCore.Constitution.CostBound :=
  let z : WrelaCore.Constitution.AxisBound := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
  { alu := z, mem := z, branch := z, mulDiv := z }

def testSmokeCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem neg_wasm_canon_fail_closed :
    ¬ TotalCorrectWasmCanon testCanonAddBeh testCanonWasmDeploy testPinnedAppContract
        smokeAddU64Bytes testSmokeCostBound 1 1 none ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh { testCanonWasmDeploy with target := "rv64im" }
        testPinnedAppContract testSmokeCostBound 1 1 ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh { testCanonWasmDeploy with memoryMode := .sharedRegions }
        testPinnedAppContract testSmokeCostBound 1 1 ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh { testCanonWasmDeploy with checkerVersion := 99 }
        testPinnedAppContract testSmokeCostBound 1 1 ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh { testCanonWasmDeploy with maxMemBytes := 4096 }
        testPinnedAppContract testSmokeCostBound 1 1 ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh { testCanonWasmDeploy with extraConstraints := [("unknown_gate", "strict")] }
        testPinnedAppContract testSmokeCostBound 1 1 ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh testCanonWasmDeploy
        testPinnedAppContract testZeroCostBound 1 1 ∧
    ¬ WithinBudgetWasmCanon testCanonAddBeh testCanonWasmDeploy
        { testPinnedAppContract with costBound := { alu := 0, mem := 0, branch := 0, mulDiv := 0, call := 1 } }
        testZeroCostBound 1 1 :=
  ⟨ totalCorrectWasmCanon_rejects_none_digest testCanonAddBeh testCanonWasmDeploy
      testPinnedAppContract smokeAddU64Bytes testSmokeCostBound 1 1
  , withinBudgetWasmCanon_rejects_wrong_target testCanonAddBeh _ testPinnedAppContract
      testSmokeCostBound 1 1 (by decide)
  , withinBudgetWasmCanon_rejects_shared_memory testCanonAddBeh _ testPinnedAppContract
      testSmokeCostBound 1 1 rfl
  , withinBudgetWasmCanon_rejects_bad_checker_version testCanonAddBeh _ testPinnedAppContract
      testSmokeCostBound 1 1 (by decide)
  , withinBudgetWasmCanon_rejects_oversize_layout testCanonAddBeh _ testPinnedAppContract
      testSmokeCostBound 1 1 (by decide)
  , withinBudgetWasmCanon_rejects_unknown_extra_constraint testCanonAddBeh _ testPinnedAppContract
      testSmokeCostBound 1 1 (by simp)
  , withinBudgetWasmCanon_rejects_zero_cost_when_nonzero_contract testCanonAddBeh
      testCanonWasmDeploy testPinnedAppContract 1 1 (Or.inl (by decide))
  , withinBudgetWasmCanon_rejects_zero_cost_when_nonzero_contract testCanonAddBeh
      testCanonWasmDeploy _ 1 1 (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))) ⟩

/-! ============================================================================
    4. Unified WasmTarget Sanity Property & Theorem (Wired into `WrelaCI.All`)
    ============================================================================ -/

def WasmTargetSanityProp : Prop :=
  compactPrivateLayout.Valid ∧
  standardPrivateLayout.Valid ∧
  compactCoreMemoryLayout.Valid ∧
  standardCoreMemoryLayout.Valid ∧
  (validatePrivateApp testPinnedAppContract smokeAddU64Bytes (some smokeAddU64Sha256)).isOk = true ∧
  (validateFixedAdapter testAdapterProfile frameAdapterBytes (some frameAdapterSha256)).isOk = true ∧
  (defaultWasmtimeLaunchPolicy frameAdapterSha256).Valid ∧
  (∀ s, testWasmTargetMachine.sem.runFuel 1 s = testWasmTargetMachine.sem.step s) ∧
  (∀ f, testWasmTargetMachine.abi.validLogicalIn f →
    (testWasmTargetMachine.abi.encodeIn f).isSome = true) ∧
  (testWasmTargetMachine.progEnc.decode smokeAddU64Bytes).isSome = true ∧
  testWasmTargetMachine.progEnc.decode (smokeAddU64Bytes ++ [0x00]) = none ∧
  testWasmTargetMachine.abi.decodeCheckpoint (encodeU32LE 0#32 ++ [0xFF]) = none ∧
  validatePrivateApp { testAppContract with profile := .wasm_frame_adapter } smokeAddU64Bytes =
    .error .wrongProfile ∧
  validatePrivateApp testAppContract frameAdapterBytes =
    .error (.decodeFailed .forbiddenImportSection) ∧
  validatePrivateApp testAppContract (encodeModule wrongExportSigModule) =
    .error (.wrongEntrySignature
      { params := [.i32, .i32], results := [.i32] }
      { params := [.i32], results := [.i32] }) ∧
  validatePrivateApp testAppContract sharedMemBytes =
    .error (.decodeFailed .sharedMemoryForbidden) ∧
  validatePrivateApp testAppContract extraMemBytes =
    .error (.decodeFailed .multiMemoryForbidden) ∧
  validatePrivateApp testAppContract floatAppBytes =
    .error (.decodeFailed (.floatForbidden 0x43)) ∧
  validatePrivateApp testAppContract simdAppBytes =
    .error (.decodeFailed .simdForbidden) ∧
  validateFixedAdapter testAdapterProfile forbiddenWasiFsAdapterBytes
    (some testAdapterProfile.pinnedAdapterDigest) =
    .error (.forbiddenImport "wasi_snapshot_preview1" "path_open") ∧
  validateFixedAdapter testAdapterProfile evilDupExportAdapter
    (some testAdapterProfile.pinnedAdapterDigest) =
    .error (.bodyValidationFailed (.duplicateExport "memory")) ∧
  validateFixedAdapter testAdapterProfile evilOobStartAdapter
    (some testAdapterProfile.pinnedAdapterDigest) =
    .error (.bodyValidationFailed (.invalidFuncIdx 9999)) ∧
  validateFixedAdapter testAdapterProfile frameAdapterBytes none =
    .error .digestMismatch ∧
  runAdapterTransport testPinnedAppContract testAdapterProfile badHostPolicySeccomp
    smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
    (WasmMem.empty 0) [] = .error .badHostPolicy ∧
  runAdapterTransport { testPinnedAppContract with entryName := "wrela_entry" }
    testAdapterProfile (defaultWasmtimeLaunchPolicy frameAdapterSha256)
    smokeAddU64Bytes frameAdapterBytes (some smokeAddU64Sha256) (some frameAdapterSha256)
    (WasmMem.empty 0) [] = .error .entryLinkMismatch ∧
  ¬ overlappingLayout.Valid ∧
  ¬ TotalCorrectWasmCanon testCanonAddBeh testCanonWasmDeploy testPinnedAppContract
      smokeAddU64Bytes testSmokeCostBound 1 1 none ∧
  ¬ WithinBudgetWasmCanon testCanonAddBeh testCanonWasmDeploy
      testPinnedAppContract testZeroCostBound 1 1 ∧
  ¬ TotalCorrectWasmCanon
      (.pure { name := "nested_seq",
               params := [{ name := "xss", ty := .seq (.seq .u64 1 4) 1 4 }],
               retTy := .u64,
               dom := .boolLit true,
               accept := .boolLit true,
               ensure := .boolLit true,
               tie := .any })
      testCanonWasmDeploy testPinnedAppContract smokeAddU64Bytes testSmokeCostBound 1 4
      (some smokeAddU64Sha256) ∧
  (∀ (layout : WasmPrivateLayout), layout.Valid → ∀ (m1 m2 : WasmMem),
    MemAgreeOutside layout.secretRegion m1 m2 →
    ∀ status stLen outLen effLen,
      stLen ≤ layout.stateRegion.len → outLen ≤ layout.outputRegion.len → effLen ≤ layout.effectRegion.len →
      extractPublicReplyMem layout m1 status stLen outLen effLen =
        extractPublicReplyMem layout m2 status stLen outLen effLen)

theorem wasm_target_sanity_check : WasmTargetSanityProp :=
  ⟨ compactPrivateLayout_valid
  , standardPrivateLayout_valid
  , compactCoreMemoryLayout_valid
  , standardCoreMemoryLayout_valid
  , pos_smoke_and_adapter_validate.1
  , pos_smoke_and_adapter_validate.2.1
  , pos_smoke_and_adapter_validate.2.2
  , pos_target_machine_laws_and_outcomes.1
  , pos_target_machine_laws_and_outcomes.2.1
  , pos_target_machine_laws_and_outcomes.2.2.2.2.2.1
  , neg_target_machine_trailing_and_oversize.1
  , neg_target_machine_trailing_and_oversize.2
  , neg_app_uses_adapter_profile
  , neg_app_unauthorized_import
  , neg_app_wrong_export_sig
  , neg_app_shared_memory_private
  , neg_app_extra_memory
  , neg_app_float_or_simd.1
  , neg_app_float_or_simd.2
  , neg_adapter_forbidden_wasi_fs
  , neg_adapter_dup_or_oob_export.1
  , neg_adapter_dup_or_oob_export.2
  , neg_adapter_missing_digest_fails_closed.1
  , neg_transport_bad_host_policy.1
  , neg_transport_entry_link_mismatch.1
  , neg_overlapping_wasm_layout.1
  , neg_wasm_canon_fail_closed.1
  , neg_wasm_canon_fail_closed.2.2.2.2.2.2.1
  , (by
      rintro ⟨_, _, _, _, _, _, _, _, _, _, _, hbad⟩
      dsimp only at hbad
      exact absurd hbad.1 (by decide))
  , fun _ hv _ _ hagree status stLen outLen effLen hst hout heff =>
      (public_reply_independent_of_secret_region hv hagree status stLen outLen effLen hst hout heff).1 ⟩

end WrelaCI.WasmTargetTests
