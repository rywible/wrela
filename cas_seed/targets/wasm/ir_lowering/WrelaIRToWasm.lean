/-
  WrelaIRToWasm: Untrusted Tier 3 compositional proof-producing WebAssembly (`wasm_int`)
  lowering for the EXACT UNCHANGED `WrelaIR` + `WrelaIRSpecLib`.

  Design invariants:
  - Reuses `cas_seed/ir/WrelaIR.lean` and `cas_seed/ir/WrelaIRSpecLib.lean` BYTE-FOR-BYTE
    UNCHANGED (zero source forks, zero target conditionals!).
  - Pure Lean compiler `compileIRToWasm : IRProg → WrelaTargets.Isa.Wasm.WasmModule`
    targeting `wasm_int`:
    * Strictly import-free, table-free, global-free, start-free, data-free.
    * Single bounded non-shared linear memory page (`minPages = 1, maxPages = 1`, 64 KiB)
      exported as `"memory"`, and entry function exported as `"wrela_entry"` with signature
      `(i64, i64, i64, i64, i64) -> (i64)`.
    * Canonical disjoint linear-memory layout:
      - `WASM_IN_BASE      = 0x0000` (`[0x0000, 0x2000)`, read-only input/pre-state words)
      - `WASM_OUT_BASE     = 0x4000` (`[0x4000, 0x6000)`, output/post-state words)
      - `WASM_EFFECT_BASE  = 0x6000` (`[0x6000, 0x6800)`, emitted 32-byte `EffectRecord`s)
      - `WASM_SCRATCH_BASE = 0x8000` (`[0x8000, 0xA000)`, scratch words)
      - `WASM_RET_BASE     = 0xC000` (`[0xC000, 0xC018)`, `(status, reply, effCount)` header)
    * Direct `i64` local allocation (`0..15` = IR slots `0..15`, `16` = `effCount : i64`,
      `17` = `effAddr : i32`), structured `loop`/`if`/`else`/`br`, branchless `select`,
      branchless divisor-zero guards on `divu`/`remu` (plus proved branchless `INT64_MIN / -1`
      + divisor-zero guard combinators `compileSafeDivS` / `compileSafeRemS`), and explicit
      `WasmCostVec` upper bound `irWasmCostBound`.
  - Proved generic lowering theorems:
    1. `compileIRToWasm_encodable_and_valid`: canonical encode/decode round-trip AND static
       Wasm stack/control validation for every well-formed `IRProg`.
    2. `compileIRToWasm_simulates` & `compileIRToWasm_simulates_unobs`: trap-free termination,
       exact reply/status/outWords/effects, read-only input framing, exact IR observation
       projection (`projectWasmObs`), and certified `WasmCostVec` upper bound.
    3. `compileIRToWasm_paired_run_ni`: paired-run observation preservation lifting IR-level
       `DeclassifyingNI` to Wasm-level `WasmObsTrace` equality via `HyperRefines`.
  - End-to-end instantiations composing UNCHANGED `WrelaIRSpecLib` proofs via `Refines.trans`:
    1. `wasm_search_argmin_correct`
    2. `wasm_funded_ledger_refines_abs` & `wasm_funded_ledger_correct`
    3. `wasm_seats_bitset_refines_abs` & `wasm_seats_bitset_correct`
    4. `wasm_seats_sorted_set_refines_abs` & `wasm_seats_sorted_set_correct`
    5. `wasm_seats_dual_repr_equiv`
  - Negative checked theorems (`¬ ...`):
    1. `neg_wasm_wrong_tie`
    2. `neg_wasm_shifted_frame`
    3. `neg_wasm_omitted_div_guard`
    4. `neg_wasm_unauthorized_release`
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide` / `unsafe` / `partial` / `implemented_by` / `Float`.
-/
import WrelaCore.Semantics
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaIR
import WrelaIRSpecLib

set_option genCtorIdx false

namespace WrelaIRToWasm

open WrelaCore.Semantics
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaTargets.Isa.Wasm
open WrelaIR
open WrelaIRSpecLib

/-! ============================================================================
    1. Canonical `wasm_int` Linear-Memory Layout & `WasmMem` Framing Lemmas
    ============================================================================ -/

/-- Canonical disjoint byte offsets inside the single 64 KiB `wasm_int` linear memory page. -/
def WASM_PAGES        : Nat := 36
def WASM_MEM_BYTES    : Nat := WASM_PAGES * WASM_PAGE_SIZE
def WASM_IN_BASE      : Nat := 0x212000
def WASM_OUT_BASE     : Nat := 0x214000
def WASM_EFFECT_BASE  : Nat := 0x216000
def WASM_SCRATCH_BASE : Nat := 0x218000
def WASM_RET_BASE     : Nat := 0x21C000

/-- Local variable layout for exported `"wrela_entry"`:
    - locals `0..4`  (`i64` params): IR ABI slots `0..4` (`arg0..arg4`)
    - locals `5..15` (`i64` locals): IR slots `5..15` (zero-initialized)
    - local  `16`    (`i64` local) : emitted effect counter `effCount` (zero-initialized)
    - local  `17`    (`i32` local) : scratch byte-offset register for `emitEffect` -/
def EFF_COUNT_LOCAL   : Nat := 16
def EFF_ADDR_LOCAL    : Nat := 17
def WASM_TOTAL_LOCALS : Nat := 18

def wasmBufBase : IRMemBuf → Nat
  | .inBuf      => WASM_IN_BASE
  | .outBuf     => WASM_OUT_BASE
  | .scratchBuf => WASM_SCRATCH_BASE

def wasmWriteBufBase : IRWriteBuf → Nat
  | .outBuf     => WASM_OUT_BASE
  | .scratchBuf => WASM_SCRATCH_BASE

/-- Natural 8-byte aligned `MemArg` for `i64.load` / `i64.store` at static offset `off`. -/
def i64MemArg (off : Nat) : MemArg := { align := 3, offset := off }

/-- Read an 8-byte little-endian `U64` word from `WasmMem` at byte address `ea`. -/
def readWasmWord (mem : WasmMem) (ea : Nat) : U64 :=
  match mem.loadBytesNat ea 8 with
  | .ok raw  => BitVec.ofNat 64 raw
  | .error _ => 0#64

/-- Read `count` contiguous `U64` output words from `WASM_OUT_BASE`. -/
def readWasmOutWords (mem : WasmMem) (count : Nat) : List U64 :=
  (List.range count).map (fun k => readWasmWord mem (WASM_OUT_BASE + 8 * k))

/-- Read a single 32-byte `EffectRecord` at slot `idx` from `WASM_EFFECT_BASE`. -/
def readWasmEffectAt (mem : WasmMem) (idx : Nat) : EffectRecord where
  tag  := readWasmWord mem (WASM_EFFECT_BASE + 32 * idx)
  arg0 := readWasmWord mem (WASM_EFFECT_BASE + 32 * idx + 8)
  arg1 := readWasmWord mem (WASM_EFFECT_BASE + 32 * idx + 16)
  arg2 := readWasmWord mem (WASM_EFFECT_BASE + 32 * idx + 24)

/-- Read `count` emitted `EffectRecord`s from `WASM_EFFECT_BASE`. -/
def readWasmEffects (mem : WasmMem) (count : Nat) : List EffectRecord :=
  (List.range count).map (readWasmEffectAt mem)

/-- Read `(status, reply, effCount)` return header from `WASM_RET_BASE`. -/
def readWasmRetStatus (mem : WasmMem) : U64 := readWasmWord mem WASM_RET_BASE
def readWasmRetReply  (mem : WasmMem) : U64 := readWasmWord mem (WASM_RET_BASE + 8)
def readWasmRetEffCnt (mem : WasmMem) : U64 := readWasmWord mem (WASM_RET_BASE + 16)

/-- Write a single `U64` word into `WasmMem` at `ea` (identity if out of bounds). -/
def writeWasmWord (mem : WasmMem) (ea : Nat) (v : U64) : WasmMem :=
  match mem.storeBytesNat ea 8 v.toNat with
  | .ok mem' => mem'
  | .error _ => mem

/-- Write a list of input words sequentially starting at `WASM_IN_BASE + 8 * startIdx`. -/
noncomputable def writeWasmWordsAux : Nat → List U64 → WasmMem → WasmMem
  | _, [], mem => mem
  | idx, w :: ws, mem =>
      writeWasmWordsAux (idx + 1) ws (writeWasmWord mem (WASM_IN_BASE + 8 * idx) w)

/-- Initialize a 1-page `WasmMem` with `inp.inWords` at `WASM_IN_BASE` and zeroes elsewhere. -/
noncomputable def initWasmMemForIR (inp : IRInput) : WasmMem :=
  writeWasmWordsAux 0 inp.inWords (WasmMem.empty WASM_PAGES)

/-- Canonical `Val` argument list `[arg0, arg1, arg2, arg3, arg4]` for `"wrela_entry"`. -/
def wasmArgsOfIRInput (inp : IRInput) : List Val :=
  [.i64 inp.arg0, .i64 inp.arg1, .i64 inp.arg2, .i64 inp.arg3, .i64 inp.arg4]

/-! ### Reusable `Array` & `WasmMem` 8-Byte Word Framing Lemmas -/

private theorem array_size_set! {α : Type} (arr : Array α) (i : Nat) (v : α) :
    (arr.set! i v).size = arr.size := by
  simp only [Array.set!, Array.setIfInBounds]
  split <;> simp

private theorem array_getElem?_set! {α : Type} (arr : Array α) (i j : Nat) (v : α)
    (hi : i < arr.size) :
    (arr.set! i v)[j]? = if j = i then some v else arr[j]? := by
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set i v hi).size := by simp [hj]
      rw [Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hj, Array.getElem_set]
      simp [Ne.symm hji]
    · have hj' : ¬ (j < (arr.set i v hi).size) := by simp [hj]
      rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

private theorem array_getD_set! {α : Type} (arr : Array α) (i j : Nat) (v d : α)
    (hi : i < arr.size) :
    (arr.set! i v).getD j d = if j = i then v else arr.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, array_getElem?_set! arr i j v hi]
  split <;> rfl

/-- Explicit 8-byte little-endian expansion of `WasmMem.loadBytesNat mem ea 8`. -/
private theorem loadBytesNat_8_eq (mem : WasmMem) (ea : Nat) (hb : ea + 8 ≤ mem.bytes.size) :
    mem.loadBytesNat ea 8 =
      .ok (((((((((mem.bytes.getD (ea + 7) 0).toNat * 256
                 + (mem.bytes.getD (ea + 6) 0).toNat) * 256
                 + (mem.bytes.getD (ea + 5) 0).toNat) * 256
                 + (mem.bytes.getD (ea + 4) 0).toNat) * 256
                 + (mem.bytes.getD (ea + 3) 0).toNat) * 256
                 + (mem.bytes.getD (ea + 2) 0).toNat) * 256
                 + (mem.bytes.getD (ea + 1) 0).toNat) * 256
                 + (mem.bytes.getD (ea + 0) 0).toNat)) := by
  unfold WasmMem.loadBytesNat
  simp only [hb, ↓reduceIte]
  simp only [WasmMem.loadBytesNat.go, Nat.zero_mul, Nat.zero_add]

private theorem storeBytesNat_go_step (ea w i remVal : Nat) (arr : Array UInt8) (hi : i < w) :
    WasmMem.storeBytesNat.go ea w i remVal arr =
      WasmMem.storeBytesNat.go ea w (i + 1) (remVal / 256)
        (arr.set! (ea + i) (UInt8.ofNat (remVal % 256))) := by
  rw [WasmMem.storeBytesNat.go.eq_def]; simp [hi]

private theorem storeBytesNat_go_done (ea w i remVal : Nat) (arr : Array UInt8) (hi : ¬ (i < w)) :
    WasmMem.storeBytesNat.go ea w i remVal arr = arr := by
  rw [WasmMem.storeBytesNat.go.eq_def]; simp [hi]

/-- Explicit 8-byte little-endian expansion of `WasmMem.storeBytesNat mem ea 8 v`. -/
private theorem storeBytesNat_8_eq (mem : WasmMem) (ea v : Nat) (hb : ea + 8 ≤ mem.bytes.size) :
    mem.storeBytesNat ea 8 v =
      .ok { mem with
        bytes :=
          (((((((mem.bytes.set! (ea + 0) (UInt8.ofNat (v % 256))).set!
            (ea + 1) (UInt8.ofNat ((v / 256) % 256))).set!
            (ea + 2) (UInt8.ofNat ((v / 256 / 256) % 256))).set!
            (ea + 3) (UInt8.ofNat ((v / 256 / 256 / 256) % 256))).set!
            (ea + 4) (UInt8.ofNat ((v / 256 / 256 / 256 / 256) % 256))).set!
            (ea + 5) (UInt8.ofNat ((v / 256 / 256 / 256 / 256 / 256) % 256))).set!
            (ea + 6) (UInt8.ofNat ((v / 256 / 256 / 256 / 256 / 256 / 256) % 256))).set!
            (ea + 7) (UInt8.ofNat ((v / 256 / 256 / 256 / 256 / 256 / 256 / 256) % 256)) } := by
  unfold WasmMem.storeBytesNat
  simp only [hb, ↓reduceIte]
  rw [storeBytesNat_go_step ea 8 0 _ _ (by decide),
      storeBytesNat_go_step ea 8 1 _ _ (by decide),
      storeBytesNat_go_step ea 8 2 _ _ (by decide),
      storeBytesNat_go_step ea 8 3 _ _ (by decide),
      storeBytesNat_go_step ea 8 4 _ _ (by decide),
      storeBytesNat_go_step ea 8 5 _ _ (by decide),
      storeBytesNat_go_step ea 8 6 _ _ (by decide),
      storeBytesNat_go_step ea 8 7 _ _ (by decide),
      storeBytesNat_go_done ea 8 8 _ _ (by decide)]

theorem storeBytesNat_8_ok (mem : WasmMem) (ea : Nat) (v : U64) (hb : ea + 8 ≤ mem.bytes.size) :
    mem.storeBytesNat ea 8 v.toNat = .ok (writeWasmWord mem ea v) := by
  unfold writeWasmWord
  rw [storeBytesNat_8_eq mem ea v.toNat hb]

theorem writeWasmWord_pages (mem : WasmMem) (ea : Nat) (v : U64) (hb : ea + 8 ≤ mem.bytes.size) :
    (writeWasmWord mem ea v).pages = mem.pages := by
  unfold writeWasmWord
  rw [storeBytesNat_8_eq mem ea v.toNat hb]

theorem writeWasmWord_size (mem : WasmMem) (ea : Nat) (v : U64) (hb : ea + 8 ≤ mem.bytes.size) :
    (writeWasmWord mem ea v).bytes.size = mem.bytes.size := by
  unfold writeWasmWord
  rw [storeBytesNat_8_eq mem ea v.toNat hb]
  simp only [array_size_set!]

private theorem uint8_ofNat_mod256_toNat (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  have hlt : n % 256 < 256 := Nat.mod_lt n (by decide)
  simp [Nat.mod_eq_of_lt hlt]

theorem readWasmWord_write_same (mem : WasmMem) (ea : Nat) (v : U64)
    (hb : ea + 8 ≤ mem.bytes.size) :
    readWasmWord (writeWasmWord mem ea v) ea = v := by
  have hsize : (writeWasmWord mem ea v).bytes.size = mem.bytes.size :=
    writeWasmWord_size mem ea v hb
  unfold readWasmWord
  rw [loadBytesNat_8_eq (writeWasmWord mem ea v) ea (by omega)]
  unfold writeWasmWord
  rw [storeBytesNat_8_eq mem ea v.toNat hb]
  dsimp only
  simp only [array_getD_set!, array_size_set!, show ea + 0 < mem.bytes.size by omega,
    show ea + 1 < mem.bytes.size by omega, show ea + 2 < mem.bytes.size by omega,
    show ea + 3 < mem.bytes.size by omega, show ea + 4 < mem.bytes.size by omega,
    show ea + 5 < mem.bytes.size by omega, show ea + 6 < mem.bytes.size by omega,
    show ea + 7 < mem.bytes.size by omega]
  have hne : ∀ a b : Nat, a ≠ b → ea + a ≠ ea + b := fun a b h heq => h (Nat.add_left_cancel heq)
  simp only [hne 0 7 (by decide), hne 0 6 (by decide), hne 0 5 (by decide), hne 0 4 (by decide),
    hne 0 3 (by decide), hne 0 2 (by decide), hne 0 1 (by decide),
    hne 1 7 (by decide), hne 1 6 (by decide), hne 1 5 (by decide), hne 1 4 (by decide),
    hne 1 3 (by decide), hne 1 2 (by decide),
    hne 2 7 (by decide), hne 2 6 (by decide), hne 2 5 (by decide), hne 2 4 (by decide),
    hne 2 3 (by decide),
    hne 3 7 (by decide), hne 3 6 (by decide), hne 3 5 (by decide), hne 3 4 (by decide),
    hne 4 7 (by decide), hne 4 6 (by decide), hne 4 5 (by decide),
    hne 5 7 (by decide), hne 5 6 (by decide), hne 6 7 (by decide),
    ↓reduceIte, uint8_ofNat_mod256_toNat]
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  rw [BitVec.toNat_ofNat]
  have hrecon :
      (((((((v.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256 * 256 +
             v.toNat / 256 / 256 / 256 / 256 / 256 / 256 % 256) * 256 +
             v.toNat / 256 / 256 / 256 / 256 / 256 % 256) * 256 +
             v.toNat / 256 / 256 / 256 / 256 % 256) * 256 +
             v.toNat / 256 / 256 / 256 % 256) * 256 +
             v.toNat / 256 / 256 % 256) * 256 +
             v.toNat / 256 % 256) * 256 +
             v.toNat % 256) = v.toNat := by omega
  rw [hrecon, Nat.mod_eq_of_lt hv]

theorem readWasmWord_write_disjoint (mem : WasmMem) (ea ea' : Nat) (v : U64)
    (hb : ea + 8 ≤ mem.bytes.size) (hb' : ea' + 8 ≤ mem.bytes.size)
    (hdisj : ea' + 8 ≤ ea ∨ ea + 8 ≤ ea') :
    readWasmWord (writeWasmWord mem ea v) ea' = readWasmWord mem ea' := by
  have hsize : (writeWasmWord mem ea v).bytes.size = mem.bytes.size :=
    writeWasmWord_size mem ea v hb
  unfold readWasmWord
  rw [loadBytesNat_8_eq (writeWasmWord mem ea v) ea' (by omega),
      loadBytesNat_8_eq mem ea' hb']
  unfold writeWasmWord
  rw [storeBytesNat_8_eq mem ea v.toNat hb]
  dsimp only
  have hget : ∀ j : Nat, j < 8 →
      ((((((((mem.bytes.set! (ea + 0) (UInt8.ofNat (v.toNat % 256))).set!
        (ea + 1) (UInt8.ofNat ((v.toNat / 256) % 256))).set!
        (ea + 2) (UInt8.ofNat ((v.toNat / 256 / 256) % 256))).set!
        (ea + 3) (UInt8.ofNat ((v.toNat / 256 / 256 / 256) % 256))).set!
        (ea + 4) (UInt8.ofNat ((v.toNat / 256 / 256 / 256 / 256) % 256))).set!
        (ea + 5) (UInt8.ofNat ((v.toNat / 256 / 256 / 256 / 256 / 256) % 256))).set!
        (ea + 6) (UInt8.ofNat ((v.toNat / 256 / 256 / 256 / 256 / 256 / 256) % 256))).set!
        (ea + 7) (UInt8.ofNat ((v.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256) % 256))).getD (ea' + j) 0 =
      mem.bytes.getD (ea' + j) 0 := by
    intro j hj
    simp only [array_getD_set!, array_size_set!,
      show ea + 0 < mem.bytes.size by omega, show ea + 1 < mem.bytes.size by omega,
      show ea + 2 < mem.bytes.size by omega, show ea + 3 < mem.bytes.size by omega,
      show ea + 4 < mem.bytes.size by omega, show ea + 5 < mem.bytes.size by omega,
      show ea + 6 < mem.bytes.size by omega, show ea + 7 < mem.bytes.size by omega]
    have hne : ∀ k : Nat, k < 8 → ea' + j ≠ ea + k := by intro k hk; omega
    simp only [hne 7 (by decide), hne 6 (by decide), hne 5 (by decide), hne 4 (by decide),
      hne 3 (by decide), hne 2 (by decide), hne 1 (by decide), hne 0 (by decide), ↓reduceIte]
  rw [hget 7 (by decide), hget 6 (by decide), hget 5 (by decide), hget 4 (by decide),
      hget 3 (by decide), hget 2 (by decide), hget 1 (by decide), hget 0 (by decide)]

theorem loadBytesNat_8_eq_readWasmWord (mem : WasmMem) (ea : Nat) (hb : ea + 8 ≤ mem.bytes.size) :
    ∃ raw, mem.loadBytesNat ea 8 = .ok raw ∧ BitVec.ofNat 64 raw = readWasmWord mem ea := by
  unfold readWasmWord
  rw [loadBytesNat_8_eq mem ea hb]
  exact ⟨_, rfl, rfl⟩

private theorem wasmMem_empty_size (p : Nat) :
    (WasmMem.empty p).bytes.size = p * WASM_PAGE_SIZE := by
  unfold WasmMem.empty
  exact Array.size_replicate

private theorem wasmMem_empty_getD (p k : Nat) :
    (WasmMem.empty p).bytes.getD k 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?]
  unfold WasmMem.empty
  rw [Array.getElem?_replicate]
  split <;> rfl

private theorem readWasmWord_eq_of_load_zero (mem : WasmMem) (ea : Nat)
    (h : mem.loadBytesNat ea 8 = .ok 0) : readWasmWord mem ea = 0#64 := by
  unfold readWasmWord
  rw [h]

private theorem loadBytesNat_empty_zero (p ea : Nat) (hb : ea + 8 ≤ p * WASM_PAGE_SIZE) :
    (WasmMem.empty p).loadBytesNat ea 8 = .ok 0 := by
  rw [loadBytesNat_8_eq (WasmMem.empty p) ea (by rw [wasmMem_empty_size]; exact hb)]
  simp only [wasmMem_empty_getD, show (0 : UInt8).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]

theorem readWasmWord_empty_pages (p ea : Nat) (hb : ea + 8 ≤ p * WASM_PAGE_SIZE) :
    readWasmWord (WasmMem.empty p) ea = 0#64 :=
  readWasmWord_eq_of_load_zero (WasmMem.empty p) ea (loadBytesNat_empty_zero p ea hb)

theorem readWasmWord_empty (ea : Nat) (hb : ea + 8 ≤ WASM_MEM_BYTES) :
    readWasmWord (WasmMem.empty WASM_PAGES) ea = 0#64 :=
  readWasmWord_empty_pages WASM_PAGES ea hb

private theorem writeWasmWordsAux_props (ws : List U64) :
    ∀ (start : Nat) (mem : WasmMem),
      start + ws.length ≤ MAX_ARRAY_LEN →
      mem.pages = WASM_PAGES →
      mem.bytes.size = WASM_MEM_BYTES →
      (writeWasmWordsAux start ws mem).pages = WASM_PAGES ∧
      (writeWasmWordsAux start ws mem).bytes.size = WASM_MEM_BYTES ∧
      (∀ k, k < MAX_ARRAY_LEN →
        readWasmWord (writeWasmWordsAux start ws mem) (WASM_IN_BASE + 8 * k) =
          if start ≤ k ∧ k < start + ws.length then ws.getD (k - start) 0#64
          else readWasmWord mem (WASM_IN_BASE + 8 * k)) ∧
      (∀ ea, WASM_OUT_BASE ≤ ea → ea + 8 ≤ WASM_MEM_BYTES →
        readWasmWord (writeWasmWordsAux start ws mem) ea = readWasmWord mem ea) := by
  induction ws with
  | nil =>
      intro start mem _ hp hsz
      refine ⟨hp, hsz, fun k _ => ?_, fun ea _ _ => rfl⟩
      have hnot : ¬ (start ≤ k ∧ k < start + ([] : List U64).length) := by simp
      simp only [writeWasmWordsAux, hnot, ↓reduceIte]
  | cons w rest ih =>
      intro start mem hlen hp hsz
      have hstartLt : start < MAX_ARRAY_LEN := by simp at hlen; omega
      have hb0 : WASM_IN_BASE + 8 * start + 8 ≤ mem.bytes.size := by
        unfold WASM_IN_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega
      let mem1 := writeWasmWord mem (WASM_IN_BASE + 8 * start) w
      have hp1 : mem1.pages = WASM_PAGES := by
        simpa [mem1, hp] using writeWasmWord_pages mem (WASM_IN_BASE + 8 * start) w hb0
      have hsz1 : mem1.bytes.size = WASM_MEM_BYTES := by
        simpa [mem1, hsz] using writeWasmWord_size mem (WASM_IN_BASE + 8 * start) w hb0
      obtain ⟨hpF, hszF, hinF, houtF⟩ := ih (start + 1) mem1 (by simp at hlen; omega) hp1 hsz1
      refine ⟨hpF, hszF, fun k hk => ?_, fun ea hea1 hea2 => ?_⟩
      · have hstep := hinF k hk
        change readWasmWord (writeWasmWordsAux (start + 1) rest mem1) (WASM_IN_BASE + 8 * k) = _
        rw [hstep]
        by_cases hks : k = start
        · subst hks
          have h1 : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
          have h2 : k ≤ k ∧ k < k + (w :: rest).length := by simp
          simp only [h1, h2, ↓reduceIte, Nat.sub_self, List.getD_cons_zero]
          exact readWasmWord_write_same mem (WASM_IN_BASE + 8 * k) w hb0
        · by_cases hlt : start + 1 ≤ k ∧ k < start + 1 + rest.length
          · have h2 : start ≤ k ∧ k < start + (w :: rest).length := by simp; omega
            simp only [hlt, h2]
            have hsub : k - start = (k - (start + 1)) + 1 := by omega
            rw [hsub]; simp
          · have h2 : ¬ (start ≤ k ∧ k < start + (w :: rest).length) := by simp; omega
            simp only [hlt, h2, ↓reduceIte]
            apply readWasmWord_write_disjoint mem (WASM_IN_BASE + 8 * start) (WASM_IN_BASE + 8 * k) w hb0
            · unfold WASM_IN_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega
            · omega
      · change readWasmWord (writeWasmWordsAux (start + 1) rest mem1) ea = _
        rw [houtF ea hea1 hea2]
        apply readWasmWord_write_disjoint mem (WASM_IN_BASE + 8 * start) ea w hb0 (by omega)
        unfold WASM_IN_BASE WASM_OUT_BASE MAX_ARRAY_LEN at *; omega

theorem initWasmMemForIR_props (inp : IRInput) (hlen : inp.inWords.length ≤ MAX_ARRAY_LEN) :
    (initWasmMemForIR inp).pages = WASM_PAGES ∧
    (initWasmMemForIR inp).bytes.size = WASM_MEM_BYTES ∧
    (∀ k, k < MAX_ARRAY_LEN →
      readWasmWord (initWasmMemForIR inp) (WASM_IN_BASE + 8 * k) = inp.inWords.getD k 0#64) ∧
    (∀ ea, WASM_OUT_BASE ≤ ea → ea + 8 ≤ WASM_MEM_BYTES →
      readWasmWord (initWasmMemForIR inp) ea = 0#64) := by
  have hsz0 : (WasmMem.empty WASM_PAGES).bytes.size = WASM_MEM_BYTES :=
    wasmMem_empty_size WASM_PAGES
  obtain ⟨hp, hsz, hin, hout⟩ :=
    writeWasmWordsAux_props inp.inWords 0 (WasmMem.empty WASM_PAGES) (by omega) rfl hsz0
  refine ⟨hp, hsz, fun k hk => ?_, fun ea h1 h2 => ?_⟩
  · have h := hin k hk
    change readWasmWord (writeWasmWordsAux 0 inp.inWords (WasmMem.empty WASM_PAGES)) (WASM_IN_BASE + 8 * k) = _
    rw [h]
    by_cases hkl : k < inp.inWords.length
    · simp [hkl]
    · have hnot : ¬ (0 ≤ k ∧ k < 0 + inp.inWords.length) := by omega
      simp only [hnot, ↓reduceIte]
      rw [readWasmWord_empty (WASM_IN_BASE + 8 * k) (by unfold WASM_IN_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega),
          list_getD_eq_default inp.inWords 0#64 (by omega)]
  · change readWasmWord (writeWasmWordsAux 0 inp.inWords (WasmMem.empty WASM_PAGES)) ea = 0#64
    rw [hout ea h1 h2]
    exact readWasmWord_empty ea h2

/-! ============================================================================
    2. Pure Lean Wasm Compiler (`compileIRToWasm`) & Arithmetic Guard Combinators
    ============================================================================ -/

/-- Branchless total unsigned 64-bit division guard:
    - If `rhs == 0`, computes `0 /u 1 = 0` (ZERO Wasm `intDivByZero` trap!).
    - If `rhs != 0`, computes `lhs /u rhs` with the EXACT operands `(lhs, rhs)` and ZERO branches! -/
def compileSafeDivU (lhs rhs : Slot) : List Instr :=
  [ .i64_const 0#64, .local_get lhs, .local_get rhs, .i64_eqz, .select
  , .i64_const 1#64, .local_get rhs, .local_get rhs, .i64_eqz, .select
  , .i64_div_u ]

/-- Branchless total unsigned 64-bit remainder guard:
    - If `rhs == 0`, computes `0 %u 1 = 0` (ZERO Wasm `intDivByZero` trap!).
    - If `rhs != 0`, computes `lhs %u rhs` with the EXACT operands `(lhs, rhs)` and ZERO branches! -/
def compileSafeRemU (lhs rhs : Slot) : List Instr :=
  [ .i64_const 0#64, .local_get lhs, .local_get rhs, .i64_eqz, .select
  , .i64_const 1#64, .local_get rhs, .local_get rhs, .i64_eqz, .select
  , .i64_rem_u ]

/-- Branchless total signed 64-bit division guard preventing BOTH `rhs == 0` (`intDivByZero`)
    AND `lhs == INT64_MIN && rhs == -1` (`intOverflow`) Wasm traps:
    - If `rhs == 0`, returns `0#64`.
    - If `lhs == INT64_MIN && rhs == -1`, divides by `1#64` returning `INT64_MIN` (wrapping, trap-free).
    - Otherwise returns `wasmDivS64 lhs rhs` identically. -/
def compileSafeDivS (lhs rhs : Slot) : List Instr :=
  -- Push `0#64` first (`v1` for final `select`), then `lhs`, then safe divisor
  -- `safeB := (rhs == 0 || (lhs == INT64_MIN && rhs == -1)) ? 1 : rhs`,
  -- then `i64.div_s` (`v2 = raw`), then `(rhs == 0)` (`c`), then `select` -> `b == 0 ? 0 : raw`!
  [ .i64_const 0#64
  , .local_get lhs
  , .i64_const 1#64
  , .local_get rhs
  , .local_get rhs, .i64_eqz
  , .local_get lhs, .i64_const INT64_MIN_BV, .i64_eq
  , .local_get rhs, .i64_const NEG1_64_BV, .i64_eq
  , .i32_and
  , .i32_or
  , .select
  , .i64_div_s
  , .local_get rhs, .i64_eqz
  , .select ]

/-- Branchless total signed 64-bit remainder guard preventing `rhs == 0` (`intDivByZero`). -/
def compileSafeRemS (lhs rhs : Slot) : List Instr :=
  [ .i64_const 0#64, .local_get lhs, .local_get rhs, .i64_eqz, .select
  , .i64_const 1#64, .local_get rhs, .local_get rhs, .i64_eqz, .select
  , .i64_rem_s ]

/-- Compile an `IRBinOp` writing its `i64` result into local `dst`.
    Uses branchless divisor-zero guards on `divu` and `remu`. -/
def compileBinOp (dst : Slot) (op : IRBinOp) (lhs rhs : Slot) : List Instr :=
  match op with
  | .add    => [.local_get lhs, .local_get rhs, .i64_add, .local_set dst]
  | .sub    => [.local_get lhs, .local_get rhs, .i64_sub, .local_set dst]
  | .mul    => [.local_get lhs, .local_get rhs, .i64_mul, .local_set dst]
  | .divu   => compileSafeDivU lhs rhs ++ [.local_set dst]
  | .remu   => compileSafeRemU lhs rhs ++ [.local_set dst]
  | .bitAnd => [.local_get lhs, .local_get rhs, .i64_and, .local_set dst]
  | .bitOr  => [.local_get lhs, .local_get rhs, .i64_or, .local_set dst]
  | .bitXor => [.local_get lhs, .local_get rhs, .i64_xor, .local_set dst]
  | .shl    => [.local_get lhs, .local_get rhs, .i64_shl, .local_set dst]
  | .shr    => [.local_get lhs, .local_get rhs, .i64_shr_u, .local_set dst]
  | .eq     => [.local_get lhs, .local_get rhs, .i64_eq, .i64_extend_i32_u, .local_set dst]
  | .ne     => [.local_get lhs, .local_get rhs, .i64_ne, .i64_extend_i32_u, .local_set dst]
  | .ult    => [.local_get lhs, .local_get rhs, .i64_lt_u, .i64_extend_i32_u, .local_set dst]
  | .ule    => [.local_get lhs, .local_get rhs, .i64_le_u, .i64_extend_i32_u, .local_set dst]
  | .ugt    => [.local_get lhs, .local_get rhs, .i64_gt_u, .i64_extend_i32_u, .local_set dst]
  | .uge    => [.local_get lhs, .local_get rhs, .i64_ge_u, .i64_extend_i32_u, .local_set dst]

/-- Write `(status, reply, effCount)` header to `WASM_RET_BASE` and return `reply`. -/
def compileReturnLocal (status : U64) (valSlot : Slot) : List Instr :=
  [ .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .i64_const status, .i64_store (i64MemArg 0)
  , .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .local_get valSlot, .i64_store (i64MemArg 8)
  , .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .local_get EFF_COUNT_LOCAL, .i64_store (i64MemArg 16)
  , .local_get valSlot
  , .return_ ]

/-- Write `(status, constReply, effCount)` header to `WASM_RET_BASE` and return `constReply`. -/
def compileReturnConst (status reply : U64) : List Instr :=
  [ .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .i64_const status, .i64_store (i64MemArg 0)
  , .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .i64_const reply, .i64_store (i64MemArg 8)
  , .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .local_get EFF_COUNT_LOCAL, .i64_store (i64MemArg 16)
  , .i64_const reply
  , .return_ ]

/-- Compile a structured `WrelaIR.IRStmt` into stack-neutral `wasm_int` instructions. -/
noncomputable def compileStmt (mode : IRMode) : IRStmt → List Instr
  | .nop => []
  | .seq s1 s2 => compileStmt mode s1 ++ compileStmt mode s2
  | .assignConst dst val => [.i64_const val, .local_set dst]
  | .assignMov dst src => [.local_get src, .local_set dst]
  | .assignBinOp dst op lhs rhs => compileBinOp dst op lhs rhs
  | .select dst cond tSrc fSrc =>
      [.local_get tSrc, .local_get fSrc, .local_get cond, .i64_const 0#64, .i64_ne, .select, .local_set dst]
  | .loadWord dst buf idx =>
      [ .local_get idx, .i32_wrap_i64, .i32_const 3#32, .i32_shl
      , .i64_load (i64MemArg (wasmBufBase buf)), .local_set dst ]
  | .storeWord buf idx val =>
      [ .local_get idx, .i32_wrap_i64, .i32_const 3#32, .i32_shl
      , .local_get val, .i64_store (i64MemArg (wasmWriteBufBase buf)) ]
  | .emitEffect tag a0 a1 a2 =>
      [ .local_get EFF_COUNT_LOCAL, .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_tee EFF_ADDR_LOCAL
      , .local_get tag, .i64_store (i64MemArg WASM_EFFECT_BASE)
      , .local_get EFF_ADDR_LOCAL, .local_get a0, .i64_store (i64MemArg (WASM_EFFECT_BASE + 8))
      , .local_get EFF_ADDR_LOCAL, .local_get a1, .i64_store (i64MemArg (WASM_EFFECT_BASE + 16))
      , .local_get EFF_ADDR_LOCAL, .local_get a2, .i64_store (i64MemArg (WASM_EFFECT_BASE + 24))
      , .local_get EFF_COUNT_LOCAL, .i64_const 1#64, .i64_add, .local_set EFF_COUNT_LOCAL ]
  | .ifThenElse cond tBody eBody =>
      [ .local_get cond, .i64_const 0#64, .i64_ne
      , .if_ .empty (compileStmt mode tBody) (some (compileStmt mode eBody)) ]
  | .whileLoop _ cond body =>
      [ .loop .empty
          [ .local_get cond, .i64_const 0#64, .i64_ne
          , .if_ .empty (compileStmt mode body ++ [.br 1]) none ] ]
  | .returnOk val => compileReturnLocal 1#64 val
  | .returnReject err =>
      match mode with
      | .pure    => compileReturnConst 0#64 0#64
      | .machine => compileReturnLocal 0#64 err

/-- Fallthrough epilogue: writes `(0, 0, effCount)` to `WASM_RET_BASE` and leaves `0#64` on stack. -/
def compileEpilogue : List Instr :=
  [ .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .i64_const 0#64, .i64_store (i64MemArg 0)
  , .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .i64_const 0#64, .i64_store (i64MemArg 8)
  , .i32_const (BitVec.ofNat 32 WASM_RET_BASE), .local_get EFF_COUNT_LOCAL, .i64_store (i64MemArg 16)
  , .i64_const 0#64 ]

/-- Complete instruction sequence of `"wrela_entry"`. -/
noncomputable def compileProgBody (prog : IRProg) : List Instr :=
  compileStmt prog.mode prog.body ++ compileEpilogue

/-- Function body of `"wrela_entry"` (`12` `i64` locals for slots `5..15` + `effCount`, plus `1` `i32` scratch). -/
noncomputable def compileFuncBody (prog : IRProg) : FuncBody where
  locals := [{ count := 12, ty := .i64 }, { count := 1, ty := .i32 }]
  body   := compileProgBody prog

/-- Entry function signature `(i64, i64, i64, i64, i64) -> (i64)`. -/
def wrelaEntryType : FuncType where
  params  := [.i64, .i64, .i64, .i64, .i64]
  results := [.i64]

/-- Top-level pure Lean compiler `IRProg → WasmModule` targeting `wasm_int`. -/
noncomputable def compileIRToWasm (prog : IRProg) : WasmModule where
  types   := [wrelaEntryType]
  funcs   := [0]
  memory  := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }
  exports := [ { name := "memory", desc := .mem 0 }
             , { name := "wrela_entry", desc := .func 0 } ]
  codes   := [compileFuncBody prog]

/-! ============================================================================
    3. Static Five-Axis `WasmCostVec` Upper Bound (`irWasmCostBound`)
    ============================================================================ -/

def wasmCostMax (a b : WasmCostVec) : WasmCostVec where
  alu    := max a.alu b.alu
  mem    := max a.mem b.mem
  branch := max a.branch b.branch
  mulDiv := max a.mulDiv b.mulDiv
  call   := max a.call b.call

def wasmCostScale (k : Nat) (c : WasmCostVec) : WasmCostVec where
  alu    := k * c.alu
  mem    := k * c.mem
  branch := k * c.branch
  mulDiv := k * c.mulDiv
  call   := k * c.call

theorem wasmCostVec_le_max_left (a b : WasmCostVec) : a.le (wasmCostMax a b) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
   Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem wasmCostVec_le_max_right (a b : WasmCostVec) : b.le (wasmCostMax a b) :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
   Nat.le_max_right _ _, Nat.le_max_right _ _⟩

theorem wasmCostVec_add_le_add {a b c d : WasmCostVec} (h1 : a.le c) (h2 : b.le d) :
    (a.add b).le (c.add d) :=
  ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2.1 h2.2.1,
   Nat.add_le_add h1.2.2.1 h2.2.2.1, Nat.add_le_add h1.2.2.2.1 h2.2.2.2.1,
   Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2⟩

theorem wasmCostScale_zero (c : WasmCostVec) : wasmCostScale 0 c = WasmCostVec.zero := by
  cases c; simp [wasmCostScale, WasmCostVec.zero]

theorem wasmCostScale_succ (k : Nat) (c : WasmCostVec) :
    wasmCostScale (k + 1) c = c.add (wasmCostScale k c) := by
  cases c
  simp only [wasmCostScale, WasmCostVec.add, WasmCostVec.mk.injEq]
  exact ⟨by rw [Nat.succ_mul, Nat.add_comm], by rw [Nat.succ_mul, Nat.add_comm],
         by rw [Nat.succ_mul, Nat.add_comm], by rw [Nat.succ_mul, Nat.add_comm],
         by rw [Nat.succ_mul, Nat.add_comm]⟩

def compileBinOpWasmCost : IRBinOp → WasmCostVec
  | .mul => { alu := 3, mulDiv := 1 }
  | .divu | .remu => { alu := 11, mulDiv := 1 }
  | .eq | .ne | .ult | .ule | .ugt | .uge => { alu := 5 }
  | _ => { alu := 4 }

noncomputable def compileStmtWasmCostBound (mode : IRMode) : IRStmt → WasmCostVec
  | .nop => WasmCostVec.zero
  | .seq s1 s2 => (compileStmtWasmCostBound mode s1).add (compileStmtWasmCostBound mode s2)
  | .assignConst _ _ => { alu := 2 }
  | .assignMov _ _ => { alu := 2 }
  | .assignBinOp _ op _ _ => compileBinOpWasmCost op
  | .select _ _ _ _ => { alu := 7 }
  | .loadWord _ _ _ => { alu := 5, mem := 1 }
  | .storeWord _ _ _ => { alu := 5, mem := 1 }
  | .emitEffect _ _ _ _ => { alu := 16, mem := 4 }
  | .ifThenElse _ t e =>
      WasmCostVec.add { alu := 3, branch := 1 }
        (wasmCostMax (compileStmtWasmCostBound mode t) (compileStmtWasmCostBound mode e))
  | .whileLoop bound _ body =>
      WasmCostVec.add { alu := 3, branch := 2 }
        (wasmCostScale bound
          (WasmCostVec.add { alu := 3, branch := 2 } (compileStmtWasmCostBound mode body)))
  | .returnOk _ => { alu := 7, mem := 3, branch := 1 }
  | .returnReject _ => { alu := 7, mem := 3, branch := 1 }

/-- Static 5-axis Wasm cost vector upper bound for executing `compileIRToWasm prog`. -/
noncomputable def progWasmCostVec (prog : IRProg) : WasmCostVec :=
  (compileStmtWasmCostBound prog.mode prog.body).add { alu := 7, mem := 3 }

/-- Parameterized five-axis `WasmCostBound` structure using `WrelaCore.Semantics.BudgetExpr`. -/
structure WasmCostBound where
  alu    : BudgetExpr := {}
  mem    : BudgetExpr := {}
  branch : BudgetExpr := {}
  mulDiv : BudgetExpr := {}
  call   : BudgetExpr := {}
  deriving DecidableEq, BEq, Repr

def WasmCostBound.eval (b : WasmCostBound) (n : Nat) : WasmCostVec where
  alu    := b.alu.eval n
  mem    := b.mem.eval n
  branch := b.branch.eval n
  mulDiv := b.mulDiv.eval n
  call   := b.call.eval n

/-- Certified five-axis `WasmCostBound` for any compiled `IRProg`. -/
noncomputable def irWasmCostBound (prog : IRProg) : WasmCostBound :=
  let c := progWasmCostVec prog
  { alu    := { constVal := c.alu }
    mem    := { constVal := c.mem }
    branch := { constVal := c.branch }
    mulDiv := { constVal := c.mulDiv }
    call   := { constVal := c.call } }

theorem irWasmCostBound_eval (prog : IRProg) (n : Nat) :
    (irWasmCostBound prog).eval n = progWasmCostVec prog := by
  simp [irWasmCostBound, WasmCostBound.eval, BudgetExpr.eval, ceilDiv]

/-- Static upper bound on Wasm execution steps (`fuel`) needed for any terminating
    execution of `compileStmt mode stmt`. -/
noncomputable def compileStmtWasmFuelBound : IRStmt → Nat
  | .nop => 0
  | .seq s1 s2 => compileStmtWasmFuelBound s1 + compileStmtWasmFuelBound s2
  | .assignConst _ _ => 2
  | .assignMov _ _ => 2
  | .assignBinOp _ _ _ _ => 12
  | .select _ _ _ _ => 7
  | .loadWord _ _ _ => 6
  | .storeWord _ _ _ => 6
  | .emitEffect _ _ _ _ => 20
  | .ifThenElse _ t e => 5 + max (compileStmtWasmFuelBound t) (compileStmtWasmFuelBound e)
  | .whileLoop bound _ body => 7 + bound * (5 + compileStmtWasmFuelBound body)
  | .returnOk _ => 11
  | .returnReject _ => 11

/-- Static upper bound on Wasm `fuel` needed to run `compileIRToWasm prog` to completion. -/
noncomputable def progWasmFuelBound (prog : IRProg) : Nat :=
  compileStmtWasmFuelBound prog.body + 12

/-- Pure deterministic replay of the compiled Wasm observation trace and cost vector
    from an IR statement, starting effect count, starting cost, and remaining IR event
    stream (returning `(didHalt, effLen', cost', wasmEvts, remainingIrEvts)`).
    Because every `IRStmt` is prefix-free on `List IRObsEvent`, this lifts IR-level
    observation equality directly to literal Wasm `WasmObsTrace` and `WasmCostVec` equality! -/
noncomputable def replayWasmObsOfStmt (mode : IRMode) :
    IRStmt → Nat → WasmCostVec → List IRObsEvent →
    Option (Bool × Nat × WasmCostVec × List WasmObsEvent × List IRObsEvent)
  | .nop, effN, cost, evs => some (false, effN, cost, [], evs)
  | .seq s1 s2, effN, cost, evs =>
      match replayWasmObsOfStmt mode s1 effN cost evs with
      | none => none
      | some (true, eff1, c1, w1, rest1) => some (true, eff1, c1, w1, rest1)
      | some (false, eff1, c1, w1, rest1) =>
          match replayWasmObsOfStmt mode s2 eff1 c1 rest1 with
          | none => none
          | some (h2, eff2, c2, w2, rest2) => some (h2, eff2, c2, w1 ++ w2, rest2)
  | .assignConst _ _, effN, cost, evs => some (false, effN, cost.add { alu := 2 }, [], evs)
  | .assignMov _ _, effN, cost, evs => some (false, effN, cost.add { alu := 2 }, [], evs)
  | .assignBinOp _ op _ _, effN, cost, evs =>
      match op with
      | .divu =>
          match evs with
          | .divRem false a b :: rest =>
              some (false, effN, cost.add (compileBinOpWasmCost .divu),
                [.divRem64 false false a b], rest)
          | _ => none
      | .remu =>
          match evs with
          | .divRem true a b :: rest =>
              some (false, effN, cost.add (compileBinOpWasmCost .remu),
                [.divRem64 false true a b], rest)
          | _ => none
      | _ => some (false, effN, cost.add (compileBinOpWasmCost op), [], evs)
  | .select _ _ _ _, effN, cost, evs => some (false, effN, cost.add { alu := 7 }, [], evs)
  | .loadWord _ _ _, effN, cost, evs =>
      match evs with
      | .memLoad b k :: rest =>
          some (false, effN, cost.add { alu := 5, mem := 1 },
            [.memLoad (wasmBufBase b + 8 * k) 8], rest)
      | _ => none
  | .storeWord _ _ _, effN, cost, evs =>
      match evs with
      | .memStore b k :: rest =>
          some (false, effN, cost.add { alu := 5, mem := 1 },
            [.memStore (wasmWriteBufBase b + 8 * k) 8], rest)
      | _ => none
  | .emitEffect _ _ _ _, effN, cost, evs =>
      match evs with
      | .effect _ :: rest =>
          let base := WASM_EFFECT_BASE + 32 * effN
          some (false, effN + 1, cost.add { alu := 16, mem := 4 },
            [.memStore base 8, .memStore (base + 8) 8,
             .memStore (base + 16) 8, .memStore (base + 24) 8], rest)
      | _ => none
  | .ifThenElse _ t e, effN, cost, evs =>
      match evs with
      | .branch true :: rest =>
          match replayWasmObsOfStmt mode t effN (cost.add { alu := 3, branch := 1 }) rest with
          | none => none
          | some (h, eff', c', w', rest') =>
              some (h, eff', c', [.branch true] ++ w', rest')
      | .branch false :: rest =>
          match replayWasmObsOfStmt mode e effN (cost.add { alu := 3, branch := 1 }) rest with
          | none => none
          | some (h, eff', c', w', rest') =>
              some (h, eff', c', [.branch false] ++ w', rest')
      | _ => none
  | .whileLoop bound _ body, effN, cost, evs =>
      replayWhile (replayWasmObsOfStmt mode body) bound effN (cost.add { branch := 1 }) evs
  | .returnOk _, effN, cost, evs =>
      let cost' := cost.add { alu := 7, mem := 3, branch := 1 }
      some (true, effN, cost',
        [.memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
         .memStore (WASM_RET_BASE + 16) 8, .ret, .halt cost'], evs)
  | .returnReject _, effN, cost, evs =>
      let cost' := cost.add { alu := 7, mem := 3, branch := 1 }
      some (true, effN, cost',
        [.memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
         .memStore (WASM_RET_BASE + 16) 8, .ret, .halt cost'], evs)
where
  replayWhile (f : Nat → WasmCostVec → List IRObsEvent →
      Option (Bool × Nat × WasmCostVec × List WasmObsEvent × List IRObsEvent)) :
      Nat → Nat → WasmCostVec → List IRObsEvent →
      Option (Bool × Nat × WasmCostVec × List WasmObsEvent × List IRObsEvent)
    | 0, effN, cost, .branch false :: rest =>
        some (false, effN, cost.add { alu := 3, branch := 1 }, [.branch false], rest)
    | 0, _, _, _ => none
    | _ + 1, effN, cost, .branch false :: rest =>
        some (false, effN, cost.add { alu := 3, branch := 1 }, [.branch false], rest)
    | fuel + 1, effN, cost, .branch true :: rest =>
        match f effN (cost.add { alu := 3, branch := 1 }) rest with
        | none => none
        | some (true, eff1, c1, w1, rest1) =>
            some (true, eff1, c1, [.branch true] ++ w1, rest1)
        | some (false, eff1, c1, w1, rest1) =>
            match replayWhile f fuel eff1 (c1.add { branch := 1 }) rest1 with
            | none => none
            | some (h2, eff2, c2, w2, rest2) =>
                some (h2, eff2, c2, (([.branch true] ++ w1) ++ [.br 1]) ++ w2, rest2)
    | _ + 1, _, _, _ => none

/-- Program-level deterministic Wasm observation/cost replay from `List IRObsEvent`. -/
noncomputable def replayWasmObsOfProg (prog : IRProg) (irEvts : List IRObsEvent) :
    Option (WasmCostVec × List WasmObsEvent) :=
  match replayWasmObsOfStmt prog.mode prog.body 0 WasmCostVec.zero irEvts with
  | some (true, _, cost', wEvts, []) => some (cost', wEvts)
  | some (false, _, cost1, w1, []) =>
      let cost' := cost1.add { alu := 7, mem := 3 }
      some (cost', w1 ++ [.memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
                          .memStore (WASM_RET_BASE + 16) 8, .ret, .halt cost'])
  | _ => none

/-! ============================================================================
    4. Generic Encodability (`decodeModule (encodeModule m) = .ok m`) &
       Static Wasm Validation (`validateModule m = .ok ⟨m⟩`)
    ============================================================================ -/

private theorem instrsEncodable_append {a b : List Instr}
    (ha : InstrsEncodable a) (hb : InstrsEncodable b) :
    InstrsEncodable (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih => exact ⟨ha.1, ih ha.2⟩

private theorem slot_lt_u32 {s : Slot} (hs : s < MAX_SLOTS) : s < 2 ^ 32 :=
  Nat.lt_trans hs (by decide : MAX_SLOTS < 2 ^ 32)

private theorem compileBinOp_encodable (dst : Slot) (op : IRBinOp) (lhs rhs : Slot)
    (hd : dst < MAX_SLOTS) (hl : lhs < MAX_SLOTS) (hr : rhs < MAX_SLOTS) :
    InstrsEncodable (compileBinOp dst op lhs rhs) := by
  have hd32 := slot_lt_u32 hd
  have hl32 := slot_lt_u32 hl
  have hr32 := slot_lt_u32 hr
  cases op <;> simp [compileBinOp, compileSafeDivU, compileSafeRemU,
    InstrsEncodable, Instr.Encodable, hd32, hl32, hr32]

private theorem compileStmt_encodable (mode : IRMode) :
    ∀ {s : IRStmt}, s.wfSlots → InstrsEncodable (compileStmt mode s)
  | .nop, _ => trivial
  | .seq s1 s2, ⟨h1, h2⟩ =>
      instrsEncodable_append (compileStmt_encodable mode h1) (compileStmt_encodable mode h2)
  | .assignConst dst _, hd => by
      have hd32 := slot_lt_u32 hd
      simp [compileStmt, InstrsEncodable, Instr.Encodable, hd32]
  | .assignMov dst src, ⟨hd, hs⟩ => by
      have hd32 := slot_lt_u32 hd; have hs32 := slot_lt_u32 hs
      simp [compileStmt, InstrsEncodable, Instr.Encodable, hd32, hs32]
  | .assignBinOp dst op lhs rhs, ⟨hd, hl, hr⟩ =>
      compileBinOp_encodable dst op lhs rhs hd hl hr
  | .select dst c t f, ⟨hd, hc, ht, hf⟩ => by
      have hd32 := slot_lt_u32 hd; have hc32 := slot_lt_u32 hc
      have ht32 := slot_lt_u32 ht; have hf32 := slot_lt_u32 hf
      simp [compileStmt, InstrsEncodable, Instr.Encodable, hd32, hc32, ht32, hf32]
  | .loadWord dst buf idx, ⟨hd, hi⟩ => by
      have hd32 := slot_lt_u32 hd; have hi32 := slot_lt_u32 hi
      cases buf <;> simp [compileStmt, i64MemArg, wasmBufBase, WASM_IN_BASE, WASM_OUT_BASE,
        WASM_SCRATCH_BASE, InstrsEncodable, Instr.Encodable, hd32, hi32]
  | .storeWord buf idx val, ⟨hi, hv⟩ => by
      have hi32 := slot_lt_u32 hi; have hv32 := slot_lt_u32 hv
      cases buf <;> simp [compileStmt, i64MemArg, wasmWriteBufBase, WASM_OUT_BASE,
        WASM_SCRATCH_BASE, InstrsEncodable, Instr.Encodable, hi32, hv32]
  | .emitEffect tag a0 a1 a2, ⟨ht, h0, h1, h2⟩ => by
      have ht32 := slot_lt_u32 ht; have h032 := slot_lt_u32 h0
      have h132 := slot_lt_u32 h1; have h232 := slot_lt_u32 h2
      simp [compileStmt, i64MemArg, WASM_EFFECT_BASE, EFF_COUNT_LOCAL, EFF_ADDR_LOCAL,
        InstrsEncodable, Instr.Encodable, ht32, h032, h132, h232]
  | .ifThenElse cond t e, ⟨hc, ht, he⟩ => by
      have hc32 := slot_lt_u32 hc
      exact ⟨hc32, trivial, trivial, ⟨compileStmt_encodable mode ht, compileStmt_encodable mode he⟩, trivial⟩
  | .whileLoop _ cond b, ⟨hc, hb⟩ => by
      have hc32 := slot_lt_u32 hc
      refine ⟨⟨hc32, trivial, trivial, ?_, trivial⟩, trivial⟩
      exact instrsEncodable_append (compileStmt_encodable mode hb) ⟨show (1 : Nat) < 2 ^ 32 by decide, trivial⟩
  | .returnOk val, hv => by
      have hv32 := slot_lt_u32 hv
      simp [compileStmt, compileReturnLocal, i64MemArg, EFF_COUNT_LOCAL,
        InstrsEncodable, Instr.Encodable, hv32]
  | .returnReject err, he => by
      have he32 := slot_lt_u32 he
      cases mode <;> simp [compileStmt, compileReturnLocal, compileReturnConst, i64MemArg,
        EFF_COUNT_LOCAL, InstrsEncodable, Instr.Encodable, he32]

private theorem compileEpilogue_encodable : InstrsEncodable compileEpilogue := by
  simp [compileEpilogue, i64MemArg, EFF_COUNT_LOCAL, InstrsEncodable, Instr.Encodable]

private theorem encodeU32Leb_len_le_5 (n : Nat) : (encodeU32Leb n).length ≤ 5 := by
  unfold encodeU32Leb encodeU32LebGo
  split
  · simp
  · simp only [List.length_cons]
    unfold encodeU32LebGo
    split
    · simp
    · simp only [List.length_cons]
      unfold encodeU32LebGo
      split
      · simp
      · simp only [List.length_cons]
        unfold encodeU32LebGo
        split <;> simp [encodeU32LebGo]

private theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  have h : ∀ k i acc, b.size - i = k → ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i acc hk
      rw [ByteArray.toList.loop.eq_def]
      have hge : ¬ (i < b.size) := by omega
      have hle : b.data.toList.length ≤ i := by rw [Array.length_toList, ByteArray.size_data]; omega
      simp [hge, List.drop_eq_nil_of_le hle]
    | succ k ih =>
      intro i acc hk
      rw [ByteArray.toList.loop.eq_def]
      have hlt : i < b.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) _ (by omega)]
      have hlt2 : i < b.data.toList.length := by rw [Array.length_toList, ByteArray.size_data]; omega
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      rw [List.drop_eq_getElem_cons hlt2]
      congr 1
      have hltA : i < b.data.size := by rw [ByteArray.size_data]; exact hlt
      simp only [ByteArray.get!, Array.getElem_toList]
      exact getElem!_pos b.data i hltA
  simpa [ByteArray.toList] using h b.size 0 [] (Nat.sub_zero _)

private theorem string_utf8_roundtrip (s : String) :
    String.fromUTF8? (ByteArray.mk s.toUTF8.toList.toArray) = some s := by
  have hba : ByteArray.mk s.toUTF8.toList.toArray = s.toByteArray := by
    rw [byteArray_toList_eq]; simp [String.toUTF8]
  rw [hba, String.fromUTF8?]
  simp [s.isValidUTF8, String.fromUTF8]

private theorem string_utf8_len_eq (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [byteArray_toList_eq]
  simp only [String.toUTF8, Array.length_toList, ByteArray.size_data, String.size_toByteArray]

theorem compileIRToWasm_encodable (prog : IRProg) (hwf : prog.wf)
    (hpayLen : (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 16) :
    (compileIRToWasm prog).Encodable := by
  have hfbEnc : (compileFuncBody prog).Encodable := by
    refine ⟨by simp [compileFuncBody], ?_, ?_, by omega⟩
    · intro d hd
      simp [compileFuncBody] at hd
      rcases hd with rfl | rfl <;> decide
    · exact instrsEncodable_append (compileStmt_encodable prog.mode hwf.1) compileEpilogue_encodable
  have hcodeVecLen : (encodeVec encodeFuncBody [compileFuncBody prog]).length < 2 ^ 32 := by
    simp only [encodeVec, List.length_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, encodeFuncBody, List.length_append]
    have h1 : (encodeU32Leb 1).length = 1 := rfl
    have h2 : (encodeU32Leb (encodeFuncBodyPayload (compileFuncBody prog)).length).length ≤ 5 :=
      encodeU32Leb_len_le_5 _
    omega
  have hexpSecLen : (encodeVec encodeExport (compileIRToWasm prog).exports).length < 2 ^ 32 := by
    simp only [compileIRToWasm, encodeVec, List.length_cons, List.length_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, encodeExport, encodeName, List.length_append,
      string_utf8_len_eq]
    have hm : "memory".utf8ByteSize = 6 := by decide
    have hw : "wrela_entry".utf8ByteSize = 11 := by decide
    rw [hm, hw]
    have hle1 := encodeU32Leb_len_le_5 (0 + 1 + 1)
    have hle2 := encodeU32Leb_len_le_5 6
    have hle3 := encodeU32Leb_len_le_5 0
    have hle4 := encodeU32Leb_len_le_5 11
    omega
  refine ⟨by simp [compileIRToWasm], ?_, by simp [compileIRToWasm, wrelaEntryType, encodeVec, encodeFuncType, encodeU32Leb, encodeU32LebGo, encodeValType],
    by simp [compileIRToWasm], ?_, by simp [compileIRToWasm, encodeVec, encodeU32Leb, encodeU32LebGo],
    ?_, by simp [compileIRToWasm], ?_, hexpSecLen, by simp [compileIRToWasm], ?_, hcodeVecLen⟩
  · intro ft hft; simp [compileIRToWasm] at hft; subst hft; decide
  · intro f hf; simp [compileIRToWasm] at hf; subst hf; decide
  · intro lim hlim; simp [compileIRToWasm] at hlim; subst hlim; decide
  · intro e he
    simp [compileIRToWasm] at he
    rcases he with rfl | rfl
    · exact ⟨by rw [string_utf8_len_eq]; decide, by decide, string_utf8_roundtrip "memory"⟩
    · exact ⟨by rw [string_utf8_len_eq]; decide, by decide, string_utf8_roundtrip "wrela_entry"⟩
  · intro fb hfb; simp [compileIRToWasm] at hfb; subst hfb; exact hfbEnc

/-- Concrete local types array of `"wrela_entry"`: 17 `i64`s followed by 1 `i32`. -/
private def entryLocalTypes : Array ValType :=
  (wrelaEntryType.params ++ List.replicate 12 ValType.i64 ++ List.replicate 1 ValType.i32).toArray

private theorem expandLocalTypes_entry :
    expandLocalTypes wrelaEntryType.params (compileFuncBody prog).locals = .ok entryLocalTypes := by
  rfl

private theorem entryLocalTypes_slot {s : Slot} (hs : s < MAX_SLOTS) :
    entryLocalTypes[s]? = some .i64 := by
  unfold MAX_SLOTS at hs
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => exact absurd hs (by exact Nat.not_lt.mpr (Nat.le_add_left 16 n))

private theorem entryLocalTypes_effCount : entryLocalTypes[EFF_COUNT_LOCAL]? = some .i64 := rfl
private theorem entryLocalTypes_effAddr  : entryLocalTypes[EFF_ADDR_LOCAL]?  = some .i32 := rfl

private theorem validateInstrs_append (m : WasmModule) (locs : Array ValType)
    (st st1 st2 : ValState) (xs ys : List Instr)
    (h1 : validateInstrs m locs st xs = .ok st1)
    (h2 : validateInstrs m locs st1 ys = .ok st2) :
    validateInstrs m locs st (xs ++ ys) = .ok st2 := by
  induction xs generalizing st with
  | nil =>
      simp only [validateInstrs, Except.ok.injEq] at h1
      subst h1; exact h2
  | cons i rest ih =>
      simp only [List.cons_append, validateInstrs] at h1 ⊢
      cases hi : validateInstr m locs st i with
      | error e => simp [hi, bind, Except.bind] at h1
      | ok sm =>
          simp only [hi, bind, Except.bind] at h1 ⊢
          exact ih sm h1

private theorem popValExpect_pushVal_gen (vs : List (Option ValType)) (fr : CtrlFrame)
    (rest : List CtrlFrame) (t : ValType) (hge : fr.height ≤ vs.length) :
    ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
      .ok (some t, { vals := vs, ctrls := fr :: rest }) := by
  have hne : ((vs.length + 1) == fr.height) = false := by simp; omega
  have hteq : (t == t) = true := by cases t <;> rfl
  simp [ValState.popValExpect, ValState.popVal, hne, hteq, bind, Except.bind, pure, Except.pure]

private theorem popVal_pushVal_gen (vs : List (Option ValType)) (fr : CtrlFrame)
    (rest : List CtrlFrame) (t : ValType) (hge : fr.height ≤ vs.length) :
    ValState.popVal { vals := some t :: vs, ctrls := fr :: rest } =
      .ok (some t, { vals := vs, ctrls := fr :: rest }) := by
  have hne : ((vs.length + 1) == fr.height) = false := by simp; omega
  simp [ValState.popVal, hne]

private theorem validate_compileBinOp (m : WasmModule) (vs : List (Option ValType))
    (fr : CtrlFrame) (rest : List CtrlFrame)
    (dst : Slot) (op : IRBinOp) (lhs rhs : Slot)
    (hd : dst < MAX_SLOTS) (hl : lhs < MAX_SLOTS) (hr : rhs < MAX_SLOTS)
    (hge : fr.height ≤ vs.length) :
    validateInstrs m entryLocalTypes { vals := vs, ctrls := fr :: rest } (compileBinOp dst op lhs rhs) =
      .ok { vals := vs, ctrls := fr :: rest } := by
  have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
      .ok (some t, { vals := vs, ctrls := fr :: rest }) :=
    fun t => popValExpect_pushVal_gen vs fr rest t hge
  have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
      .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) :=
    fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
  have hpop2 : ∀ t a b, ValState.popValExpect { vals := some t :: a :: b :: vs, ctrls := fr :: rest } (some t) =
      .ok (some t, { vals := a :: b :: vs, ctrls := fr :: rest }) :=
    fun t a b => popValExpect_pushVal_gen (a :: b :: vs) fr rest t (by simp; omega)
  have hpop3 : ∀ t a b c, ValState.popValExpect { vals := some t :: a :: b :: c :: vs, ctrls := fr :: rest } (some t) =
      .ok (some t, { vals := a :: b :: c :: vs, ctrls := fr :: rest }) :=
    fun t a b c => popValExpect_pushVal_gen (a :: b :: c :: vs) fr rest t (by simp; omega)
  have hpopV1 : ∀ t a, ValState.popVal { vals := some t :: a :: vs, ctrls := fr :: rest } =
      .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) :=
    fun t a => popVal_pushVal_gen (a :: vs) fr rest t (by simp; omega)
  have hpopV2 : ∀ t a b, ValState.popVal { vals := some t :: a :: b :: vs, ctrls := fr :: rest } =
      .ok (some t, { vals := a :: b :: vs, ctrls := fr :: rest }) :=
    fun t a b => popVal_pushVal_gen (a :: b :: vs) fr rest t (by simp; omega)
  cases op <;> (
    simp only [compileBinOp, compileSafeDivU, compileSafeRemU, List.cons_append, List.nil_append,
      validateInstrs, validateInstr, validateBinOp, validateUnOp, ValState.pushVal,
      entryLocalTypes_slot hd, entryLocalTypes_slot hl, entryLocalTypes_slot hr,
      hpop0, hpop1, hpop2, hpop3, hpopV1, hpopV2,
      bind, Except.bind, pure, Except.pure])

/-- Generic validation invariant for `compileStmt`: every well-formed statement validates cleanly
    on ANY `ValState` whose active frame has `vals.length = frame.height`, preserving the stack
    height and control frame structure (potentially setting `unreachable := true` after `return_`). -/
private theorem validate_compileStmt (m : WasmModule) (hmemMod : m.memory = some { minPages := WASM_PAGES, maxPages := WASM_PAGES }) (mode : IRMode) :
    ∀ (s : IRStmt) (_hs : s.wfSlots) (vs : List (Option ValType)) (fr : CtrlFrame) (rest : List CtrlFrame),
      vs.length = fr.height →
      ((fr :: rest).getLast? = some { kind := .func, endTypes := [.i64], height := 0, unreachable := false } ∨
       (fr :: rest).getLast? = some { kind := .func, endTypes := [.i64], height := 0, unreachable := true }) →
      ∃ u', validateInstrs m entryLocalTypes { vals := vs, ctrls := fr :: rest } (compileStmt mode s) =
        .ok { vals := vs, ctrls := { fr with unreachable := u' } :: rest }
  | .nop, _, vs, fr, rest, _, _ => ⟨fr.unreachable, rfl⟩
  | .seq s1 s2, ⟨h1, h2⟩, vs, fr, rest, hlen, hlast => by
      obtain ⟨u1, hv1⟩ := validate_compileStmt m hmemMod mode s1 h1 vs fr rest hlen hlast
      have hlast1 : ({ fr with unreachable := u1 } :: rest).getLast? =
          some { kind := .func, endTypes := [.i64], height := 0, unreachable := false } ∨
          ({ fr with unreachable := u1 } :: rest).getLast? =
          some { kind := .func, endTypes := [.i64], height := 0, unreachable := true } := by
        cases rest with
        | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast ⊢
            rcases hlast with h | h <;> (rw [h]; cases u1 <;> simp)
        | cons r rs => simpa using hlast
      obtain ⟨u2, hv2⟩ := validate_compileStmt m hmemMod mode s2 h2 vs { fr with unreachable := u1 } rest hlen hlast1
      exact ⟨u2, validateInstrs_append _ _ _ _ _ _ _ hv1 hv2⟩
  | .assignConst dst val, hd, vs, fr, rest, hlen, _ => by
      refine ⟨fr.unreachable, ?_⟩
      simp only [compileStmt, validateInstrs, validateInstr, ValState.pushVal,
        entryLocalTypes_slot hd, popValExpect_pushVal_gen vs fr rest .i64 (by omega),
        bind, Except.bind, pure, Except.pure]
  | .assignMov dst src, ⟨hd, hs⟩, vs, fr, rest, hlen, _ => by
      refine ⟨fr.unreachable, ?_⟩
      simp only [compileStmt, validateInstrs, validateInstr, ValState.pushVal,
        entryLocalTypes_slot hd, entryLocalTypes_slot hs,
        popValExpect_pushVal_gen vs fr rest .i64 (by omega),
        bind, Except.bind, pure, Except.pure]
  | .assignBinOp dst op lhs rhs, ⟨hd, hl, hr⟩, vs, fr, rest, hlen, _ =>
      ⟨fr.unreachable, validate_compileBinOp _ vs fr rest dst op lhs rhs hd hl hr (by omega)⟩
  | .select dst c t f, ⟨hd, hc, ht, hf⟩, vs, fr, rest, hlen, _ => by
      refine ⟨fr.unreachable, ?_⟩
      have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := vs, ctrls := fr :: rest }) := fun t => popValExpect_pushVal_gen vs fr rest t (by omega)
      have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      have hpop2 : ∀ t a b, ValState.popValExpect { vals := some t :: a :: b :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: b :: vs, ctrls := fr :: rest }) := fun t a b => popValExpect_pushVal_gen (a :: b :: vs) fr rest t (by simp; omega)
      have hpop3 : ∀ t a b c, ValState.popValExpect { vals := some t :: a :: b :: c :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: b :: c :: vs, ctrls := fr :: rest }) := fun t a b c => popValExpect_pushVal_gen (a :: b :: c :: vs) fr rest t (by simp; omega)
      have hpopV1 : ∀ t a, ValState.popVal { vals := some t :: a :: vs, ctrls := fr :: rest } =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popVal_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      simp only [compileStmt, validateInstrs, validateInstr, validateBinOp, ValState.pushVal,
        entryLocalTypes_slot hd, entryLocalTypes_slot hc, entryLocalTypes_slot ht, entryLocalTypes_slot hf,
        hpop0, hpop2, hpop3, hpopV1, bind, Except.bind, pure, Except.pure]
  | .loadWord dst buf idx, ⟨hd, hi⟩, vs, fr, rest, hlen, _ => by
      refine ⟨fr.unreachable, ?_⟩
      have hmem : checkMemOp m (i64MemArg (wasmBufBase buf)) 3 = .ok () := by
        simp [checkMemOp, hmemMod, i64MemArg]
      have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := vs, ctrls := fr :: rest }) := fun t => popValExpect_pushVal_gen vs fr rest t (by omega)
      have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      simp only [compileStmt, validateInstrs, validateInstr, validateUnOp, validateBinOp, validateLoad,
        ValState.pushVal, entryLocalTypes_slot hd, entryLocalTypes_slot hi, hmem,
        hpop0, hpop1, bind, Except.bind, pure, Except.pure]
  | .storeWord buf idx val, ⟨hi, hv⟩, vs, fr, rest, hlen, _ => by
      refine ⟨fr.unreachable, ?_⟩
      have hmem : checkMemOp m (i64MemArg (wasmWriteBufBase buf)) 3 = .ok () := by
        simp [checkMemOp, hmemMod, i64MemArg]
      have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := vs, ctrls := fr :: rest }) := fun t => popValExpect_pushVal_gen vs fr rest t (by omega)
      have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      simp only [compileStmt, validateInstrs, validateInstr, validateUnOp, validateBinOp, validateStore,
        ValState.pushVal, entryLocalTypes_slot hi, entryLocalTypes_slot hv, hmem,
        hpop0, hpop1, bind, Except.bind, pure, Except.pure]
  | .emitEffect tag a0 a1 a2, ⟨ht, h0, h1, h2⟩, vs, fr, rest, hlen, _ => by
      refine ⟨fr.unreachable, ?_⟩
      have hmem : ∀ off, checkMemOp m (i64MemArg off) 3 = .ok () := fun _ => by
        simp [checkMemOp, hmemMod, i64MemArg]
      have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := vs, ctrls := fr :: rest }) := fun t => popValExpect_pushVal_gen vs fr rest t (by omega)
      have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      simp only [compileStmt, validateInstrs, validateInstr, validateUnOp, validateBinOp, validateStore,
        ValState.pushVal, entryLocalTypes_effCount, entryLocalTypes_effAddr,
        entryLocalTypes_slot ht, entryLocalTypes_slot h0, entryLocalTypes_slot h1, entryLocalTypes_slot h2,
        hmem, hpop0, hpop1, bind, Except.bind, pure, Except.pure]
  | .ifThenElse cond t e, ⟨hc, ht, he⟩, vs, fr, rest, hlen, hlast => by
      refine ⟨fr.unreachable, ?_⟩
      let ifFr : CtrlFrame := { kind := .if_, endTypes := [], height := vs.length, unreachable := false }
      have hlastPush : (ifFr :: fr :: rest).getLast? =
          some { kind := .func, endTypes := [.i64], height := 0, unreachable := false } ∨
          (ifFr :: fr :: rest).getLast? =
          some { kind := .func, endTypes := [.i64], height := 0, unreachable := true } := by
        simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨ut, hvt⟩ := validate_compileStmt m hmemMod mode t ht vs ifFr (fr :: rest) rfl hlastPush
      obtain ⟨ue, hve⟩ := validate_compileStmt m hmemMod mode e he vs ifFr (fr :: rest) rfl hlastPush
      have hpopT : ValState.popCtrl { vals := vs, ctrls := { ifFr with unreachable := ut } :: fr :: rest } =
          .ok ({ ifFr with unreachable := ut }, { vals := vs, ctrls := fr :: rest }) := by
        simp [ValState.popCtrl, ValState.popVals, ifFr, bind, Except.bind, pure, Except.pure]
      have hpopE : ValState.popCtrl { vals := vs, ctrls := { ifFr with unreachable := ue } :: fr :: rest } =
          .ok ({ ifFr with unreachable := ue }, { vals := vs, ctrls := fr :: rest }) := by
        simp [ValState.popCtrl, ValState.popVals, ifFr, bind, Except.bind, pure, Except.pure]
      simp only [compileStmt, validateInstrs, validateInstr, validateBinOp, BlockType.resultTypes,
        ValState.pushVal, ValState.pushCtrl, entryLocalTypes_slot hc,
        bind, Except.bind, pure, Except.pure]
      rw [popValExpect_pushVal_gen _ fr rest .i64 (by simp; omega)]; dsimp only
      rw [popValExpect_pushVal_gen _ fr rest .i64 (by omega)]; dsimp only
      rw [popValExpect_pushVal_gen _ fr rest .i32 (by omega)]; dsimp only
      rw [show ({ vals := vs, ctrls := { kind := .if_, endTypes := [], height := vs.length, unreachable := false } :: fr :: rest } : ValState) =
            { vals := vs, ctrls := ifFr :: fr :: rest } from rfl, hvt]; dsimp only
      rw [hpopT]; dsimp only
      rw [show ({ vals := vs, ctrls := { kind := .if_, endTypes := [], height := vs.length, unreachable := false } :: fr :: rest } : ValState) =
            { vals := vs, ctrls := ifFr :: fr :: rest } from rfl, hve]; dsimp only
      rw [hpopE]; rfl
  | .whileLoop _ cond body, ⟨hc, hb⟩, vs, fr, rest, hlen, hlast => by
      refine ⟨fr.unreachable, ?_⟩
      let loopFr : CtrlFrame := { kind := .loop, endTypes := [], height := vs.length, unreachable := false }
      let ifFr : CtrlFrame := { kind := .if_, endTypes := [], height := vs.length, unreachable := false }
      have hlastIf : (ifFr :: loopFr :: fr :: rest).getLast? =
          some { kind := .func, endTypes := [.i64], height := 0, unreachable := false } ∨
          (ifFr :: loopFr :: fr :: rest).getLast? =
          some { kind := .func, endTypes := [.i64], height := 0, unreachable := true } := by
        simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨ub, hvb⟩ := validate_compileStmt m hmemMod mode body hb vs ifFr (loopFr :: fr :: rest) rfl hlastIf
      have hbr1 : validateInstrs m entryLocalTypes
          { vals := vs, ctrls := { ifFr with unreachable := ub } :: loopFr :: fr :: rest } [.br 1] =
          .ok { vals := vs, ctrls := { ifFr with unreachable := true } :: loopFr :: fr :: rest } := by
        simp [validateInstrs, validateInstr, CtrlFrame.labelTypes, loopFr, ValState.popVals,
          ValState.markUnreachable, ifFr, bind, Except.bind, pure, Except.pure]
      have hbodyAndBr := validateInstrs_append _ _ _ _ _ _ _ hvb hbr1
      have hpopIf : ValState.popCtrl { vals := vs, ctrls := { ifFr with unreachable := true } :: loopFr :: fr :: rest } =
          .ok ({ ifFr with unreachable := true }, { vals := vs, ctrls := loopFr :: fr :: rest }) := by
        simp [ValState.popCtrl, ValState.popVals, ifFr, bind, Except.bind, pure, Except.pure]
      have hpopLoop : ValState.popCtrl { vals := vs, ctrls := loopFr :: fr :: rest } =
          .ok (loopFr, { vals := vs, ctrls := fr :: rest }) := by
        simp [ValState.popCtrl, ValState.popVals, loopFr, bind, Except.bind, pure, Except.pure]
      simp only [compileStmt, validateInstrs, validateInstr, validateBinOp, BlockType.resultTypes,
        ValState.pushVal, ValState.pushCtrl, entryLocalTypes_slot hc,
        bind, Except.bind, pure, Except.pure]
      rw [show ({ kind := .loop, endTypes := [], height := vs.length, unreachable := false } : CtrlFrame) = loopFr from rfl]
      rw [popValExpect_pushVal_gen _ loopFr (fr :: rest) .i64 (by simp [loopFr])]; dsimp only
      rw [popValExpect_pushVal_gen _ loopFr (fr :: rest) .i64 (by simp [loopFr])]; dsimp only
      rw [popValExpect_pushVal_gen _ loopFr (fr :: rest) .i32 (by simp [loopFr])]; dsimp only
      rw [show ({ kind := .if_, endTypes := [], height := vs.length, unreachable := false } : CtrlFrame) = ifFr from rfl, hbodyAndBr]; dsimp only
      rw [hpopIf]; dsimp only
      simp only [ifFr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hpopLoop]; rfl
  | .returnOk val, hv, vs, fr, rest, hlen, hlast => by
      refine ⟨true, ?_⟩
      have hmem : ∀ off, checkMemOp m (i64MemArg off) 3 = .ok () := fun _ => by
        simp [checkMemOp, hmemMod, i64MemArg]
      have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := vs, ctrls := fr :: rest }) := fun t => popValExpect_pushVal_gen vs fr rest t (by omega)
      have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      simp only [compileStmt, compileReturnLocal, validateInstrs, validateInstr, validateStore,
        ValState.pushVal, entryLocalTypes_slot hv, entryLocalTypes_effCount, hmem,
        hpop0, hpop1, bind, Except.bind, pure, Except.pure]
      rcases hlast with hl | hl <;> (
        simp only [hl, ValState.popVals, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.foldlM_cons, List.foldlM_nil, hpop0, bind, Except.bind, pure, Except.pure]
        simp [ValState.markUnreachable, hlen])
  | .returnReject err, he, vs, fr, rest, hlen, hlast => by
      refine ⟨true, ?_⟩
      have hmem : ∀ off, checkMemOp m (i64MemArg off) 3 = .ok () := fun _ => by
        simp [checkMemOp, hmemMod, i64MemArg]
      have hpop0 : ∀ t, ValState.popValExpect { vals := some t :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := vs, ctrls := fr :: rest }) := fun t => popValExpect_pushVal_gen vs fr rest t (by omega)
      have hpop1 : ∀ t a, ValState.popValExpect { vals := some t :: a :: vs, ctrls := fr :: rest } (some t) =
          .ok (some t, { vals := a :: vs, ctrls := fr :: rest }) := fun t a => popValExpect_pushVal_gen (a :: vs) fr rest t (by simp; omega)
      cases mode with
      | pure =>
          simp only [compileStmt, compileReturnConst, validateInstrs, validateInstr, validateStore,
            ValState.pushVal, entryLocalTypes_effCount, hmem, hpop0, hpop1, bind, Except.bind, pure, Except.pure]
          rcases hlast with hl | hl <;> (
            simp only [hl, ValState.popVals, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.foldlM_cons, List.foldlM_nil, hpop0, bind, Except.bind, pure, Except.pure]
            simp [ValState.markUnreachable, hlen])
      | machine =>
          simp only [compileStmt, compileReturnLocal, validateInstrs, validateInstr, validateStore,
            ValState.pushVal, entryLocalTypes_slot he, entryLocalTypes_effCount, hmem,
            hpop0, hpop1, bind, Except.bind, pure, Except.pure]
          rcases hlast with hl | hl <;> (
            simp only [hl, ValState.popVals, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.foldlM_cons, List.foldlM_nil, hpop0, bind, Except.bind, pure, Except.pure]
            simp [ValState.markUnreachable, hlen])

/-- Every well-formed `IRProg` compiles to a statically valid `wasm_int` module (unconditionally!). -/
theorem compileIRToWasm_valid (prog : IRProg) (hwf : prog.wf) :
    validateModule (compileIRToWasm prog) = .ok ⟨compileIRToWasm prog⟩ := by
  let m := compileIRToWasm prog
  let f0 : CtrlFrame := { kind := .func, endTypes := [.i64], height := 0, unreachable := false }
  obtain ⟨u1, hvBody⟩ := validate_compileStmt m rfl prog.mode prog.body hwf.1 [] f0 [] rfl (Or.inl rfl)
  let f1 : CtrlFrame := { f0 with unreachable := u1 }
  have hmem : ∀ off, checkMemOp m (i64MemArg off) 3 = .ok () := fun _ => by
    simp [m, checkMemOp, compileIRToWasm, i64MemArg]
  have hpop0 : ∀ t, ValState.popValExpect { vals := [some t], ctrls := [f1] } (some t) =
      .ok (some t, { vals := [], ctrls := [f1] }) := fun t => popValExpect_pushVal_gen [] f1 [] t (by simp [f1, f0])
  have hpop1 : ∀ t a, ValState.popValExpect { vals := [some t, a], ctrls := [f1] } (some t) =
      .ok (some t, { vals := [a], ctrls := [f1] }) := fun t a => popValExpect_pushVal_gen [a] f1 [] t (by simp [f1, f0])
  have hvEpi : validateInstrs m entryLocalTypes { vals := [], ctrls := [f1] } compileEpilogue =
      .ok { vals := [some .i64], ctrls := [f1] } := by
    simp only [compileEpilogue, validateInstrs, validateInstr, validateStore, ValState.pushVal,
      entryLocalTypes_effCount, hmem, hpop0, hpop1, bind, Except.bind, pure, Except.pure]
  have hvAll := validateInstrs_append m entryLocalTypes { vals := [], ctrls := [f0] }
    { vals := [], ctrls := [f1] } { vals := [some .i64], ctrls := [f1] }
    (compileStmt prog.mode prog.body) compileEpilogue hvBody hvEpi
  have hpopEnd : ValState.popCtrl { vals := [some .i64], ctrls := [f1] } =
      .ok (f1, { vals := [], ctrls := [] }) := by
    simp only [ValState.popCtrl, ValState.popVals, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure, f1, f0]
    rw [popValExpect_pushVal_gen [] { kind := .func, endTypes := [.i64], height := 0, unreachable := u1 } [] .i64 (by simp)]
    rfl
  have hvFunc : validateFunc m 0 (compileFuncBody prog) = .ok () := by
    unfold validateFunc
    change (do let locals ← expandLocalTypes wrelaEntryType.params (compileFuncBody prog).locals
               let stEnd ← validateInstrs m locals { vals := [], ctrls := [f0] } (compileProgBody prog)
               let _ ← stEnd.popCtrl
               return ()) = .ok ()
    rw [expandLocalTypes_entry]
    simp only [bind, Except.bind, compileProgBody, hvAll, hpopEnd]
    rfl
  unfold validateModule
  simp only [compileIRToWasm, MAX_WASM_PAGES, checkUniqueExports, validateExport, validateFuncList,
    List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.forIn_cons, List.forIn_nil,
    show ¬ (1 ≤ (0 : Nat)) by decide, show ¬ (WASM_PAGES > WASM_PAGES) by decide,
    show ¬ (WASM_PAGES > 1024) by decide, List.contains_nil, List.contains_cons, beq_iff_eq,
    show ¬ ("wrela_entry" = "memory") by decide, Bool.or_false,
    show ((0 : Nat) == 0 && (some { minPages := WASM_PAGES, maxPages := WASM_PAGES } : Option MemLimits).isSome) = true by decide,
    show (0 : Nat) < 1 by decide,
    bind, Except.bind, pure, Except.pure]
  rw [show validateFunc
        { types := [wrelaEntryType], funcs := [0], memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
          exports := [{ name := "memory", desc := ExportDesc.mem 0 }, { name := "wrela_entry", desc := ExportDesc.func 0 }],
          codes := [compileFuncBody prog] }
        0 (compileFuncBody prog) = .ok () from hvFunc]

/-- **Generic Theorem #1 (`compileIRToWasm_encodable_and_valid`)**:
    Every compiled well-formed `IRProg` (within the 32-bit Wasm section size bound)
    passes canonical binary encode/decode round-trip AND static `wasm_int` validation! -/
theorem compileIRToWasm_encodable_and_valid (prog : IRProg) (hwf : prog.wf)
    (hpayLen : (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 16) :
    decodeModule (encodeModule (compileIRToWasm prog)) = .ok (compileIRToWasm prog) ∧
    validateModule (compileIRToWasm prog) = .ok ⟨compileIRToWasm prog⟩ :=
  ⟨decodeModule_encodeModule (compileIRToWasm prog) (compileIRToWasm_encodable prog hwf hpayLen),
   compileIRToWasm_valid prog hwf⟩

/-! ============================================================================
    5. Multi-Step Execution Combinators (`StepsTo`, `StepsHalt`) &
       Observation Projection (`projectWasmObs`)
    ============================================================================ -/

/-- Exact `n`-step non-halting observed execution relation for `stepWasmObs`. -/
inductive StepsTo (m : WasmModule) : Nat → ExecState → ExecState → List WasmObsEvent → Prop where
  | refl (st : ExecState) : StepsTo m 0 st st []
  | step {n : Nat} {st0 st1 st2 : ExecState} {e1 e2 : List WasmObsEvent} :
      stepWasmObs m st0 = .cont st1 e1 →
      StepsTo m n st1 st2 e2 →
      StepsTo m (n + 1) st0 st2 (e1 ++ e2)

/-- Exact `n`-step halting observed execution relation for `stepWasmObs`. -/
inductive StepsHalt (m : WasmModule) :
    Nat → ExecState → List Val → WasmMem → WasmCostVec → List WasmObsEvent → Prop where
  | halt {st : ExecState} {vals : List Val} {mem : WasmMem} {cost : WasmCostVec}
      {ev : List WasmObsEvent} :
      stepWasmObs m st = .halt vals mem cost ev →
      StepsHalt m 1 st vals mem cost ev
  | step {n : Nat} {st0 st1 : ExecState} {vals : List Val} {mem : WasmMem} {cost : WasmCostVec}
      {e1 e2 : List WasmObsEvent} :
      stepWasmObs m st0 = .cont st1 e1 →
      StepsHalt m n st1 vals mem cost e2 →
      StepsHalt m (n + 1) st0 vals mem cost (e1 ++ e2)

theorem StepsTo.single {m : WasmModule} {st0 st1 : ExecState} {ev : List WasmObsEvent}
    (h : stepWasmObs m st0 = .cont st1 ev) : StepsTo m 1 st0 st1 ev := by
  simpa using StepsTo.step h (StepsTo.refl st1)

theorem StepsTo.trans {m : WasmModule} {n1 n2 : Nat} {st0 st1 st2 : ExecState}
    {e1 e2 : List WasmObsEvent}
    (h1 : StepsTo m n1 st0 st1 e1) (h2 : StepsTo m n2 st1 st2 e2) :
    StepsTo m (n1 + n2) st0 st2 (e1 ++ e2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
      rw [Nat.add_right_comm, List.append_assoc]
      exact StepsTo.step hs (ih h2)

theorem StepsTo.transHalt {m : WasmModule} {n1 n2 : Nat} {st0 st1 : ExecState}
    {vals : List Val} {mem : WasmMem} {cost : WasmCostVec} {e1 e2 : List WasmObsEvent}
    (h1 : StepsTo m n1 st0 st1 e1) (h2 : StepsHalt m n2 st1 vals mem cost e2) :
    StepsHalt m (n1 + n2) st0 vals mem cost (e1 ++ e2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
      rw [Nat.add_right_comm, List.append_assoc]
      exact StepsHalt.step hs (ih h2)

theorem StepsHalt.runWasmObsAux_eq {m : WasmModule} {n : Nat} {st : ExecState}
    {vals : List Val} {mem : WasmMem} {cost : WasmCostVec} {obs : List WasmObsEvent}
    (h : StepsHalt m n st vals mem cost obs) :
    ∀ (fuel : Nat) (revObs : List WasmObsEvent), n ≤ fuel →
      runWasmObsAux m fuel st revObs = .ok vals mem cost (revObs.reverse ++ obs) := by
  induction h with
  | halt hh =>
      intro fuel revObs hle
      cases fuel with
      | zero => omega
      | succ fuel' =>
          simp [runWasmObsAux, hh]
  | step hs _ ih =>
      intro fuel revObs hle
      cases fuel with
      | zero => omega
      | succ fuel' =>
          simp only [runWasmObsAux, hs]
          rw [ih fuel' _ (by omega)]
          simp [List.append_assoc]

theorem StepsHalt.runWasmObs_eq {m : WasmModule} {n : Nat} {st : ExecState}
    {vals : List Val} {mem : WasmMem} {cost : WasmCostVec} {obs : List WasmObsEvent}
    (h : StepsHalt m n st vals mem cost obs) {fuel : Nat} (hle : n ≤ fuel) :
    runWasmObs m fuel st = .ok vals mem cost obs := by
  simpa [runWasmObs] using h.runWasmObsAux_eq fuel [] hle

/-- Classify a Wasm 8-byte linear-memory read address into an IR buffer and word index. -/
def classifyWasmReadAddr (ea : Nat) : Option (IRMemBuf × Nat) :=
  if WASM_IN_BASE ≤ ea ∧ ea < WASM_IN_BASE + 8 * MAX_ARRAY_LEN ∧ (ea - WASM_IN_BASE) % 8 = 0 then
    some (.inBuf, (ea - WASM_IN_BASE) / 8)
  else if WASM_OUT_BASE ≤ ea ∧ ea < WASM_OUT_BASE + 8 * MAX_ARRAY_LEN ∧ (ea - WASM_OUT_BASE) % 8 = 0 then
    some (.outBuf, (ea - WASM_OUT_BASE) / 8)
  else if WASM_SCRATCH_BASE ≤ ea ∧ ea < WASM_SCRATCH_BASE + 8 * MAX_ARRAY_LEN ∧ (ea - WASM_SCRATCH_BASE) % 8 = 0 then
    some (.scratchBuf, (ea - WASM_SCRATCH_BASE) / 8)
  else
    none

/-- Classify a Wasm 8-byte linear-memory write address into an IR write buffer and word index. -/
def classifyWasmWriteAddr (ea : Nat) : Option (IRWriteBuf × Nat) :=
  if WASM_OUT_BASE ≤ ea ∧ ea < WASM_OUT_BASE + 8 * MAX_ARRAY_LEN ∧ (ea - WASM_OUT_BASE) % 8 = 0 then
    some (.outBuf, (ea - WASM_OUT_BASE) / 8)
  else if WASM_SCRATCH_BASE ≤ ea ∧ ea < WASM_SCRATCH_BASE + 8 * MAX_ARRAY_LEN ∧ (ea - WASM_SCRATCH_BASE) % 8 = 0 then
    some (.scratchBuf, (ea - WASM_SCRATCH_BASE) / 8)
  else
    none

/-- Classify a Wasm 8-byte store committing the 4th word (`+24`) of an emitted `EffectRecord`. -/
def classifyWasmEffectCommitAddr (ea : Nat) : Option Nat :=
  if WASM_EFFECT_BASE + 24 ≤ ea ∧ ea < WASM_EFFECT_BASE + 32 * MAX_EFFECTS ∧
      (ea - WASM_EFFECT_BASE) % 32 = 24 then
    some ((ea - WASM_EFFECT_BASE) / 32)
  else
    none

/-- Project a single `WasmObsEvent` to an optional portable `IRObsEvent`.
    Structural control markers (`br`, `ret`, `halt`), return-header stores (`WASM_RET_BASE`),
    and non-commit effect payload stores (`+0/+8/+16`) project to `none`. -/
def projectWasmObsEvent (memFinal : WasmMem) : WasmObsEvent → Option IRObsEvent
  | .branch taken => some (.branch taken)
  | .memLoad ea 8 =>
      match classifyWasmReadAddr ea with
      | some (buf, k) => some (.memLoad buf k)
      | none          => none
  | .memStore ea 8 =>
      match classifyWasmWriteAddr ea with
      | some (buf, k) => some (.memStore buf k)
      | none =>
          match classifyWasmEffectCommitAddr ea with
          | some idx => some (.effect (readWasmEffectAt memFinal idx))
          | none     => none
  | .divRem64 false isRem lhs rhs => some (.divRem isRem lhs rhs)
  | _ => none

/-- Project a complete Wasm execution trace to portable IR-level `List IRObsEvent`. -/
def projectWasmObs (memFinal : WasmMem) (evts : List WasmObsEvent) : List IRObsEvent :=
  evts.filterMap (projectWasmObsEvent memFinal)

@[simp] theorem projectWasmObs_nil (mem : WasmMem) : projectWasmObs mem [] = [] := rfl

theorem projectWasmObs_append (mem : WasmMem) (a b : List WasmObsEvent) :
    projectWasmObs mem (a ++ b) = projectWasmObs mem a ++ projectWasmObs mem b := by
  simp [projectWasmObs]

private theorem classifyWasmReadAddr_buf (buf : IRMemBuf) (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    classifyWasmReadAddr (wasmBufBase buf + 8 * k) = some (buf, k) := by
  unfold MAX_ARRAY_LEN at hk
  cases buf with
  | inBuf =>
      unfold classifyWasmReadAddr wasmBufBase WASM_IN_BASE MAX_ARRAY_LEN
      have hc : 0x212000 ≤ 0x212000 + 8 * k ∧ 0x212000 + 8 * k < 0x212000 + 8 * 1024 ∧ (0x212000 + 8 * k - 0x212000) % 8 = 0 := by omega
      simp only [hc, and_self, ↓reduceIte]; congr 1; congr 1; omega
  | outBuf =>
      unfold classifyWasmReadAddr wasmBufBase WASM_IN_BASE WASM_OUT_BASE MAX_ARRAY_LEN
      have h1 : ¬ (0x212000 ≤ 0x214000 + 8 * k ∧ 0x214000 + 8 * k < 0x212000 + 8 * 1024 ∧ (0x214000 + 8 * k - 0x212000) % 8 = 0) := by omega
      have h2 : 0x214000 ≤ 0x214000 + 8 * k ∧ 0x214000 + 8 * k < 0x214000 + 8 * 1024 ∧ (0x214000 + 8 * k - 0x214000) % 8 = 0 := by omega
      simp only [h1, h2, and_self, ↓reduceIte]; congr 1; congr 1; omega
  | scratchBuf =>
      unfold classifyWasmReadAddr wasmBufBase WASM_IN_BASE WASM_OUT_BASE WASM_SCRATCH_BASE MAX_ARRAY_LEN
      have h1 : ¬ (0x212000 ≤ 0x218000 + 8 * k ∧ 0x218000 + 8 * k < 0x212000 + 8 * 1024 ∧ (0x218000 + 8 * k - 0x212000) % 8 = 0) := by omega
      have h2 : ¬ (0x214000 ≤ 0x218000 + 8 * k ∧ 0x218000 + 8 * k < 0x214000 + 8 * 1024 ∧ (0x218000 + 8 * k - 0x214000) % 8 = 0) := by omega
      have h3 : 0x218000 ≤ 0x218000 + 8 * k ∧ 0x218000 + 8 * k < 0x218000 + 8 * 1024 ∧ (0x218000 + 8 * k - 0x218000) % 8 = 0 := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte]; congr 1; congr 1; omega

private theorem classifyWasmWriteAddr_buf (buf : IRWriteBuf) (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    classifyWasmWriteAddr (wasmWriteBufBase buf + 8 * k) = some (buf, k) := by
  unfold MAX_ARRAY_LEN at hk
  cases buf with
  | outBuf =>
      unfold classifyWasmWriteAddr wasmWriteBufBase WASM_OUT_BASE MAX_ARRAY_LEN
      have h1 : 0x214000 ≤ 0x214000 + 8 * k ∧ 0x214000 + 8 * k < 0x214000 + 8 * 1024 ∧ (0x214000 + 8 * k - 0x214000) % 8 = 0 := by omega
      simp only [h1, and_self, ↓reduceIte]; congr 1; congr 1; omega
  | scratchBuf =>
      unfold classifyWasmWriteAddr wasmWriteBufBase WASM_OUT_BASE WASM_SCRATCH_BASE MAX_ARRAY_LEN
      have h1 : ¬ (0x214000 ≤ 0x218000 + 8 * k ∧ 0x218000 + 8 * k < 0x214000 + 8 * 1024 ∧ (0x218000 + 8 * k - 0x214000) % 8 = 0) := by omega
      have h2 : 0x218000 ≤ 0x218000 + 8 * k ∧ 0x218000 + 8 * k < 0x218000 + 8 * 1024 ∧ (0x218000 + 8 * k - 0x218000) % 8 = 0 := by omega
      simp only [h1, h2, and_self, ↓reduceIte]; congr 1; congr 1; omega

private theorem classifyWasmWriteAddr_eff (idx off : Nat) (hidx : idx < MAX_EFFECTS) (hoff : off ≤ 24) :
    classifyWasmWriteAddr (WASM_EFFECT_BASE + 32 * idx + off) = none := by
  unfold MAX_EFFECTS at hidx
  unfold classifyWasmWriteAddr WASM_EFFECT_BASE WASM_OUT_BASE WASM_SCRATCH_BASE MAX_ARRAY_LEN
  split
  · omega
  · split
    · omega
    · rfl

private theorem classifyWasmWriteAddr_ret (off : Nat) (hoff : off ≤ 16) :
    classifyWasmWriteAddr (WASM_RET_BASE + off) = none := by
  unfold classifyWasmWriteAddr WASM_RET_BASE WASM_OUT_BASE WASM_SCRATCH_BASE MAX_ARRAY_LEN
  split
  · omega
  · split
    · omega
    · rfl

private theorem classifyWasmEffectCommitAddr_ret (off : Nat) (hoff : off ≤ 16) :
    classifyWasmEffectCommitAddr (WASM_RET_BASE + off) = none := by
  unfold classifyWasmEffectCommitAddr WASM_RET_BASE WASM_EFFECT_BASE MAX_EFFECTS
  split
  · omega
  · rfl

private theorem classifyWasmEffectCommitAddr_noncommit (idx off : Nat)
    (hidx : idx < MAX_EFFECTS) (hoff : off = 0 ∨ off = 8 ∨ off = 16) :
    classifyWasmEffectCommitAddr (WASM_EFFECT_BASE + 32 * idx + off) = none := by
  unfold MAX_EFFECTS at hidx
  unfold classifyWasmEffectCommitAddr WASM_EFFECT_BASE MAX_EFFECTS
  split
  · rcases hoff with rfl | rfl | rfl <;> omega
  · rfl

private theorem classifyWasmEffectCommitAddr_commit (idx : Nat) (hidx : idx < MAX_EFFECTS) :
    classifyWasmEffectCommitAddr (WASM_EFFECT_BASE + 32 * idx + 24) = some idx := by
  unfold MAX_EFFECTS at hidx
  unfold classifyWasmEffectCommitAddr WASM_EFFECT_BASE MAX_EFFECTS
  have hcond : 0x216000 + 24 ≤ 0x216000 + 32 * idx + 24 ∧
      0x216000 + 32 * idx + 24 < 0x216000 + 32 * 64 ∧
      (0x216000 + 32 * idx + 24 - 0x216000) % 32 = 24 := by omega
  simp only [hcond, and_self, ↓reduceIte]
  congr 1; omega

/-! ============================================================================
    6. Simulation Invariant (`WasmRel`), Arithmetic Guard Proofs, and
       Generic Compositional Lowering Theorem (`compileIRToWasm_simulates`)
    ============================================================================ -/

/-- State coupling invariant between `WrelaIR.IRState` and a live `Wasm` execution frame/memory. -/
structure WasmRel (ir : IRState) (cf : CallFrame) (mem : WasmMem) : Prop where
  locals_size : cf.locals.size = WASM_TOTAL_LOCALS
  slots_eq    : ∀ s, s < MAX_SLOTS → cf.locals[s]? = some (.i64 (ir.slots s))
  eff_cnt_eq  : cf.locals[EFF_COUNT_LOCAL]? = some (.i64 (BitVec.ofNat 64 ir.effects.length))
  eff_cnt_le  : ir.effects.length ≤ MAX_EFFECTS
  res_arity   : cf.resultArity = 1
  mem_pages   : mem.pages = WASM_PAGES
  mem_size    : mem.bytes.size = WASM_MEM_BYTES
  in_eq       : ∀ k, k < MAX_ARRAY_LEN → readWasmWord mem (WASM_IN_BASE + 8 * k) = ir.inMem k
  out_eq      : ∀ k, k < MAX_ARRAY_LEN → readWasmWord mem (WASM_OUT_BASE + 8 * k) = ir.outMem k
  scratch_eq  : ∀ k, k < MAX_ARRAY_LEN → readWasmWord mem (WASM_SCRATCH_BASE + 8 * k) = ir.scratchMem k
  effs_eq     : ∀ idx (h : idx < ir.effects.length), readWasmEffectAt mem idx = ir.effects[idx]'h

/-- Memory-prefix preservation for already-committed effects: once an effect is written at
    index `idx`, no later instruction ever overwrites `[WASM_EFFECT_BASE + 32*idx, +32)`. -/
def EffsPreserved (mem mem' : WasmMem) (n : Nat) : Prop :=
  ∀ idx, idx < n → readWasmEffectAt mem' idx = readWasmEffectAt mem idx

theorem EffsPreserved.refl (mem : WasmMem) (n : Nat) : EffsPreserved mem mem n :=
  fun _ _ => rfl

theorem EffsPreserved.trans {m1 m2 m3 : WasmMem} {n1 n2 : Nat} (hle : n1 ≤ n2)
    (h1 : EffsPreserved m1 m2 n1) (h2 : EffsPreserved m2 m3 n2) :
    EffsPreserved m1 m3 n1 :=
  fun idx hidx => (h2 idx (Nat.lt_of_lt_of_le hidx hle)).trans (h1 idx hidx)

/-- Helper: every effect-commit store in `evts` has index `< hi`, so `projectWasmObs` is
    invariant under any subsequent memory `memFinal` that agrees on effects `< hi`. -/
def EffEventsBounded (evts : List WasmObsEvent) (hi : Nat) : Prop :=
  ∀ e ∈ evts, ∀ ea, e = .memStore ea 8 →
    classifyWasmWriteAddr ea = none →
    ∀ idx, classifyWasmEffectCommitAddr ea = some idx → idx < hi

theorem EffEventsBounded.mono {evts : List WasmObsEvent} {hi1 hi2 : Nat} (hle : hi1 ≤ hi2)
    (hb : EffEventsBounded evts hi1) : EffEventsBounded evts hi2 :=
  fun e he ea hms hw idx hidx => Nat.lt_of_lt_of_le (hb e he ea hms hw idx hidx) hle

theorem EffEventsBounded.append {e1 e2 : List WasmObsEvent} {hi : Nat}
    (h1 : EffEventsBounded e1 hi) (h2 : EffEventsBounded e2 hi) :
    EffEventsBounded (e1 ++ e2) hi := by
  intro e he
  rcases List.mem_append.mp he with hm | hm
  · exact h1 e hm
  · exact h2 e hm

theorem projectWasmObs_congr_effs {mem mem' : WasmMem} {evts : List WasmObsEvent} {hi : Nat}
    (hb : EffEventsBounded evts hi) (hp : EffsPreserved mem mem' hi) :
    projectWasmObs mem' evts = projectWasmObs mem evts := by
  induction evts with
  | nil => rfl
  | cons e rest ih =>
      simp only [projectWasmObs, List.filterMap_cons]
      have hhead : projectWasmObsEvent mem' e = projectWasmObsEvent mem e := by
        cases e with
        | memStore ea w =>
            by_cases hw8 : w = 8
            · subst hw8
              simp only [projectWasmObsEvent]
              cases hw : classifyWasmWriteAddr ea with
              | some _ => rfl
              | none =>
                  cases hc : classifyWasmEffectCommitAddr ea with
                  | none => rfl
                  | some idx =>
                      have hlt := hb (.memStore ea 8) List.mem_cons_self ea rfl hw idx hc
                      simp [hp idx hlt]
            · simp [projectWasmObsEvent, hw8]
        | memLoad ea w =>
            by_cases hw8 : w = 8
            · subst hw8; rfl
            · simp [projectWasmObsEvent, hw8]
        | divRem64 isSigned _ _ _ => cases isSigned <;> rfl
        | _ => rfl
      rw [hhead]
      have htail := ih (fun x hx => hb x (List.mem_cons_of_mem e hx))
      cases projectWasmObsEvent mem e with
      | none => exact htail
      | some v => exact congrArg (v :: ·) htail

/-- Helper: setting a single IR slot preserves `WasmRel`. -/
private theorem wasmRel_setSlot {ir : IRState} {cf : CallFrame} {mem : WasmMem}
    (hrel : WasmRel ir cf mem) (dst : Slot) (hd : dst < MAX_SLOTS) (v : U64) :
    WasmRel (ir.setSlot dst v) { cf with locals := cf.locals.set! dst (.i64 v) } mem := by
  have hdSz : dst < cf.locals.size := by
    rw [hrel.locals_size]; exact Nat.lt_trans hd (by decide : MAX_SLOTS < WASM_TOTAL_LOCALS)
  refine ⟨by rw [array_size_set!, hrel.locals_size], fun s hs => ?_, ?_, hrel.eff_cnt_le,
    hrel.res_arity, hrel.mem_pages, hrel.mem_size, hrel.in_eq, hrel.out_eq, hrel.scratch_eq, hrel.effs_eq⟩
  · rw [array_getElem?_set! cf.locals dst s (.i64 v) hdSz]
    by_cases hsd : s = dst
    · subst hsd; simp [IRState.setSlot]
    · simp [hsd, IRState.setSlot, hrel.slots_eq s hs]
  · rw [array_getElem?_set! cf.locals dst EFF_COUNT_LOCAL (.i64 v) hdSz]
    have hne : EFF_COUNT_LOCAL ≠ dst := Nat.ne_of_gt hd
    simp [hne, hrel.eff_cnt_eq]

/-! ### Fast Zero-Metavariable Single-Step Lemmas for `stepWasmObs` -/

private theorem step_i32_const {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {kind : LabelKind} {arity resultArity : Nat} {restL : List LabelFrame}
    {v : BitVec 32} {vs : List Val} {cont : List Instr} :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { kind, arity, resultArity, vals := vs, rest := .i32_const v :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { kind, arity, resultArity, vals := .i32 v :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_const {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {kind : LabelKind} {arity resultArity : Nat} {restL : List LabelFrame}
    {v : BitVec 64} {vs : List Val} {cont : List Instr} :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { kind, arity, resultArity, vals := vs, rest := .i64_const v :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { kind, arity, resultArity, vals := .i64 v :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_local_get {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {kind : LabelKind} {arity resultArity : Nat} {restL : List LabelFrame}
    {idx : Nat} {v : Val} {vs : List Val} {cont : List Instr}
    (hg : cf.locals[idx]? = some v) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { kind, arity, resultArity, vals := vs, rest := .local_get idx :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { kind, arity, resultArity, vals := v :: vs, rest := cont } :: restL }] } [] := by
  simp [stepWasmObs, updateTopLabel, hg]

private theorem step_local_set {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame} {idx : Nat} {v : Val} {vs : List Val}
    {cont : List Instr} (hsz : idx < cf.locals.size) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := v :: vs, rest := .local_set idx :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with locals := cf.locals.set! idx v,
                                   labels := { lf with vals := vs, rest := cont } :: restL }] } [] := by
  simp [stepWasmObs, hsz]

private theorem step_local_tee {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame} {idx : Nat} {v : Val} {vs : List Val}
    {cont : List Instr} (hsz : idx < cf.locals.size) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := v :: vs, rest := .local_tee idx :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with locals := cf.locals.set! idx v,
                                   labels := { lf with vals := v :: vs, rest := cont } :: restL }] } [] := by
  simp [stepWasmObs, hsz]

private theorem step_i64_store {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame}
    {addr : BitVec 32} {val : U64} {vs : List Val} {ma : MemArg} {cont : List Instr}
    (hb : addr.toNat + ma.offset + 8 ≤ mem.bytes.size) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 val :: .i32 addr :: vs, rest := .i64_store ma :: cont } :: restL }] } =
      .cont { mem := writeWasmWord mem (addr.toNat + ma.offset) val,
              cost := cost.add { mem := 1 },
              frames := [{ cf with labels := { lf with vals := vs, rest := cont } :: restL }] }
            [.memStore (addr.toNat + ma.offset) 8] := by
  simp only [stepWasmObs, execStore64, storeBytesNat_8_ok mem (addr.toNat + ma.offset) val hb, updateTopLabel]

private theorem step_i64_load {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame}
    {addr : BitVec 32} {vs : List Val} {ma : MemArg} {cont : List Instr}
    (hb : addr.toNat + ma.offset + 8 ≤ mem.bytes.size) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 addr :: vs, rest := .i64_load ma :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { mem := 1 },
              frames := [{ cf with labels := { lf with vals := .i64 (readWasmWord mem (addr.toNat + ma.offset)) :: vs, rest := cont } :: restL }] }
            [.memLoad (addr.toNat + ma.offset) 8] := by
  obtain ⟨raw, hload, hrawEq⟩ := loadBytesNat_8_eq_readWasmWord mem (addr.toNat + ma.offset) hb
  simp only [stepWasmObs, execLoad, hload, hrawEq, updateTopLabel]

private theorem step_select (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame)
    (c : BitVec 32) (v2 v1 : Val) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 c :: v2 :: v1 :: vs, rest := .select :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := (if c != 0#32 then v1 else v2) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_eqz (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a : U64) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 a :: vs, rest := .i64_eqz :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := boolToI32 (a == 0#64) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_eq (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : U64) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_eq :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := boolToI32 (a == b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_ne (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (kind : LabelKind) (arity resultArity : Nat) (restL : List LabelFrame) (a b : U64) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { kind, arity, resultArity, vals := .i64 b :: .i64 a :: vs, rest := .i64_ne :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { kind, arity, resultArity, vals := boolToI32 (a != b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_and (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_and :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (a &&& b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_or (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_or :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (a ||| b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_shl (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_shl :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (BitVec.shiftLeft a (b.toNat % 32)) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_wrap_i64 (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a : U64) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 a :: vs, rest := .i32_wrap_i64 :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (BitVec.ofNat 32 a.toNat) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_extend_i32_u (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 a :: vs, rest := .i64_extend_i32_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i64 (BitVec.zeroExtend 64 a) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_add (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : U64) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_add :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i64 (a + b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i64_div_u_ok {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame} {a b r : U64} {vs : List Val} {cont : List Instr}
    (hok : wasmDivU64 a b = .ok r) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_div_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { mulDiv := 1 },
              frames := [{ cf with labels := { lf with vals := .i64 r :: vs, rest := cont } :: restL }] }
            [.divRem64 false false a b] := by
  simp [stepWasmObs, hok, updateTopLabel]

private theorem step_i64_rem_u_ok {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame} {a b r : U64} {vs : List Val} {cont : List Instr}
    (hok : wasmRemU64 a b = .ok r) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_rem_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { mulDiv := 1 },
              frames := [{ cf with labels := { lf with vals := .i64 r :: vs, rest := cont } :: restL }] }
            [.divRem64 false true a b] := by
  simp [stepWasmObs, hok, updateTopLabel]

private theorem step_i64_div_s_ok {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {lf : LabelFrame} {restL : List LabelFrame} {a b r : U64} {vs : List Val} {cont : List Instr}
    (hok : wasmDivS64 a b = .ok r) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_div_s :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { mulDiv := 1 },
              frames := [{ cf with labels := { lf with vals := .i64 r :: vs, rest := cont } :: restL }] }
            [.divRem64 true false a b] := by
  simp [stepWasmObs, hok, updateTopLabel]

private theorem step_return_top (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (v : Val) (vs : List Val) (cont : List Instr)
    (hra : cf.resultArity = 1) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := v :: vs, rest := .return_ :: cont } :: restL }] } =
      .halt [v] mem (cost.add { branch := 1 }) [.ret, .halt (cost.add { branch := 1 })] := by
  simp [stepWasmObs, hra, finishCallFrame]

private theorem step_end_func_top (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (v : Val) (hra : lf.resultArity = 1) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := [{ lf with vals := [v], rest := [] }] }] } =
      .halt [v] mem cost [.ret, .halt cost] := by
  simp [stepWasmObs, hra, finishCallFrame]

private theorem step_end_empty_label {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {kind : LabelKind} {arity : Nat} {outer : LabelFrame} {restL : List LabelFrame} :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { kind, arity, resultArity := 0, vals := [], rest := [] } :: outer :: restL }] } =
      .cont { mem, cost, frames := [{ cf with labels := outer :: restL }] } [] := rfl

private theorem step_if_empty (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (kind : LabelKind) (arity resultArity : Nat) (restL : List LabelFrame)
    (c : BitVec 32) (vs : List Val) (tb : List Instr) (eb : Option (List Instr)) (cont : List Instr) :
    let taken := c != 0#32
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { kind, arity, resultArity, vals := .i32 c :: vs, rest := .if_ .empty tb eb :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { branch := 1 },
              frames := [{ cf with labels :=
                { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := if taken then tb else eb.getD [] } ::
                { kind, arity, resultArity, vals := vs, rest := cont } :: restL }] } [.branch taken] := rfl

private theorem step_loop_empty (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (body cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with rest := .loop .empty body :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { branch := 1 },
              frames := [{ cf with labels :=
                { kind := .loop body, arity := 0, resultArity := 0, vals := [], rest := body } ::
                { lf with rest := cont } :: restL }] } [] := rfl

private theorem step_br1_loop {m : WasmModule} {mem : WasmMem} {cost : WasmCostVec}
    {cf : CallFrame} {ifLf loopLf outerLf : LabelFrame} {restL : List LabelFrame}
    {loopBody cont : List Instr} (hk : loopLf.kind = .loop loopBody) (ha : loopLf.arity = 0) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { ifLf with vals := [], rest := .br 1 :: cont } :: loopLf :: outerLf :: restL }] } =
      .cont { mem, cost := cost.add { branch := 1 },
              frames := [{ cf with labels := { loopLf with vals := [], rest := loopBody } :: outerLf :: restL }] }
            [.br 1] := by
  simp [stepWasmObs, execBranch, hk, ha]

/-- Helper: executing `compileReturnLocal` halts cleanly with exact `(status, reply, effCount)` header! -/
private theorem compileReturnLocal_simulates (m : WasmModule) (ir : IRState)
    (cf : CallFrame) (lf : LabelFrame) (restLabels : List LabelFrame)
    (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr)
    (status : U64) (valSlot : Slot) (hv : valSlot < MAX_SLOTS)
    (hrel : WasmRel ir cf mem) (_hvals : lf.vals = []) :
    let st0 : ExecState :=
      { mem := mem, cost := cost
        frames := [{ cf with labels := { lf with rest := compileReturnLocal status valSlot ++ cont } :: restLabels }] }
    let m1 := writeWasmWord mem WASM_RET_BASE status
    let m2 := writeWasmWord m1 (WASM_RET_BASE + 8) (ir.slots valSlot)
    let m3 := writeWasmWord m2 (WASM_RET_BASE + 16) (BitVec.ofNat 64 ir.effects.length)
    let cost' := cost.add { alu := 7, mem := 3, branch := 1 }
    let obs : List WasmObsEvent :=
      [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
        .memStore (WASM_RET_BASE + 16) 8, .ret, .halt cost' ]
    StepsHalt m 11 st0 [.i64 (ir.slots valSlot)] m3 cost' obs ∧
    WasmRel ir cf m3 ∧
    EffsPreserved mem m3 ir.effects.length ∧
    EffEventsBounded obs ir.effects.length ∧
    readWasmRetStatus m3 = status ∧
    readWasmRetReply m3 = ir.slots valSlot ∧
    readWasmRetEffCnt m3 = BitVec.ofNat 64 ir.effects.length := by
  intro st0 m1 m2 m3 cost' obs
  have hb0 : WASM_RET_BASE + 8 ≤ mem.bytes.size := by rw [hrel.mem_size]; decide
  have hm1sz : m1.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb0, hrel.mem_size]
  have hb1 : WASM_RET_BASE + 8 + 8 ≤ m1.bytes.size := by rw [hm1sz]; decide
  have hm2sz : m2.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb1, hm1sz]
  have hb2 : WASM_RET_BASE + 16 + 8 ≤ m2.bytes.size := by rw [hm2sz]; decide
  have hm3sz : m3.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb2, hm2sz]
  have hm3pg : m3.pages = WASM_PAGES := by
    rw [writeWasmWord_pages _ _ _ hb2, writeWasmWord_pages _ _ _ hb1,
        writeWasmWord_pages _ _ _ hb0, hrel.mem_pages]
  have hretBase32 : (BitVec.ofNat 32 WASM_RET_BASE).toNat = WASM_RET_BASE := by decide
  have hsteps : StepsHalt m 11 st0 [.i64 (ir.slots valSlot)] m3 cost' obs := by
    dsimp only [st0, compileReturnLocal, List.cons_append]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i64_const
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb0))
    simp only [hretBase32]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step (step_local_get (hg := hrel.slots_eq valSlot hv))
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb1))
    simp only [hretBase32]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step (step_local_get (hg := hrel.eff_cnt_eq))
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb2))
    simp only [hretBase32]
    apply StepsHalt.step (step_local_get (hg := hrel.slots_eq valSlot hv))
    have hcEq : ((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
        { alu := 1 }).add { branch := 1 } = cost' := by
      cases cost; simp [cost', WasmCostVec.add]
    dsimp only [obs, m1, m2, m3]
    rw [← hcEq]
    exact StepsHalt.halt (step_return_top m m3 _ cf lf restLabels (.i64 (ir.slots valSlot)) lf.vals cont hrel.res_arity)
  have hpresDisj : ∀ ea, ea + 8 ≤ WASM_RET_BASE → readWasmWord m3 ea = readWasmWord mem ea := by
    intro ea hea
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) ea _ hb2 (by rw [hm2sz]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
        readWasmWord_write_disjoint m1 (WASM_RET_BASE + 8) ea _ hb1 (by rw [hm1sz]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
        readWasmWord_write_disjoint mem WASM_RET_BASE ea _ hb0 (by rw [hrel.mem_size]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega))]
  have hrel3 : WasmRel ir cf m3 := by
    refine ⟨hrel.locals_size, hrel.slots_eq, hrel.eff_cnt_eq, hrel.eff_cnt_le, hrel.res_arity,
      hm3pg, hm3sz, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hpresDisj _ (by unfold WASM_IN_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.in_eq k hk
    · intro k hk; rw [hpresDisj _ (by unfold WASM_OUT_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.out_eq k hk
    · intro k hk; rw [hpresDisj _ (by unfold WASM_SCRATCH_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.scratch_eq k hk
    · intro idx hidx
      have hmax := Nat.lt_of_lt_of_le hidx hrel.eff_cnt_le
      unfold readWasmEffectAt
      rw [hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega)]
      exact hrel.effs_eq idx hidx
  have heffPres : EffsPreserved mem m3 ir.effects.length := by
    intro idx hidx
    have hmax := Nat.lt_of_lt_of_le hidx hrel.eff_cnt_le
    unfold readWasmEffectAt
    rw [hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega)]
  have hobsBnd : EffEventsBounded obs ir.effects.length := by
    intro e he ea hms _ idx hc
    simp only [obs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · cases hms; rw [show WASM_RET_BASE = WASM_RET_BASE + 0 from rfl, classifyWasmEffectCommitAddr_ret 0 (by decide)] at hc; cases hc
    · cases hms; rw [classifyWasmEffectCommitAddr_ret 8 (by decide)] at hc; cases hc
    · cases hms; rw [classifyWasmEffectCommitAddr_ret 16 (by decide)] at hc; cases hc
    · cases hms
    · cases hms
  have hrStatus : readWasmRetStatus m3 = status := by
    unfold readWasmRetStatus
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) WASM_RET_BASE _ hb2 (by rw [hm2sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_disjoint m1 (WASM_RET_BASE + 8) WASM_RET_BASE _ hb1 (by rw [hm1sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_same mem WASM_RET_BASE status hb0]
  have hrReply : readWasmRetReply m3 = ir.slots valSlot := by
    unfold readWasmRetReply
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) (WASM_RET_BASE + 8) _ hb2 (by rw [hm2sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_same m1 (WASM_RET_BASE + 8) (ir.slots valSlot) hb1]
  have hrEff : readWasmRetEffCnt m3 = BitVec.ofNat 64 ir.effects.length := by
    unfold readWasmRetEffCnt
    exact readWasmWord_write_same m2 (WASM_RET_BASE + 16) _ hb2
  exact ⟨hsteps, hrel3, heffPres, hobsBnd, hrStatus, hrReply, hrEff⟩

/-- Helper: executing `compileReturnConst` halts cleanly with exact `(status, reply, effCount)` header! -/
private theorem compileReturnConst_simulates (m : WasmModule) (ir : IRState)
    (cf : CallFrame) (lf : LabelFrame) (restLabels : List LabelFrame)
    (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr)
    (status reply : U64) (hrel : WasmRel ir cf mem) (_hvals : lf.vals = []) :
    let st0 : ExecState :=
      { mem := mem, cost := cost
        frames := [{ cf with labels := { lf with rest := compileReturnConst status reply ++ cont } :: restLabels }] }
    let m1 := writeWasmWord mem WASM_RET_BASE status
    let m2 := writeWasmWord m1 (WASM_RET_BASE + 8) reply
    let m3 := writeWasmWord m2 (WASM_RET_BASE + 16) (BitVec.ofNat 64 ir.effects.length)
    let cost' := cost.add { alu := 7, mem := 3, branch := 1 }
    let obs : List WasmObsEvent :=
      [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
        .memStore (WASM_RET_BASE + 16) 8, .ret, .halt cost' ]
    StepsHalt m 11 st0 [.i64 reply] m3 cost' obs ∧
    WasmRel ir cf m3 ∧
    EffsPreserved mem m3 ir.effects.length ∧
    EffEventsBounded obs ir.effects.length ∧
    readWasmRetStatus m3 = status ∧
    readWasmRetReply m3 = reply ∧
    readWasmRetEffCnt m3 = BitVec.ofNat 64 ir.effects.length := by
  intro st0 m1 m2 m3 cost' obs
  have hb0 : WASM_RET_BASE + 8 ≤ mem.bytes.size := by rw [hrel.mem_size]; decide
  have hm1sz : m1.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb0, hrel.mem_size]
  have hb1 : WASM_RET_BASE + 8 + 8 ≤ m1.bytes.size := by rw [hm1sz]; decide
  have hm2sz : m2.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb1, hm1sz]
  have hb2 : WASM_RET_BASE + 16 + 8 ≤ m2.bytes.size := by rw [hm2sz]; decide
  have hm3sz : m3.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb2, hm2sz]
  have hm3pg : m3.pages = WASM_PAGES := by
    rw [writeWasmWord_pages _ _ _ hb2, writeWasmWord_pages _ _ _ hb1,
        writeWasmWord_pages _ _ _ hb0, hrel.mem_pages]
  have hretBase32 : (BitVec.ofNat 32 WASM_RET_BASE).toNat = WASM_RET_BASE := by decide
  have hsteps : StepsHalt m 11 st0 [.i64 reply] m3 cost' obs := by
    dsimp only [st0, compileReturnConst, List.cons_append]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i64_const
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb0))
    simp only [hretBase32]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i64_const
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb1))
    simp only [hretBase32]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step (step_local_get (hg := hrel.eff_cnt_eq))
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb2))
    simp only [hretBase32]
    apply StepsHalt.step step_i64_const
    have hcEq : ((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
        { alu := 1 }).add { branch := 1 } = cost' := by
      cases cost; simp [cost', WasmCostVec.add]
    dsimp only [obs, m1, m2, m3]
    rw [← hcEq]
    exact StepsHalt.halt (step_return_top m m3 _ cf lf restLabels (.i64 reply) lf.vals cont hrel.res_arity)
  have hpresDisj : ∀ ea, ea + 8 ≤ WASM_RET_BASE → readWasmWord m3 ea = readWasmWord mem ea := by
    intro ea hea
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) ea _ hb2 (by rw [hm2sz]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
        readWasmWord_write_disjoint m1 (WASM_RET_BASE + 8) ea _ hb1 (by rw [hm1sz]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
        readWasmWord_write_disjoint mem WASM_RET_BASE ea _ hb0 (by rw [hrel.mem_size]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega))]
  have hrel3 : WasmRel ir cf m3 := by
    refine ⟨hrel.locals_size, hrel.slots_eq, hrel.eff_cnt_eq, hrel.eff_cnt_le, hrel.res_arity,
      hm3pg, hm3sz, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hpresDisj _ (by unfold WASM_IN_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.in_eq k hk
    · intro k hk; rw [hpresDisj _ (by unfold WASM_OUT_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.out_eq k hk
    · intro k hk; rw [hpresDisj _ (by unfold WASM_SCRATCH_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.scratch_eq k hk
    · intro idx hidx
      have hmax := Nat.lt_of_lt_of_le hidx hrel.eff_cnt_le
      unfold readWasmEffectAt
      rw [hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega)]
      exact hrel.effs_eq idx hidx
  have heffPres : EffsPreserved mem m3 ir.effects.length := by
    intro idx hidx
    have hmax := Nat.lt_of_lt_of_le hidx hrel.eff_cnt_le
    unfold readWasmEffectAt
    rw [hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega)]
  have hobsBnd : EffEventsBounded obs ir.effects.length := by
    intro e he ea hms _ idx hc
    simp only [obs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · cases hms; rw [show WASM_RET_BASE = WASM_RET_BASE + 0 from rfl, classifyWasmEffectCommitAddr_ret 0 (by decide)] at hc; cases hc
    · cases hms; rw [classifyWasmEffectCommitAddr_ret 8 (by decide)] at hc; cases hc
    · cases hms; rw [classifyWasmEffectCommitAddr_ret 16 (by decide)] at hc; cases hc
    · cases hms
    · cases hms
  have hrStatus : readWasmRetStatus m3 = status := by
    unfold readWasmRetStatus
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) WASM_RET_BASE _ hb2 (by rw [hm2sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_disjoint m1 (WASM_RET_BASE + 8) WASM_RET_BASE _ hb1 (by rw [hm1sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_same mem WASM_RET_BASE status hb0]
  have hrReply : readWasmRetReply m3 = reply := by
    unfold readWasmRetReply
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) (WASM_RET_BASE + 8) _ hb2 (by rw [hm2sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_same m1 (WASM_RET_BASE + 8) reply hb1]
  have hrEff : readWasmRetEffCnt m3 = BitVec.ofNat 64 ir.effects.length := by
    unfold readWasmRetEffCnt
    exact readWasmWord_write_same m2 (WASM_RET_BASE + 16) _ hb2
  exact ⟨hsteps, hrel3, heffPres, hobsBnd, hrStatus, hrReply, hrEff⟩

/-- Helper: executing `compileEpilogue` at the top-level function frame halts cleanly! -/
private theorem compileEpilogue_simulates (m : WasmModule) (ir : IRState)
    (cf : CallFrame) (lf : LabelFrame) (mem : WasmMem) (cost : WasmCostVec)
    (hrel : WasmRel ir cf mem) (hvals : lf.vals = []) (hra : lf.resultArity = 1) :
    let st0 : ExecState :=
      { mem := mem, cost := cost
        frames := [{ cf with labels := [{ lf with rest := compileEpilogue }] }] }
    let m1 := writeWasmWord mem WASM_RET_BASE 0#64
    let m2 := writeWasmWord m1 (WASM_RET_BASE + 8) 0#64
    let m3 := writeWasmWord m2 (WASM_RET_BASE + 16) (BitVec.ofNat 64 ir.effects.length)
    let cost' := cost.add { alu := 7, mem := 3 }
    let obs : List WasmObsEvent :=
      [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
        .memStore (WASM_RET_BASE + 16) 8, .ret, .halt cost' ]
    StepsHalt m 11 st0 [.i64 0#64] m3 cost' obs ∧
    WasmRel ir cf m3 ∧
    EffsPreserved mem m3 ir.effects.length ∧
    EffEventsBounded obs ir.effects.length ∧
    readWasmRetStatus m3 = 0#64 ∧
    readWasmRetReply m3 = 0#64 ∧
    readWasmRetEffCnt m3 = BitVec.ofNat 64 ir.effects.length := by
  intro st0 m1 m2 m3 cost' obs
  have hb0 : WASM_RET_BASE + 8 ≤ mem.bytes.size := by rw [hrel.mem_size]; decide
  have hm1sz : m1.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb0, hrel.mem_size]
  have hb1 : WASM_RET_BASE + 8 + 8 ≤ m1.bytes.size := by rw [hm1sz]; decide
  have hm2sz : m2.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb1, hm1sz]
  have hb2 : WASM_RET_BASE + 16 + 8 ≤ m2.bytes.size := by rw [hm2sz]; decide
  have hm3sz : m3.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb2, hm2sz]
  have hm3pg : m3.pages = WASM_PAGES := by
    rw [writeWasmWord_pages _ _ _ hb2, writeWasmWord_pages _ _ _ hb1,
        writeWasmWord_pages _ _ _ hb0, hrel.mem_pages]
  have hretBase32 : (BitVec.ofNat 32 WASM_RET_BASE).toNat = WASM_RET_BASE := by decide
  have hsteps : StepsHalt m 11 st0 [.i64 0#64] m3 cost' obs := by
    dsimp only [st0, compileEpilogue]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i64_const
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb0))
    simp only [hretBase32]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i64_const
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb1))
    simp only [hretBase32]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step (step_local_get (hg := hrel.eff_cnt_eq))
    apply StepsHalt.step (step_i64_store (hb := by simp [hretBase32]; exact hb2))
    simp only [hretBase32]
    apply StepsHalt.step step_i64_const
    have hcEq : (((((((((cost.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
        { alu := 1 } = cost' := by
      cases cost; simp [cost', WasmCostVec.add]
    dsimp only [obs, m1, m2, m3]
    rw [hvals, ← hcEq]
    exact StepsHalt.halt (step_end_func_top m m3 _ cf lf (.i64 0#64) hra)
  have hpresDisj : ∀ ea, ea + 8 ≤ WASM_RET_BASE → readWasmWord m3 ea = readWasmWord mem ea := by
    intro ea hea
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) ea _ hb2 (by rw [hm2sz]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
        readWasmWord_write_disjoint m1 (WASM_RET_BASE + 8) ea _ hb1 (by rw [hm1sz]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
        readWasmWord_write_disjoint mem WASM_RET_BASE ea _ hb0 (by rw [hrel.mem_size]; unfold WASM_RET_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega))]
  have hrel3 : WasmRel ir cf m3 := by
    refine ⟨hrel.locals_size, hrel.slots_eq, hrel.eff_cnt_eq, hrel.eff_cnt_le, hrel.res_arity,
      hm3pg, hm3sz, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hpresDisj _ (by unfold WASM_IN_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.in_eq k hk
    · intro k hk; rw [hpresDisj _ (by unfold WASM_OUT_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.out_eq k hk
    · intro k hk; rw [hpresDisj _ (by unfold WASM_SCRATCH_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)]; exact hrel.scratch_eq k hk
    · intro idx hidx
      have hmax := Nat.lt_of_lt_of_le hidx hrel.eff_cnt_le
      unfold readWasmEffectAt
      rw [hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
          hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega)]
      exact hrel.effs_eq idx hidx
  have heffPres : EffsPreserved mem m3 ir.effects.length := by
    intro idx hidx
    have hmax := Nat.lt_of_lt_of_le hidx hrel.eff_cnt_le
    unfold readWasmEffectAt
    rw [hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega),
        hpresDisj _ (by unfold WASM_EFFECT_BASE WASM_RET_BASE MAX_EFFECTS at *; omega)]
  have hobsBnd : EffEventsBounded obs ir.effects.length := by
    intro e he ea hms _ idx hc
    simp only [obs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · cases hms; rw [show WASM_RET_BASE = WASM_RET_BASE + 0 from rfl, classifyWasmEffectCommitAddr_ret 0 (by decide)] at hc; cases hc
    · cases hms; rw [classifyWasmEffectCommitAddr_ret 8 (by decide)] at hc; cases hc
    · cases hms; rw [classifyWasmEffectCommitAddr_ret 16 (by decide)] at hc; cases hc
    · cases hms
    · cases hms
  have hrStatus : readWasmRetStatus m3 = 0#64 := by
    unfold readWasmRetStatus
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) WASM_RET_BASE _ hb2 (by rw [hm2sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_disjoint m1 (WASM_RET_BASE + 8) WASM_RET_BASE _ hb1 (by rw [hm1sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_same mem WASM_RET_BASE 0#64 hb0]
  have hrReply : readWasmRetReply m3 = 0#64 := by
    unfold readWasmRetReply
    rw [readWasmWord_write_disjoint m2 (WASM_RET_BASE + 16) (WASM_RET_BASE + 8) _ hb2 (by rw [hm2sz]; decide) (Or.inl (by decide)),
        readWasmWord_write_same m1 (WASM_RET_BASE + 8) 0#64 hb1]
  have hrEff : readWasmRetEffCnt m3 = BitVec.ofNat 64 ir.effects.length := by
    unfold readWasmRetEffCnt
    exact readWasmWord_write_same m2 (WASM_RET_BASE + 16) _ hb2
  exact ⟨hsteps, hrel3, heffPres, hobsBnd, hrStatus, hrReply, hrEff⟩

/-- Helper: `BitVec.zeroExtend 64 (if b then 1#32 else 0#32) = if b then 1#64 else 0#64`. -/
private theorem zeroExtend_boolToI32 (b : Bool) :
    BitVec.zeroExtend 64 (if b then 1#32 else 0#32) = if b then 1#64 else 0#64 := by
  cases b <;> rfl

/-- Helper: `((if b then 1#32 else 0#32) != 0#32) = b`. -/
private theorem boolToI32_bne_zero (b : Bool) :
    ((if b then 1#32 else 0#32) != 0#32) = b := by
  cases b <;> rfl

/-- Proved arithmetic guard theorem #1: `compileSafeDivU` NEVER traps for ANY `(a, b : U64)`,
    returning `0#64` when `b = 0#64` (matching total Wrela `evalArithOp .div`) and `a /u b`
    otherwise! -/
theorem compileSafeDivU_no_trap (m : WasmModule) (cf : CallFrame) (lf : LabelFrame)
    (restLabels : List LabelFrame) (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr)
    (lhs rhs : Slot) (a b : U64)
    (hl : cf.locals[lhs]? = some (.i64 a)) (hr : cf.locals[rhs]? = some (.i64 b)) :
    let res : U64 := if b == 0#64 then 0#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
    let sa : U64 := if b == 0#64 then 0#64 else a
    let sb : U64 := if b == 0#64 then 1#64 else b
    StepsTo m 11
      { mem := mem, cost := cost
        frames := [{ cf with labels := { lf with rest := compileSafeDivU lhs rhs ++ cont } :: restLabels }] }
      { mem := mem, cost := cost.add { alu := 10, mulDiv := 1 }
        frames := [{ cf with labels := { lf with vals := .i64 res :: lf.vals, rest := cont } :: restLabels }] }
      [.divRem64 false false sa sb] := by
  intro res sa sb
  have hcEq : ((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { mulDiv := 1 } = cost.add { alu := 10, mulDiv := 1 } := by
    cases cost; simp [WasmCostVec.add]
  have hdivOk : wasmDivU64 sa sb = .ok res := by
    by_cases hb0 : (b == 0#64) = true
    · simp [sa, sb, res, hb0, wasmDivU64]
    · have hbf : (b == 0#64) = false := Bool.eq_false_iff.mpr hb0
      simp [sa, sb, res, hbf, wasmDivU64]
  have hselA : (if (if b == 0#64 then 1#32 else 0#32) != 0#32 then Val.i64 0#64 else Val.i64 a) = Val.i64 sa := by
    rw [boolToI32_bne_zero]; cases h : (b == 0#64) <;> simp [sa, h]
  have hselB : (if (if b == 0#64 then 1#32 else 0#32) != 0#32 then Val.i64 1#64 else Val.i64 b) = Val.i64 sb := by
    rw [boolToI32_bne_zero]; cases h : (b == 0#64) <;> simp [sb, h]
  dsimp only [compileSafeDivU, List.cons_append]
  apply StepsTo.step step_i64_const
  apply StepsTo.step (step_local_get (hg := hl))
  apply StepsTo.step (step_local_get (hg := hr))
  apply StepsTo.step (step_i64_eqz ..)
  apply StepsTo.step (step_select ..)
  rw [hselA]
  apply StepsTo.step step_i64_const
  apply StepsTo.step (step_local_get (hg := hr))
  apply StepsTo.step (step_local_get (hg := hr))
  apply StepsTo.step (step_i64_eqz ..)
  apply StepsTo.step (step_select ..)
  rw [hselB]
  rw [← hcEq]
  exact StepsTo.single (step_i64_div_u_ok (hok := hdivOk))

/-- Proved arithmetic guard theorem #2: `compileSafeDivS` NEVER traps for ANY `(a, b : BitVec 64)`,
    guarding BOTH `b = 0#64` (`intDivByZero`) AND `a = INT64_MIN_BV ∧ b = NEG1_64_BV` (`intOverflow`)! -/
theorem compileSafeDivS_no_trap (m : WasmModule) (cf : CallFrame) (lf : LabelFrame)
    (restLabels : List LabelFrame) (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr)
    (lhs rhs : Slot) (a b : BitVec 64)
    (hl : cf.locals[lhs]? = some (.i64 a)) (hr : cf.locals[rhs]? = some (.i64 b)) :
    ∃ (res : BitVec 64) (ev : List WasmObsEvent),
      (b == 0#64 → res = 0#64) ∧
      (a = INT64_MIN_BV ∧ b = NEG1_64_BV → res = INT64_MIN_BV) ∧
      (b ≠ 0#64 → ¬ (a = INT64_MIN_BV ∧ b = NEG1_64_BV) → res = BitVec.ofInt 64 (a.toInt.tdiv b.toInt)) ∧
      StepsTo m 19
        { mem := mem, cost := cost
          frames := [{ cf with labels := { lf with rest := compileSafeDivS lhs rhs ++ cont } :: restLabels }] }
        { mem := mem, cost := cost.add { alu := 18, mulDiv := 1 }
          frames := [{ cf with labels := { lf with vals := .i64 res :: lf.vals, rest := cont } :: restLabels }] }
        ev := by
  let isZero : Bool := b == 0#64
  let isOv : Bool := (a == INT64_MIN_BV) && (b == NEG1_64_BV)
  let isBad : Bool := isZero || isOv
  let safeB : BitVec 64 := if isBad then 1#64 else b
  have hsafe_ne0 : (safeB == 0#64) = false := by
    by_cases hbad : isBad = true
    · simp only [safeB, hbad, ↓reduceIte]; decide
    · have hbadF : isBad = false := Bool.eq_false_iff.mpr hbad
      have hzF : isZero = false := by simp only [isBad, Bool.or_eq_false_iff] at hbadF; exact hbadF.1
      simp only [safeB, hbadF, Bool.false_eq_true, ↓reduceIte]; exact hzF
  have hsafe_notOv : ((a == INT64_MIN_BV) && (safeB == NEG1_64_BV)) = false := by
    by_cases hbad : isBad = true
    · simp only [safeB, hbad, ↓reduceIte, show (1#64 == NEG1_64_BV) = false by decide, Bool.and_false]
    · have hbadF : isBad = false := Bool.eq_false_iff.mpr hbad
      have hoF : isOv = false := by simp only [isBad, Bool.or_eq_false_iff] at hbadF; exact hbadF.2
      simp only [safeB, hbadF, Bool.false_eq_true, ↓reduceIte]; exact hoF
  have hdivS : wasmDivS64 a safeB = .ok (BitVec.ofInt 64 (a.toInt.tdiv safeB.toInt)) := by
    simp [wasmDivS64, hsafe_ne0, hsafe_notOv]
  let raw : BitVec 64 := BitVec.ofInt 64 (a.toInt.tdiv safeB.toInt)
  let res : BitVec 64 := if isZero then 0#64 else raw
  have hand : ((if (a == INT64_MIN_BV) then 1#32 else 0#32) &&&
               (if (b == NEG1_64_BV) then 1#32 else 0#32)) = if isOv then 1#32 else 0#32 := by
    cases h1 : (a == INT64_MIN_BV) <;> cases h2 : (b == NEG1_64_BV) <;> simp [isOv, h1, h2]
  have hor : ((if isZero then 1#32 else 0#32) |||
              (if isOv then 1#32 else 0#32)) = if isBad then 1#32 else 0#32 := by
    cases h1 : isZero <;> cases h2 : isOv <;> simp [isBad, h1, h2]
  have hselBad : (if (if isBad then 1#32 else 0#32) != 0#32 then Val.i64 1#64 else Val.i64 b) = Val.i64 safeB := by
    rw [boolToI32_bne_zero]; cases h : isBad <;> simp [safeB, h]
  have hselRes : (if (if isZero then 1#32 else 0#32) != 0#32 then Val.i64 0#64 else Val.i64 raw) = Val.i64 res := by
    rw [boolToI32_bne_zero]; cases h : isZero <;> simp [res, h]
  have hcEq : ((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { mulDiv := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 } = cost.add { alu := 18, mulDiv := 1 } := by
    cases cost; simp [WasmCostVec.add]
  refine ⟨res, [.divRem64 true false a safeB], ?_, ?_, ?_, ?_⟩
  · intro hz; simp [res, isZero, hz]
  · rintro ⟨rfl, rfl⟩
    simp only [res, raw, safeB, isBad, isZero, isOv]
    decide
  · intro hne hnov
    have hzF : isZero = false := beq_false_of_ne hne
    have hoF : isOv = false := by
      cases h1 : (a == INT64_MIN_BV) <;> cases h2 : (b == NEG1_64_BV) <;> simp [isOv, h1, h2]
      exact hnov ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
    have hbF : isBad = false := by simp [isBad, hzF, hoF]
    simp [res, raw, safeB, hzF, hbF]
  · dsimp only [compileSafeDivS, List.cons_append]
    apply StepsTo.step step_i64_const
    apply StepsTo.step (step_local_get (hg := hl))
    apply StepsTo.step step_i64_const
    apply StepsTo.step (step_local_get (hg := hr))
    apply StepsTo.step (step_local_get (hg := hr))
    apply StepsTo.step (step_i64_eqz ..)
    apply StepsTo.step (step_local_get (hg := hl))
    apply StepsTo.step step_i64_const
    apply StepsTo.step (step_i64_eq ..)
    apply StepsTo.step (step_local_get (hg := hr))
    apply StepsTo.step step_i64_const
    apply StepsTo.step (step_i64_eq ..)
    apply StepsTo.step (step_i32_and ..)
    rw [hand]
    apply StepsTo.step (step_i32_or ..)
    rw [show isZero = (b == 0#64) from rfl] at hor; rw [hor]
    apply StepsTo.step (step_select ..)
    rw [hselBad]
    apply StepsTo.step (step_i64_div_s_ok (hok := hdivS))
    apply StepsTo.step (step_local_get (hg := hr))
    apply StepsTo.step (step_i64_eqz ..)
    dsimp only [boolToI32]
    dsimp only [isZero] at hselRes
    rw [← hcEq, ← hselRes]
    exact StepsTo.single (step_select ..)

private theorem step_i64_bin_alu (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : U64) (vs : List Val) (cont : List Instr) :
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_sub :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (a - b) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_mul :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { mulDiv := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (a * b) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_and :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (a &&& b) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_or :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (a ||| b) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_xor :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (a ^^^ b) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_shl :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (BitVec.shiftLeft a (b.toNat % 64)) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_shr_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := .i64 (BitVec.ushiftRight a (b.toNat % 64)) :: vs, rest := cont } :: restL }] } []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_i64_cmp (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : U64) (vs : List Val) (cont : List Instr) :
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_lt_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat < b.toNat)) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_le_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat ≤ b.toNat)) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_gt_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat > b.toNat)) :: vs, rest := cont } :: restL }] } []) ∧
    (stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i64 b :: .i64 a :: vs, rest := .i64_ge_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 }, frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat ≥ b.toNat)) :: vs, rest := cont } :: restL }] } []) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Helper: executing `compileBinOp` simulates `assignBinOp` with exact cost and observations! -/
private theorem compileBinOp_simulates (m : WasmModule) (ir : IRState)
    (cf : CallFrame) (lf : LabelFrame) (restLabels : List LabelFrame)
    (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr)
    (dst : Slot) (op : IRBinOp) (lhs rhs : Slot)
    (hd : dst < MAX_SLOTS) (hl : lhs < MAX_SLOTS) (hr : rhs < MAX_SLOTS)
    (hrel : WasmRel ir cf mem) (hvals : lf.vals = [])
    {v : U64} (hv : evalIRBinOp op (ir.slots lhs) (ir.slots rhs) = some v) :
    let evts := match op with
      | .divu => [WasmObsEvent.divRem64 false false (ir.slots lhs) (ir.slots rhs)]
      | .remu => [WasmObsEvent.divRem64 false true (ir.slots lhs) (ir.slots rhs)]
      | _     => []
    let irEvts := match op with
      | .divu => [IRObsEvent.divRem false (ir.slots lhs) (ir.slots rhs)]
      | .remu => [IRObsEvent.divRem true (ir.slots lhs) (ir.slots rhs)]
      | _     => []
    ∃ n, n ≤ 12 ∧
      StepsTo m n
        { mem := mem, cost := cost
          frames := [{ cf with labels := { lf with rest := compileBinOp dst op lhs rhs ++ cont } :: restLabels }] }
        { mem := mem, cost := cost.add (compileBinOpWasmCost op)
          frames := [{ cf with locals := cf.locals.set! dst (.i64 v),
                               labels := { lf with vals := [], rest := cont } :: restLabels }] }
        evts ∧
      projectWasmObs mem evts = irEvts ∧
      EffEventsBounded evts ir.effects.length := by
  have hdSz : dst < cf.locals.size := by
    rw [hrel.locals_size]; exact Nat.lt_trans hd (by decide : MAX_SLOTS < WASM_TOTAL_LOCALS)
  have hgl := hrel.slots_eq lhs hl
  have hgr := hrel.slots_eq rhs hr
  have hc4 : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 } =
      cost.add { alu := 4 } := by cases cost; simp [WasmCostVec.add]
  have hc5 : ((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 } =
      cost.add { alu := 5 } := by cases cost; simp [WasmCostVec.add]
  cases op with
  | add =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_add ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | sub =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).1
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | mul =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      have hc : (((cost.add { alu := 1 }).add { alu := 1 }).add { mulDiv := 1 }).add { alu := 1 } =
          cost.add { alu := 3, mulDiv := 1 } := by cases cost; simp [WasmCostVec.add]
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).2.1
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | bitAnd =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).2.2.1
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | bitOr =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).2.2.2.1
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | bitXor =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).2.2.2.2.1
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | shl =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).2.2.2.2.2.1
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | shr =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨4, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_bin_alu ..).2.2.2.2.2.2
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc4]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | divu =>
      unfold evalIRBinOp at hv
      by_cases hb0 : (ir.slots rhs == 0#64) = true
      · simp [hb0] at hv
      · have hbf : (ir.slots rhs == 0#64) = false := Bool.eq_false_iff.mpr hb0
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv; subst hv
        have hsafe := compileSafeDivU_no_trap m cf lf restLabels mem cost (.local_set dst :: cont)
          lhs rhs (ir.slots lhs) (ir.slots rhs) hgl hgr
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hsafe
        have hc : (cost.add { alu := 10, mulDiv := 1 }).add { alu := 1 } =
            cost.add { alu := 11, mulDiv := 1 } := by cases cost; simp [WasmCostVec.add]
        have hset : StepsTo m 1
            { mem := mem, cost := cost.add { alu := 10, mulDiv := 1 }
              frames := [{ cf with labels := { lf with vals := .i64 (BitVec.ofNat 64 ((ir.slots lhs).toNat / (ir.slots rhs).toNat)) :: lf.vals,
                                                       rest := .local_set dst :: cont } :: restLabels }] }
            { mem := mem, cost := cost.add { alu := 11, mulDiv := 1 }
              frames := [{ cf with locals := cf.locals.set! dst (.i64 (BitVec.ofNat 64 ((ir.slots lhs).toNat / (ir.slots rhs).toNat))),
                                   labels := { lf with vals := [], rest := cont } :: restLabels }] } [] := by
          rw [hvals, ← hc]
          exact StepsTo.single (step_local_set (hsz := hdSz))
        refine ⟨12, by decide, ?_, by simp [projectWasmObs, projectWasmObsEvent], ?_⟩
        · simpa [compileBinOp, List.append_assoc, compileBinOpWasmCost] using hsafe.trans hset
        · intro e he ea hms; simp at he; subst he; cases hms
  | remu =>
      unfold evalIRBinOp at hv
      by_cases hb0 : (ir.slots rhs == 0#64) = true
      · simp [hb0] at hv
      · have hbf : (ir.slots rhs == 0#64) = false := Bool.eq_false_iff.mpr hb0
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv; subst hv
        have hc : (((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { mulDiv := 1 }).add { alu := 1 } =
            cost.add { alu := 11, mulDiv := 1 } := by cases cost; simp [WasmCostVec.add]
        have hremOk : wasmRemU64 (ir.slots lhs) (ir.slots rhs) =
            .ok (BitVec.ofNat 64 ((ir.slots lhs).toNat % (ir.slots rhs).toNat)) := by
          simp [wasmRemU64, hbf]
        refine ⟨12, by decide, ?_, by simp [projectWasmObs, projectWasmObsEvent], fun e he ea hms => (by simp at he; subst he; cases hms)⟩
        dsimp only [compileBinOp, compileSafeRemU, List.cons_append, List.append_assoc]
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_local_get (hg := hgl))
        apply StepsTo.step (step_local_get (hg := hgr))
        apply StepsTo.step (step_i64_eqz ..)
        rw [hbf]; dsimp only [boolToI32]
        apply StepsTo.step (step_select ..)
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_local_get (hg := hgr))
        apply StepsTo.step (step_local_get (hg := hgr))
        apply StepsTo.step (step_i64_eqz ..)
        rw [hbf]; dsimp only [boolToI32]
        apply StepsTo.step (step_select ..)
        apply StepsTo.step (step_i64_rem_u_ok (hok := hremOk))
        dsimp only [compileBinOpWasmCost]
        rw [hvals, ← hc]
        exact StepsTo.single (step_local_set (hsz := hdSz))
  | eq =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨5, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_eq ..)
      apply StepsTo.step (step_i64_extend_i32_u ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc5, zeroExtend_boolToI32]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | ne =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨5, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_ne ..)
      apply StepsTo.step (step_i64_extend_i32_u ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc5, zeroExtend_boolToI32]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | ult =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨5, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_cmp ..).1
      apply StepsTo.step (step_i64_extend_i32_u ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc5, zeroExtend_boolToI32]
      simpa [BitVec.ult] using StepsTo.single (step_local_set (hsz := hdSz))
  | ule =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      have heq : decide ((ir.slots lhs).toNat ≤ (ir.slots rhs).toNat) = !BitVec.ult (ir.slots rhs) (ir.slots lhs) := by
        unfold BitVec.ult; by_cases h : (ir.slots lhs).toNat ≤ (ir.slots rhs).toNat <;> simp [h] <;> omega
      refine ⟨5, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_cmp ..).2.1
      apply StepsTo.step (step_i64_extend_i32_u ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc5, zeroExtend_boolToI32, heq]
      exact StepsTo.single (step_local_set (hsz := hdSz))
  | ugt =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      refine ⟨5, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_cmp ..).2.2.1
      apply StepsTo.step (step_i64_extend_i32_u ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc5, zeroExtend_boolToI32]
      simpa [BitVec.ult] using StepsTo.single (step_local_set (hsz := hdSz))
  | uge =>
      simp only [evalIRBinOp, Option.some.injEq] at hv; subst hv
      have heq : decide ((ir.slots lhs).toNat ≥ (ir.slots rhs).toNat) = !BitVec.ult (ir.slots lhs) (ir.slots rhs) := by
        unfold BitVec.ult; by_cases h : (ir.slots lhs).toNat ≥ (ir.slots rhs).toNat <;> simp [h] <;> omega
      refine ⟨5, by decide, ?_, rfl, fun _ h => (by cases h)⟩
      dsimp only [compileBinOp, List.cons_append]
      apply StepsTo.step (step_local_get (hg := hgl))
      apply StepsTo.step (step_local_get (hg := hgr))
      apply StepsTo.step (step_i64_cmp ..).2.2.2
      apply StepsTo.step (step_i64_extend_i32_u ..)
      dsimp only [compileBinOpWasmCost]
      rw [hvals, ← hc5, zeroExtend_boolToI32, heq]
      exact StepsTo.single (step_local_set (hsz := hdSz))

/-- Helper: `i32` byte-offset shift `((BitVec.ofNat 32 k) <<< 3).toNat = 8 * k` for `k < MAX_ARRAY_LEN`. -/
private theorem i32_shl3_toNat (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (BitVec.shiftLeft (BitVec.ofNat 32 k) ((3#32 : BitVec 32).toNat % 32)).toNat = 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have h3 : (3#32 : BitVec 32).toNat % 32 = 3 := rfl
  rw [h3]
  change (BitVec.ofNat 32 k <<< 3).toNat = 8 * k
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Helper: `i32` byte-offset shift `((BitVec.ofNat 32 n) <<< 5).toNat = 32 * n` for `n < MAX_EFFECTS`. -/
private theorem i32_shl5_toNat (n : Nat) (hn : n < MAX_EFFECTS) :
    (BitVec.shiftLeft (BitVec.ofNat 32 n) ((5#32 : BitVec 32).toNat % 32)).toNat = 32 * n := by
  unfold MAX_EFFECTS at hn
  have h5 : (5#32 : BitVec 32).toNat % 32 = 5 := rfl
  rw [h5]
  change (BitVec.ofNat 32 n <<< 5).toNat = 32 * n
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Core Generic Structural Lowering Simulation Theorem (`compileStmt_simulates`)**:
    For EVERY well-formed `IRStmt`, every `WasmRel`-coupled frame/memory, and every
    non-faulting `evalIRStmtObs` execution:
    - If `evalIRStmtObs` returns `.cont ir' irObs`, the compiled Wasm instructions transition
      cleanly in `StepsTo` to `cont` preserving `WasmRel ir'`, preserving prior effects,
      matching `projectWasmObs mem' wasmEvts = irObs.events`, and satisfying
      `cost'.le (cost.add (compileStmtWasmCostBound mode stmt))`.
    - If `evalIRStmtObs` returns `.halted ret irObs`, the compiled Wasm instructions halt
      cleanly in `StepsHalt` with `[.i64 ret.reply]`, exact `WASM_RET_BASE` header
      `(ret.status, ret.reply, ret.state.effects.length)`, `WasmRel ret.state`,
      `projectWasmObs memFinal wasmEvts = irObs.events`, and
      `costFinal.le (cost.add (compileStmtWasmCostBound mode stmt))`. -/
theorem compileStmt_simulates (m : WasmModule) (mode : IRMode) :
    ∀ (stmt : IRStmt) (_hwf : stmt.wfSlots)
      (ir : IRState) (cf : CallFrame) (lf : LabelFrame) (restLabels : List LabelFrame)
      (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr),
      WasmRel ir cf mem →
      lf.vals = [] →
      let st0 : ExecState :=
        { mem := mem, cost := cost
          frames := [{ cf with labels := { lf with rest := compileStmt mode stmt ++ cont } :: restLabels }] }
      (∀ ir' irObs,
        evalIRStmtObs mode stmt ir = .cont ir' irObs →
        ∃ n cf' mem' cost' evts,
          n ≤ compileStmtWasmFuelBound stmt ∧
          StepsTo m n st0
            { mem := mem', cost := cost'
              frames := [{ cf' with labels := { lf with vals := [], rest := cont } :: restLabels }] }
            evts ∧
          WasmRel ir' cf' mem' ∧
          ir.effects.length ≤ ir'.effects.length ∧
          EffsPreserved mem mem' ir.effects.length ∧
          EffEventsBounded evts ir'.effects.length ∧
          projectWasmObs mem' evts = irObs.events ∧
          cost'.le (cost.add (compileStmtWasmCostBound mode stmt)) ∧
          (∀ suf, replayWasmObsOfStmt mode stmt ir.effects.length cost (irObs.events ++ suf) =
            some (false, ir'.effects.length, cost', evts, suf))) ∧
      (∀ ret irObs,
        evalIRStmtObs mode stmt ir = .halted ret irObs →
        ∃ n cf' mem' cost' evts,
          n ≤ compileStmtWasmFuelBound stmt ∧
          StepsHalt m n st0 [.i64 ret.reply] mem' cost' evts ∧
          WasmRel ret.state cf' mem' ∧
          ir.effects.length ≤ ret.state.effects.length ∧
          EffsPreserved mem mem' ir.effects.length ∧
          EffEventsBounded evts ret.state.effects.length ∧
          readWasmRetStatus mem' = ret.status ∧
          readWasmRetReply mem' = ret.reply ∧
          readWasmRetEffCnt mem' = BitVec.ofNat 64 ret.state.effects.length ∧
          projectWasmObs mem' evts = irObs.events ∧
          cost'.le (cost.add (compileStmtWasmCostBound mode stmt)) ∧
          (∀ suf, replayWasmObsOfStmt mode stmt ir.effects.length cost (irObs.events ++ suf) =
            some (true, ret.state.effects.length, cost', evts, suf)))
  | .nop, _, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      constructor
      · intro ir' irObs hev
        simp only [evalIRStmtObs, IRStepResultObs.cont.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        refine ⟨0, cf, mem, cost, [], Nat.le_refl _, ?_, hrel, Nat.le_refl _, EffsPreserved.refl _ _,
          fun _ h => (by cases h), rfl, ?_, fun _ => rfl⟩
        · simpa [compileStmt, hvals] using StepsTo.refl _
        · rw [compileStmtWasmCostBound, cost_zero_right]; exact WasmCostVec.le_refl _
      · intro ret irObs hev; simp [evalIRStmtObs] at hev
  | .seq s1 s2, ⟨hw1, hw2⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      have ih1 := compileStmt_simulates m mode s1 hw1 ir cf lf restLabels mem cost
        (compileStmt mode s2 ++ cont) hrel hvals
      constructor
      · intro ir2 irObs hev
        unfold evalIRStmtObs at hev
        cases h1 : evalIRStmtObs mode s1 ir with
        | fault => simp [h1] at hev
        | halted _ _ => simp [h1] at hev
        | cont ir1 o1 =>
            simp only [h1] at hev
            cases h2 : evalIRStmtObs mode s2 ir1 with
            | fault => simp [h2] at hev
            | halted _ _ => simp [h2] at hev
            | cont ir2' o2 =>
                simp only [h2, IRStepResultObs.cont.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ := ih1.1 ir1 o1 h1
                have ih2 := compileStmt_simulates m mode s2 hw2 ir1 cf1 { lf with vals := [] } restLabels
                  mem1 cost1 cont hrel1 rfl
                obtain ⟨n2, cf2, mem2, cost2, ev2, hf2, hs2, hrel2, hle2, hpr2, hb2, hproj2, hc2, hrep2⟩ := ih2.1 ir2' o2 h2
                refine ⟨n1 + n2, cf2, mem2, cost2, ev1 ++ ev2, Nat.add_le_add hf1 hf2, ?_, hrel2,
                  Nat.le_trans hle1 hle2, EffsPreserved.trans hle1 hpr1 hpr2,
                  EffEventsBounded.append (hb1.mono hle2) hb2, ?_, ?_, ?_⟩
                · simpa [compileStmt, List.append_assoc] using hs1.trans hs2
                · rw [projectWasmObs_append, projectWasmObs_congr_effs hb1 hpr2, hproj1, hproj2]; rfl
                · rw [compileStmtWasmCostBound, ← cost_add_assoc]
                  exact WasmCostVec.le_trans hc2 (wasmCostVec_add_le_add hc1 (WasmCostVec.le_refl _))
                · intro suf
                  simp only [replayWasmObsOfStmt, IRObs.append, List.append_assoc, hrep1 (o2.events ++ suf), hrep2 suf]
      · intro ret irObs hev
        unfold evalIRStmtObs at hev
        cases h1 : evalIRStmtObs mode s1 ir with
        | fault => simp [h1] at hev
        | halted r o1 =>
            simp only [h1, IRStepResultObs.halted.injEq] at hev
            obtain ⟨rfl, rfl⟩ := hev
            obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, hc1, hrep1⟩ := ih1.2 r o1 h1
            refine ⟨n1, cf1, mem1, cost1, ev1, Nat.le_trans hf1 (Nat.le_add_right _ _), ?_, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, ?_, ?_⟩
            · simpa [compileStmt, List.append_assoc] using hs1
            · rw [compileStmtWasmCostBound, ← cost_add_assoc]
              exact WasmCostVec.le_trans hc1 (WasmCostVec.le_add_right _ _)
            · intro suf; simp only [replayWasmObsOfStmt, hrep1 suf]
        | cont ir1 o1 =>
            simp only [h1] at hev
            cases h2 : evalIRStmtObs mode s2 ir1 with
            | fault => simp [h2] at hev
            | cont _ _ => simp [h2] at hev
            | halted r o2 =>
                simp only [h2, IRStepResultObs.halted.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ := ih1.1 ir1 o1 h1
                have ih2 := compileStmt_simulates m mode s2 hw2 ir1 cf1 { lf with vals := [] } restLabels
                  mem1 cost1 cont hrel1 rfl
                obtain ⟨n2, cf2, mem2, cost2, ev2, hf2, hs2, hrel2, hle2, hpr2, hb2, hrs, hrr, hre, hproj2, hc2, hrep2⟩ := ih2.2 r o2 h2
                refine ⟨n1 + n2, cf2, mem2, cost2, ev1 ++ ev2, Nat.add_le_add hf1 hf2, ?_, hrel2,
                  Nat.le_trans hle1 hle2, EffsPreserved.trans hle1 hpr1 hpr2,
                  EffEventsBounded.append (hb1.mono hle2) hb2, hrs, hrr, hre, ?_, ?_, ?_⟩
                · simpa [compileStmt, List.append_assoc] using hs1.transHalt hs2
                · rw [projectWasmObs_append, projectWasmObs_congr_effs hb1 hpr2, hproj1, hproj2]; rfl
                · rw [compileStmtWasmCostBound, ← cost_add_assoc]
                  exact WasmCostVec.le_trans hc2 (wasmCostVec_add_le_add hc1 (WasmCostVec.le_refl _))
                · intro suf
                  simp only [replayWasmObsOfStmt, IRObs.append, List.append_assoc, hrep1 (o2.events ++ suf), hrep2 suf]
  | .assignConst dst val, hd, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      have hdSz : dst < cf.locals.size := by rw [hrel.locals_size]; exact Nat.lt_trans hd (by decide : MAX_SLOTS < WASM_TOTAL_LOCALS)
      constructor
      · intro ir' irObs hev
        simp only [evalIRStmtObs, IRStepResultObs.cont.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        have hc : (cost.add { alu := 1 }).add { alu := 1 } = cost.add { alu := 2 } := by
          cases cost; simp [WasmCostVec.add]
        refine ⟨2, { cf with locals := cf.locals.set! dst (.i64 val) }, mem, cost.add { alu := 2 }, [], Nat.le_refl _, ?_,
          wasmRel_setSlot hrel dst hd val, Nat.le_refl _, EffsPreserved.refl _ _,
          fun _ h => (by cases h), rfl, WasmCostVec.le_refl _, fun _ => rfl⟩
        dsimp only [compileStmt, List.cons_append]
        apply StepsTo.step step_i64_const
        rw [hvals, ← hc]
        exact StepsTo.single (step_local_set (hsz := hdSz))
      · intro ret irObs hev; simp [evalIRStmtObs] at hev
  | .assignMov dst src, ⟨hd, hs⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      have hdSz : dst < cf.locals.size := by rw [hrel.locals_size]; exact Nat.lt_trans hd (by decide : MAX_SLOTS < WASM_TOTAL_LOCALS)
      constructor
      · intro ir' irObs hev
        simp only [evalIRStmtObs, IRStepResultObs.cont.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        have hc : (cost.add { alu := 1 }).add { alu := 1 } = cost.add { alu := 2 } := by
          cases cost; simp [WasmCostVec.add]
        refine ⟨2, { cf with locals := cf.locals.set! dst (.i64 (ir.slots src)) }, mem, cost.add { alu := 2 }, [], Nat.le_refl _, ?_,
          wasmRel_setSlot hrel dst hd (ir.slots src), Nat.le_refl _, EffsPreserved.refl _ _,
          fun _ h => (by cases h), rfl, WasmCostVec.le_refl _, fun _ => rfl⟩
        dsimp only [compileStmt, List.cons_append]
        apply StepsTo.step (step_local_get (hg := hrel.slots_eq src hs))
        rw [hvals, ← hc]
        exact StepsTo.single (step_local_set (hsz := hdSz))
      · intro ret irObs hev; simp [evalIRStmtObs] at hev
  | .assignBinOp dst op lhs rhs, ⟨hd, hl, hr⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      constructor
      · intro ir' irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        cases hv : evalIRBinOp op (ir.slots lhs) (ir.slots rhs) with
        | none => simp [hv] at hev
        | some v =>
            simp only [hv, IRStepResultObs.cont.injEq] at hev
            obtain ⟨rfl, rfl⟩ := hev
            obtain ⟨n, hnf, hst, hproj, hbnd⟩ :=
              compileBinOp_simulates m ir cf lf restLabels mem cost cont dst op lhs rhs hd hl hr hrel hvals hv
            refine ⟨n, { cf with locals := cf.locals.set! dst (.i64 v) }, mem,
              cost.add (compileBinOpWasmCost op), _, hnf, hst,
              wasmRel_setSlot hrel dst hd v, Nat.le_refl _, EffsPreserved.refl _ _, hbnd,
              by cases op <;> exact hproj, WasmCostVec.le_refl _,
              fun suf => by cases op <;> rfl⟩
      · intro ret irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        cases hv : evalIRBinOp op (ir.slots lhs) (ir.slots rhs) <;> simp [hv] at hev
  | .select dst c t f, ⟨hd, hc, ht, hf⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      have hdSz : dst < cf.locals.size := by rw [hrel.locals_size]; exact Nat.lt_trans hd (by decide : MAX_SLOTS < WASM_TOTAL_LOCALS)
      constructor
      · intro ir' irObs hev
        simp only [evalIRStmtObs, IRStepResultObs.cont.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        let chosen := if ir.slots c != 0#64 then ir.slots t else ir.slots f
        have hsel : (if (if ir.slots c != 0#64 then 1#32 else 0#32) != 0#32 then Val.i64 (ir.slots t) else Val.i64 (ir.slots f)) =
            Val.i64 chosen := by rw [boolToI32_bne_zero]; cases h : (ir.slots c != 0#64) <;> simp [chosen, h]
        have hcost : ((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 } = cost.add { alu := 7 } := by
          cases cost; simp [WasmCostVec.add]
        refine ⟨7, { cf with locals := cf.locals.set! dst (.i64 chosen) }, mem, cost.add { alu := 7 }, [], Nat.le_refl _, ?_,
          wasmRel_setSlot hrel dst hd chosen, Nat.le_refl _, EffsPreserved.refl _ _,
          fun _ h => (by cases h), rfl, WasmCostVec.le_refl _, fun _ => rfl⟩
        dsimp only [compileStmt, List.cons_append]
        apply StepsTo.step (step_local_get (hg := hrel.slots_eq t ht))
        apply StepsTo.step (step_local_get (hg := hrel.slots_eq f hf))
        apply StepsTo.step (step_local_get (hg := hrel.slots_eq c hc))
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_i64_ne ..)
        apply StepsTo.step (step_select ..)
        rw [hsel, hvals, ← hcost]
        exact StepsTo.single (step_local_set (hsz := hdSz))
      · intro ret irObs hev; simp [evalIRStmtObs] at hev
  | .loadWord dst buf idx, ⟨hd, hi⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      have hdSz : dst < cf.locals.size := by rw [hrel.locals_size]; exact Nat.lt_trans hd (by decide : MAX_SLOTS < WASM_TOTAL_LOCALS)
      constructor
      · intro ir' irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        split at hev
        · rename_i hk
          simp only [IRStepResultObs.cont.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          let k := (ir.slots idx).toNat
          have hshl := i32_shl3_toNat k hk
          have hea : 8 * k + wasmBufBase buf = wasmBufBase buf + 8 * k := Nat.add_comm _ _
          have hbMem : wasmBufBase buf + 8 * k + 8 ≤ mem.bytes.size := by
            rw [hrel.mem_size]
            cases buf <;> (simp only [wasmBufBase, WASM_IN_BASE, WASM_OUT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hk ⊢; omega)
          have hvalEq : readWasmWord mem (wasmBufBase buf + 8 * k) = ir.readBuf buf k := by
            cases buf with
            | inBuf      => exact hrel.in_eq k hk
            | outBuf     => exact hrel.out_eq k hk
            | scratchBuf => exact hrel.scratch_eq k hk
          have hcost : (((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
              { mem := 1 }).add { alu := 1 } = cost.add { alu := 5, mem := 1 } := by
            cases cost; simp [WasmCostVec.add]
          refine ⟨6, { cf with locals := cf.locals.set! dst (.i64 (ir.readBuf buf k)) }, mem,
            cost.add { alu := 5, mem := 1 }, [.memLoad (wasmBufBase buf + 8 * k) 8], Nat.le_refl _, ?_,
            wasmRel_setSlot hrel dst hd (ir.readBuf buf k), Nat.le_refl _, EffsPreserved.refl _ _,
            fun e he ea hms => (by simp at he; subst he; cases hms),
            by simp [projectWasmObs, projectWasmObsEvent, classifyWasmReadAddr_buf buf k hk, k],
            WasmCostVec.le_refl _, fun suf => by dsimp only [replayWasmObsOfStmt, k]; rfl⟩
          dsimp only [compileStmt, List.cons_append]
          apply StepsTo.step (step_local_get (hg := hrel.slots_eq idx hi))
          apply StepsTo.step (step_i32_wrap_i64 ..)
          apply StepsTo.step step_i32_const
          apply StepsTo.step (step_i32_shl ..)
          have hld := @step_i64_load m mem
            ((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 })
            cf lf restLabels
            (BitVec.shiftLeft (BitVec.ofNat 32 k) ((3#32 : BitVec 32).toNat % 32))
            lf.vals (i64MemArg (wasmBufBase buf)) (.local_set dst :: cont)
            (by simp only [i64MemArg, hshl, hea]; exact hbMem)
          simp only [i64MemArg, hshl, hea, hvalEq] at hld
          apply StepsTo.step hld
          rw [hvals, ← hcost]
          exact StepsTo.single (step_local_set (hsz := hdSz))
        · cases hev
      · intro ret irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev; split at hev <;> cases hev
  | .storeWord buf idx val, ⟨hi, hv⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      constructor
      · intro ir' irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        split at hev
        · rename_i hk
          simp only [IRStepResultObs.cont.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          let k := (ir.slots idx).toNat
          let v := ir.slots val
          let ea := wasmWriteBufBase buf + 8 * k
          have hshl := i32_shl3_toNat k hk
          have hea : 8 * k + wasmWriteBufBase buf = ea := Nat.add_comm _ _
          have hbMem : ea + 8 ≤ mem.bytes.size := by
            rw [hrel.mem_size]
            cases buf <;> (simp only [ea, wasmWriteBufBase, WASM_OUT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hk ⊢; omega)
          let mem' := writeWasmWord mem ea v
          have hcost : (((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
              { alu := 1 }).add { mem := 1 } = cost.add { alu := 5, mem := 1 } := by
            cases cost; simp [WasmCostVec.add]
          have hrel' : WasmRel (ir.writeBuf buf k v) cf mem' := by
            refine ⟨hrel.locals_size, by cases buf <;> exact hrel.slots_eq,
              by cases buf <;> exact hrel.eff_cnt_eq,
              by cases buf <;> exact hrel.eff_cnt_le, hrel.res_arity,
              by rw [writeWasmWord_pages _ _ _ hbMem, hrel.mem_pages],
              by rw [writeWasmWord_size _ _ _ hbMem, hrel.mem_size], ?_, ?_, ?_, ?_⟩
            · intro j hj
              rw [readWasmWord_write_disjoint mem ea (WASM_IN_BASE + 8 * j) v hbMem
                (by rw [hrel.mem_size]; simp only [WASM_IN_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hj ⊢; omega)
                (Or.inl (by cases buf <;> (simp only [ea, wasmWriteBufBase, WASM_IN_BASE, WASM_OUT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN] at hk hj ⊢; omega)))]
              cases buf <;> exact hrel.in_eq j hj
            · intro j hj
              cases buf with
              | outBuf =>
                  simp only [IRState.writeBuf]
                  by_cases hjk : j = k
                  · subst hjk
                    have heq : ea = WASM_OUT_BASE + 8 * k := rfl
                    simp only [↓reduceIte]; rw [← heq]; exact readWasmWord_write_same mem ea v hbMem
                  · simp only [hjk, ↓reduceIte]
                    rw [readWasmWord_write_disjoint mem ea (WASM_OUT_BASE + 8 * j) v hbMem
                      (by rw [hrel.mem_size]; simp only [WASM_OUT_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hj ⊢; omega)
                      (by simp only [ea, wasmWriteBufBase]; omega)]
                    exact hrel.out_eq j hj
              | scratchBuf =>
                  rw [readWasmWord_write_disjoint mem ea (WASM_OUT_BASE + 8 * j) v hbMem
                    (by rw [hrel.mem_size]; simp only [WASM_OUT_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hj ⊢; omega)
                    (Or.inl (by simp only [ea, wasmWriteBufBase, WASM_OUT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN] at hk hj ⊢; omega))]
                  exact hrel.out_eq j hj
            · intro j hj
              cases buf with
              | outBuf =>
                  rw [readWasmWord_write_disjoint mem ea (WASM_SCRATCH_BASE + 8 * j) v hbMem
                    (by rw [hrel.mem_size]; simp only [WASM_SCRATCH_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hj ⊢; omega)
                    (Or.inr (by simp only [ea, wasmWriteBufBase, WASM_OUT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN] at hk hj ⊢; omega))]
                  exact hrel.scratch_eq j hj
              | scratchBuf =>
                  simp only [IRState.writeBuf]
                  by_cases hjk : j = k
                  · subst hjk
                    have heq : ea = WASM_SCRATCH_BASE + 8 * k := rfl
                    simp only [↓reduceIte]; rw [← heq]; exact readWasmWord_write_same mem ea v hbMem
                  · simp only [hjk, ↓reduceIte]
                    rw [readWasmWord_write_disjoint mem ea (WASM_SCRATCH_BASE + 8 * j) v hbMem
                      (by rw [hrel.mem_size]; simp only [WASM_SCRATCH_BASE, MAX_ARRAY_LEN, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at hj ⊢; omega)
                      (by simp only [ea, wasmWriteBufBase]; omega)]
                    exact hrel.scratch_eq j hj
            · intro eidx heidx
              have heidx' : eidx < ir.effects.length := by cases buf <;> exact heidx
              have heMax := Nat.lt_of_lt_of_le heidx' hrel.eff_cnt_le
              have hdisjOff : ∀ off, off ≤ 24 →
                  readWasmWord mem' (WASM_EFFECT_BASE + 32 * eidx + off) =
                    readWasmWord mem (WASM_EFFECT_BASE + 32 * eidx + off) := fun off hoff =>
                readWasmWord_write_disjoint mem ea (WASM_EFFECT_BASE + 32 * eidx + off) v hbMem
                  (by rw [hrel.mem_size]; simp only [WASM_EFFECT_BASE, MAX_EFFECTS, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at heMax ⊢; omega)
                  (by cases buf <;> (simp only [ea, wasmWriteBufBase, WASM_OUT_BASE, WASM_EFFECT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN, MAX_EFFECTS] at hk heMax ⊢; omega))
              unfold readWasmEffectAt
              rw [show WASM_EFFECT_BASE + 32 * eidx = WASM_EFFECT_BASE + 32 * eidx + 0 from rfl,
                  hdisjOff 0 (by decide), hdisjOff 8 (by decide), hdisjOff 16 (by decide), hdisjOff 24 (by decide)]
              cases buf <;> exact hrel.effs_eq eidx heidx
          have hpres : EffsPreserved mem mem' ir.effects.length := by
            intro eidx heidx
            have heMax := Nat.lt_of_lt_of_le heidx hrel.eff_cnt_le
            have hdisjOff : ∀ off, off ≤ 24 →
                readWasmWord mem' (WASM_EFFECT_BASE + 32 * eidx + off) =
                  readWasmWord mem (WASM_EFFECT_BASE + 32 * eidx + off) := fun off hoff =>
              readWasmWord_write_disjoint mem ea (WASM_EFFECT_BASE + 32 * eidx + off) v hbMem
                (by rw [hrel.mem_size]; simp only [WASM_EFFECT_BASE, MAX_EFFECTS, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE] at heMax ⊢; omega)
                (by cases buf <;> (simp only [ea, wasmWriteBufBase, WASM_OUT_BASE, WASM_EFFECT_BASE, WASM_SCRATCH_BASE, MAX_ARRAY_LEN, MAX_EFFECTS] at hk heMax ⊢; omega))
            unfold readWasmEffectAt
            rw [show WASM_EFFECT_BASE + 32 * eidx = WASM_EFFECT_BASE + 32 * eidx + 0 from rfl,
                hdisjOff 0 (by decide), hdisjOff 8 (by decide), hdisjOff 16 (by decide), hdisjOff 24 (by decide)]
          have hsteps : StepsTo m 6
              { mem, cost, frames := [{ cf with labels := { lf with rest := compileStmt mode (.storeWord buf idx val) ++ cont } :: restLabels }] }
              { mem := mem', cost := cost.add { alu := 5, mem := 1 },
                frames := [{ cf with labels := { lf with vals := [], rest := cont } :: restLabels }] }
              [.memStore ea 8] := by
            dsimp only [compileStmt, List.cons_append]
            rw [← hvals]
            apply StepsTo.step (step_local_get (hg := hrel.slots_eq idx hi))
            apply StepsTo.step (step_i32_wrap_i64 ..)
            apply StepsTo.step step_i32_const
            apply StepsTo.step (step_i32_shl ..)
            apply StepsTo.step (step_local_get (hg := hrel.slots_eq val hv))
            have hf := @step_i64_store m mem
              (((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 })
              cf lf restLabels
              (BitVec.shiftLeft (BitVec.ofNat 32 k) ((3#32 : BitVec 32).toNat % 32)) v [] (i64MemArg (wasmWriteBufBase buf)) cont
              (by simp only [i64MemArg, hshl, hea]; exact hbMem)
            simp only [i64MemArg, hshl, hea] at hf
            simp only [hvals, List.nil_append, ← hcost]
            exact StepsTo.single hf
          have hlenEq : (ir.writeBuf buf k v).effects.length = ir.effects.length := by cases buf <;> rfl
          refine ⟨6, cf, mem', cost.add { alu := 5, mem := 1 }, [.memStore ea 8], Nat.le_refl _, hsteps, hrel',
            by rw [hlenEq]; exact Nat.le_refl _, hpres, ?_, ?_,
            WasmCostVec.le_refl _, fun suf => by simp [replayWasmObsOfStmt, ea, k]⟩
          · intro e he ea0 hms hw
            simp at he; subst he; cases hms
            rw [classifyWasmWriteAddr_buf buf k hk] at hw; cases hw
          · simp only [projectWasmObs, projectWasmObsEvent, List.filterMap_cons, List.filterMap_nil,
              ea, classifyWasmWriteAddr_buf buf k hk]
            rfl
        · cases hev
      · intro ret irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev; split at hev <;> cases hev
  | .emitEffect tag a0 a1 a2, ⟨ht, h0, h1, h2⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      constructor
      · intro ir' irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        split at hev
        · rename_i heffLt
          simp only [IRStepResultObs.cont.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          let n := ir.effects.length
          let eff : EffectRecord := { tag := ir.slots tag, arg0 := ir.slots a0, arg1 := ir.slots a1, arg2 := ir.slots a2 }
          let base := WASM_EFFECT_BASE + 32 * n
          have hn64 : (BitVec.ofNat 64 n).toNat = n := bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at heffLt; omega)
          have hshl := i32_shl5_toNat n heffLt
          have h17sz : EFF_ADDR_LOCAL < cf.locals.size := by rw [hrel.locals_size]; decide
          have h16sz : EFF_COUNT_LOCAL < cf.locals.size := by rw [hrel.locals_size]; decide
          let cf1 := { cf with locals := cf.locals.set! EFF_ADDR_LOCAL (.i32 (BitVec.shiftLeft (BitVec.ofNat 32 n) 5)) }
          let cf2 := { cf1 with locals := cf1.locals.set! EFF_COUNT_LOCAL (.i64 (BitVec.ofNat 64 (n + 1))) }
          have hcf1Sz : cf1.locals.size = WASM_TOTAL_LOCALS := by rw [array_size_set!, hrel.locals_size]
          have hcf1Slot : ∀ s, s < MAX_SLOTS → cf1.locals[s]? = some (.i64 (ir.slots s)) := fun s hs => by
            rw [array_getElem?_set! cf.locals EFF_ADDR_LOCAL s _ h17sz]
            have hne : s ≠ EFF_ADDR_LOCAL := by unfold MAX_SLOTS EFF_ADDR_LOCAL at *; omega
            simp [hne, hrel.slots_eq s hs]
          have hcf1Eff : cf1.locals[EFF_COUNT_LOCAL]? = some (.i64 (BitVec.ofNat 64 n)) := by
            rw [array_getElem?_set! cf.locals EFF_ADDR_LOCAL EFF_COUNT_LOCAL _ h17sz]
            have hne : EFF_COUNT_LOCAL ≠ EFF_ADDR_LOCAL := by decide
            simp [hne, hrel.eff_cnt_eq, n]
          have hcf1Addr : cf1.locals[EFF_ADDR_LOCAL]? = some (.i32 (BitVec.shiftLeft (BitVec.ofNat 32 n) 5)) := by
            rw [array_getElem?_set! cf.locals EFF_ADDR_LOCAL EFF_ADDR_LOCAL _ h17sz]; simp
          have hb0 : base + 8 ≤ mem.bytes.size := by rw [hrel.mem_size]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega
          let m1 := writeWasmWord mem base eff.tag
          have hm1sz : m1.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb0, hrel.mem_size]
          have hb1 : base + 8 + 8 ≤ m1.bytes.size := by rw [hm1sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega
          let m2 := writeWasmWord m1 (base + 8) eff.arg0
          have hm2sz : m2.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb1, hm1sz]
          have hb2 : base + 16 + 8 ≤ m2.bytes.size := by rw [hm2sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega
          let m3 := writeWasmWord m2 (base + 16) eff.arg1
          have hm3sz : m3.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb2, hm2sz]
          have hb3 : base + 24 + 8 ≤ m3.bytes.size := by rw [hm3sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega
          let m4 := writeWasmWord m3 (base + 24) eff.arg2
          have hm4sz : m4.bytes.size = WASM_MEM_BYTES := by rw [writeWasmWord_size _ _ _ hb3, hm3sz]
          have hm4pg : m4.pages = WASM_PAGES := by
            rw [writeWasmWord_pages _ _ _ hb3, writeWasmWord_pages _ _ _ hb2,
                writeWasmWord_pages _ _ _ hb1, writeWasmWord_pages _ _ _ hb0, hrel.mem_pages]
          have hdisjOutside : ∀ ea, (ea + 8 ≤ base ∨ base + 32 ≤ ea) → ea + 8 ≤ WASM_MEM_BYTES →
              readWasmWord m4 ea = readWasmWord mem ea := fun ea hd hsz => by
            rw [readWasmWord_write_disjoint m3 (base + 24) ea _ hb3 (by rw [hm3sz]; omega) (by omega),
                readWasmWord_write_disjoint m2 (base + 16) ea _ hb2 (by rw [hm2sz]; omega) (by omega),
                readWasmWord_write_disjoint m1 (base + 8) ea _ hb1 (by rw [hm1sz]; omega) (by omega),
                readWasmWord_write_disjoint mem base ea _ hb0 (by rw [hrel.mem_size]; omega) (by omega)]
          have heffNew : readWasmEffectAt m4 n = eff := by
            unfold readWasmEffectAt
            have ht' : readWasmWord m4 base = eff.tag := by
              rw [readWasmWord_write_disjoint m3 (base + 24) base _ hb3 (by rw [hm3sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
                  readWasmWord_write_disjoint m2 (base + 16) base _ hb2 (by rw [hm2sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
                  readWasmWord_write_disjoint m1 (base + 8) base _ hb1 (by rw [hm1sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
                  readWasmWord_write_same mem base eff.tag hb0]
            have h0' : readWasmWord m4 (base + 8) = eff.arg0 := by
              rw [readWasmWord_write_disjoint m3 (base + 24) (base + 8) _ hb3 (by rw [hm3sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
                  readWasmWord_write_disjoint m2 (base + 16) (base + 8) _ hb2 (by rw [hm2sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
                  readWasmWord_write_same m1 (base + 8) eff.arg0 hb1]
            have h1' : readWasmWord m4 (base + 16) = eff.arg1 := by
              rw [readWasmWord_write_disjoint m3 (base + 24) (base + 16) _ hb3 (by rw [hm3sz]; unfold base WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega) (Or.inl (by omega)),
                  readWasmWord_write_same m2 (base + 16) eff.arg1 hb2]
            have h2' : readWasmWord m4 (base + 24) = eff.arg2 :=
              readWasmWord_write_same m3 (base + 24) eff.arg2 hb3
            change EffectRecord.mk (readWasmWord m4 base) (readWasmWord m4 (base + 8))
              (readWasmWord m4 (base + 16)) (readWasmWord m4 (base + 24)) = eff
            rw [ht', h0', h1', h2']
          have hpres : EffsPreserved mem m4 n := by
            intro idx hidx
            unfold readWasmEffectAt
            rw [hdisjOutside _ (Or.inl (by unfold base; omega)) (by unfold WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega),
                hdisjOutside _ (Or.inl (by unfold base; omega)) (by unfold WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega),
                hdisjOutside _ (Or.inl (by unfold base; omega)) (by unfold WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega),
                hdisjOutside _ (Or.inl (by unfold base; omega)) (by unfold WASM_EFFECT_BASE MAX_EFFECTS WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega)]
          have hrel' : WasmRel (ir.pushEffect eff) cf2 m4 := by
            have h16sz1 : EFF_COUNT_LOCAL < cf1.locals.size := by rw [hcf1Sz]; decide
            refine ⟨by rw [array_size_set!, hcf1Sz], ?_, ?_, by simp [IRState.pushEffect]; omega,
              hrel.res_arity, hm4pg, hm4sz, ?_, ?_, ?_, ?_⟩
            · intro s hs
              rw [array_getElem?_set! cf1.locals EFF_COUNT_LOCAL s _ h16sz1]
              have hne : s ≠ EFF_COUNT_LOCAL := by unfold MAX_SLOTS EFF_COUNT_LOCAL at *; omega
              simp [hne, hcf1Slot s hs, IRState.pushEffect]
            · rw [array_getElem?_set! cf1.locals EFF_COUNT_LOCAL EFF_COUNT_LOCAL _ h16sz1]
              simp [IRState.pushEffect, n]
            · intro k hk
              rw [hdisjOutside _ (Or.inl (by unfold base WASM_IN_BASE WASM_EFFECT_BASE MAX_ARRAY_LEN at *; omega))
                (by unfold WASM_IN_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega)]
              exact hrel.in_eq k hk
            · intro k hk
              rw [hdisjOutside _ (Or.inl (by unfold base WASM_OUT_BASE WASM_EFFECT_BASE MAX_ARRAY_LEN at *; omega))
                (by unfold WASM_OUT_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega)]
              exact hrel.out_eq k hk
            · intro k hk
              rw [hdisjOutside _ (Or.inr (by unfold base WASM_SCRATCH_BASE WASM_EFFECT_BASE MAX_EFFECTS at *; omega))
                (by unfold WASM_SCRATCH_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega)]
              exact hrel.scratch_eq k hk
            · intro idx hidx
              have hidx' : idx < n + 1 := by simpa [IRState.pushEffect, n] using hidx
              by_cases hlt : idx < n
              · rw [hpres idx hlt, hrel.effs_eq idx hlt]
                simp [IRState.pushEffect, List.getElem_append_left hlt]
              · have heq : idx = n := by omega
                subst heq
                rw [heffNew]
                simp only [IRState.pushEffect]
                rw [List.getElem_append_right (Nat.le_refl n)]
                simp
          have hcost : (((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
              { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
              { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
              { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
              { alu := 1 }).add { alu := 1 } = cost.add { alu := 16, mem := 4 } := by
            cases cost; simp [WasmCostVec.add]
          let evts : List WasmObsEvent :=
            [.memStore base 8, .memStore (base + 8) 8, .memStore (base + 16) 8, .memStore (base + 24) 8]
          have hsteps : StepsTo m 20
              { mem, cost, frames := [{ cf with labels := { lf with rest := compileStmt mode (.emitEffect tag a0 a1 a2) ++ cont } :: restLabels }] }
              { mem := m4, cost := cost.add { alu := 16, mem := 4 }
                frames := [{ cf2 with labels := { lf with vals := [], rest := cont } :: restLabels }] } evts := by
            have hea0 : 32 * n + WASM_EFFECT_BASE = base := by unfold base; omega
            have hea1 : 32 * n + (WASM_EFFECT_BASE + 8) = base + 8 := by unfold base; omega
            have hea2 : 32 * n + (WASM_EFFECT_BASE + 16) = base + 16 := by unfold base; omega
            have hea3 : 32 * n + (WASM_EFFECT_BASE + 24) = base + 24 := by unfold base; omega
            have hadd1 : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := bv64_ofNat_add n 1
            have h16sz1 : EFF_COUNT_LOCAL < cf1.locals.size := by rw [hcf1Sz]; decide
            have h5mod : (5#32 : BitVec 32).toNat % 32 = 5 := rfl
            let addr32 : BitVec 32 := (BitVec.ofNat 32 n).shiftLeft 5
            have hshl5 : addr32.toNat = 32 * n := by simpa [addr32, h5mod] using hshl
            let c6 := ((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }
            let c6' := c6.add { alu := 1 }
            let c9 := ((c6'.add { mem := 1 }).add { alu := 1 }).add { alu := 1 }
            let c12 := ((c9.add { mem := 1 }).add { alu := 1 }).add { alu := 1 }
            let c15 := ((c12.add { mem := 1 }).add { alu := 1 }).add { alu := 1 }
            let r1 : List Instr :=
              .local_get EFF_ADDR_LOCAL :: .local_get a0 :: .i64_store (i64MemArg (WASM_EFFECT_BASE + 8)) ::
              .local_get EFF_ADDR_LOCAL :: .local_get a1 :: .i64_store (i64MemArg (WASM_EFFECT_BASE + 16)) ::
              .local_get EFF_ADDR_LOCAL :: .local_get a2 :: .i64_store (i64MemArg (WASM_EFFECT_BASE + 24)) ::
              .local_get EFF_COUNT_LOCAL :: .i64_const 1#64 :: .i64_add :: .local_set EFF_COUNT_LOCAL :: cont
            let r2 : List Instr :=
              .local_get EFF_ADDR_LOCAL :: .local_get a1 :: .i64_store (i64MemArg (WASM_EFFECT_BASE + 16)) ::
              .local_get EFF_ADDR_LOCAL :: .local_get a2 :: .i64_store (i64MemArg (WASM_EFFECT_BASE + 24)) ::
              .local_get EFF_COUNT_LOCAL :: .i64_const 1#64 :: .i64_add :: .local_set EFF_COUNT_LOCAL :: cont
            let r3 : List Instr :=
              .local_get EFF_ADDR_LOCAL :: .local_get a2 :: .i64_store (i64MemArg (WASM_EFFECT_BASE + 24)) ::
              .local_get EFF_COUNT_LOCAL :: .i64_const 1#64 :: .i64_add :: .local_set EFF_COUNT_LOCAL :: cont
            let r4 : List Instr :=
              .local_get EFF_COUNT_LOCAL :: .i64_const 1#64 :: .i64_add :: .local_set EFF_COUNT_LOCAL :: cont
            dsimp only [compileStmt, List.cons_append]
            rw [hvals]
            apply StepsTo.step (step_local_get (hg := hrel.eff_cnt_eq))
            apply StepsTo.step (step_i32_wrap_i64 ..)
            rw [hn64]
            apply StepsTo.step step_i32_const
            apply StepsTo.step (step_i32_shl ..)
            rw [h5mod]
            apply StepsTo.step (step_local_tee (hsz := h17sz))
            change StepsTo m 15
              ({ mem := mem, cost := c6,
                 frames := [{ cf1 with labels := ({ lf with vals := [.i32 addr32], rest := .local_get tag :: .i64_store (i64MemArg WASM_EFFECT_BASE) :: r1 }) :: restLabels }] } : ExecState)
              ({ mem := m4, cost := cost.add { alu := 16, mem := 4 },
                 frames := [{ cf2 with labels := ({ lf with vals := [], rest := cont }) :: restLabels }] } : ExecState) evts
            apply StepsTo.step (step_local_get (hg := hcf1Slot tag ht))
            have hs0 := @step_i64_store m mem c6' cf1 lf restLabels
              addr32 eff.tag [] (i64MemArg WASM_EFFECT_BASE) r1
              (by simp only [i64MemArg, hshl5, hea0]; exact hb0)
            simp only [i64MemArg, hshl5, hea0] at hs0
            apply StepsTo.step hs0
            dsimp only [r1]
            apply StepsTo.step (step_local_get (hg := hcf1Addr))
            apply StepsTo.step (step_local_get (hg := hcf1Slot a0 h0))
            have hs1 := @step_i64_store m m1 c9 cf1 lf restLabels
              addr32 eff.arg0 [] (i64MemArg (WASM_EFFECT_BASE + 8)) r2
              (by simp only [i64MemArg, hshl5, hea1]; exact hb1)
            simp only [i64MemArg, hshl5, hea1] at hs1
            apply StepsTo.step hs1
            dsimp only [r2]
            apply StepsTo.step (step_local_get (hg := hcf1Addr))
            apply StepsTo.step (step_local_get (hg := hcf1Slot a1 h1))
            have hs2 := @step_i64_store m m2 c12 cf1 lf restLabels
              addr32 eff.arg1 [] (i64MemArg (WASM_EFFECT_BASE + 16)) r3
              (by simp only [i64MemArg, hshl5, hea2]; exact hb2)
            simp only [i64MemArg, hshl5, hea2] at hs2
            apply StepsTo.step hs2
            dsimp only [r3]
            apply StepsTo.step (step_local_get (hg := hcf1Addr))
            apply StepsTo.step (step_local_get (hg := hcf1Slot a2 h2))
            have hs3 := @step_i64_store m m3 c15 cf1 lf restLabels
              addr32 eff.arg2 [] (i64MemArg (WASM_EFFECT_BASE + 24)) r4
              (by simp only [i64MemArg, hshl5, hea3]; exact hb3)
            simp only [i64MemArg, hshl5, hea3] at hs3
            apply StepsTo.step hs3
            dsimp only [r4]
            apply StepsTo.step (step_local_get (hg := hcf1Eff))
            apply StepsTo.step step_i64_const
            apply StepsTo.step (step_i64_add ..)
            rw [hadd1]
            have hcost' : ((((c15.add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 } =
                cost.add { alu := 16, mem := 4 } := hcost
            rw [← hcost']
            exact StepsTo.single (step_local_set (hsz := h16sz1))
          have hproj : projectWasmObs m4 evts = [.effect eff] := by
            have hw0 : classifyWasmWriteAddr base = none := classifyWasmWriteAddr_eff n 0 heffLt (by decide)
            have hc0 : classifyWasmEffectCommitAddr base = none := classifyWasmEffectCommitAddr_noncommit n 0 heffLt (Or.inl rfl)
            simp only [evts, projectWasmObs, List.filterMap_cons, List.filterMap_nil, projectWasmObsEvent,
              hw0, hc0, base,
              classifyWasmWriteAddr_eff n 8 heffLt (by decide),
              classifyWasmWriteAddr_eff n 16 heffLt (by decide),
              classifyWasmWriteAddr_eff n 24 heffLt (by decide),
              classifyWasmEffectCommitAddr_noncommit n 8 heffLt (Or.inr (Or.inl rfl)),
              classifyWasmEffectCommitAddr_noncommit n 16 heffLt (Or.inr (Or.inr rfl)),
              classifyWasmEffectCommitAddr_commit n heffLt,
              heffNew]
          have hbnd : EffEventsBounded evts (ir.pushEffect eff).effects.length := by
            intro e he ea hms _ idx hidx
            simp only [evts, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · cases hms; rw [show base = WASM_EFFECT_BASE + 32 * n + 0 from rfl,
                classifyWasmEffectCommitAddr_noncommit n 0 heffLt (Or.inl rfl)] at hidx; cases hidx
            · cases hms; rw [classifyWasmEffectCommitAddr_noncommit n 8 heffLt (Or.inr (Or.inl rfl))] at hidx; cases hidx
            · cases hms; rw [classifyWasmEffectCommitAddr_noncommit n 16 heffLt (Or.inr (Or.inr rfl))] at hidx; cases hidx
            · cases hms; rw [classifyWasmEffectCommitAddr_commit n heffLt] at hidx
              cases hidx; simp [IRState.pushEffect, n]
          refine ⟨20, cf2, m4, cost.add { alu := 16, mem := 4 }, evts, Nat.le_refl _, hsteps, hrel',
            by simp [IRState.pushEffect], hpres, hbnd, hproj, WasmCostVec.le_refl _,
            fun suf => by simp [replayWasmObsOfStmt, IRState.pushEffect, evts, base, n]⟩
        · cases hev
      · intro ret irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev; split at hev <;> cases hev
  | .ifThenElse cond t e, ⟨hc, ht, he⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      let taken := ir.slots cond != 0#64
      let chosen := if taken then compileStmt mode t else compileStmt mode e
      let innerLf : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := chosen }
      let outerLf : LabelFrame := { lf with vals := [], rest := cont }
      have hpreCost : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
          cost.add { alu := 3, branch := 1 } := by cases cost; simp [WasmCostVec.add]
      have hpre : StepsTo m 4
          { mem := mem, cost := cost
            frames := [{ cf with labels := { lf with rest := compileStmt mode (.ifThenElse cond t e) ++ cont } :: restLabels }] }
          { mem := mem, cost := cost.add { alu := 3, branch := 1 }
            frames := [{ cf with labels := innerLf :: outerLf :: restLabels }] }
          [.branch taken] := by
        dsimp only [compileStmt, List.cons_append]
        apply StepsTo.step (step_local_get (hg := hrel.slots_eq cond hc))
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_i64_ne ..)
        rw [hvals, ← hpreCost]
        dsimp only [innerLf, outerLf, chosen, taken]
        rcases Bool.eq_false_or_eq_true (ir.slots cond != 0#64) with htk | htk <;> (
          simp only [htk, boolToI32, List.nil_append]
          exact StepsTo.single (step_if_empty ..))
      have hbrBnd : ∀ b k, EffEventsBounded [.branch b] k := fun b k x hx ea hms => by
        simp at hx; subst hx; cases hms
      constructor
      · intro ir' irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        cases htk : taken with
        | true =>
            have htk' : (ir.slots cond != 0#64) = true := htk
            simp only [htk', ↓reduceIte] at hev
            cases htb : evalIRStmtObs mode t ir with
            | fault => simp [htb] at hev
            | halted _ _ => simp [htb] at hev
            | cont ir1 o1 =>
                simp only [htb, IRStepResultObs.cont.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                have ihT := compileStmt_simulates m mode t ht ir cf { innerLf with rest := [] }
                  (outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [] hrel rfl
                obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ := ihT.1 ir1 o1 htb
                have hpopIf : StepsTo m 1
                    { mem := mem1, cost := cost1
                      frames := [{ cf1 with labels := { innerLf with vals := [], rest := [] } :: outerLf :: restLabels }] }
                    { mem := mem1, cost := cost1
                      frames := [{ cf1 with labels := outerLf :: restLabels }] } [] := by
                  exact StepsTo.single (by simp [stepWasmObs, innerLf])
                have hinnerEq : { innerLf with rest := compileStmt mode t ++ [] } = innerLf := by
                  simp [innerLf, chosen, htk]
                rw [hinnerEq] at hs1
                refine ⟨4 + n1 + 1, cf1, mem1, cost1, [.branch true] ++ ev1,
                  by simp only [compileStmtWasmFuelBound]; have := Nat.le_max_left (compileStmtWasmFuelBound t) (compileStmtWasmFuelBound e); omega,
                  ?_, hrel1, hle1, hpr1,
                  EffEventsBounded.append (hbrBnd true _) hb1, ?_, ?_, ?_⟩
                · simpa [htk, List.append_nil] using (hpre.trans hs1).trans hpopIf
                · rw [projectWasmObs_append, hproj1]; rfl
                · rw [compileStmtWasmCostBound, ← cost_add_assoc]
                  exact WasmCostVec.le_trans hc1
                    (wasmCostVec_add_le_add (WasmCostVec.le_refl _) (wasmCostVec_le_max_left _ _))
                · intro suf
                  simp only [IRObs.append, List.cons_append, List.nil_append, replayWasmObsOfStmt, hrep1 suf]
        | false =>
            have htk' : (ir.slots cond != 0#64) = false := htk
            simp only [htk', Bool.false_eq_true, ↓reduceIte] at hev
            cases heb : evalIRStmtObs mode e ir with
            | fault => simp [heb] at hev
            | halted _ _ => simp [heb] at hev
            | cont ir1 o1 =>
                simp only [heb, IRStepResultObs.cont.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                have ihE := compileStmt_simulates m mode e he ir cf { innerLf with rest := [] }
                  (outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [] hrel rfl
                obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ := ihE.1 ir1 o1 heb
                have hpopIf : StepsTo m 1
                    { mem := mem1, cost := cost1
                      frames := [{ cf1 with labels := { innerLf with vals := [], rest := [] } :: outerLf :: restLabels }] }
                    { mem := mem1, cost := cost1
                      frames := [{ cf1 with labels := outerLf :: restLabels }] } [] := by
                  exact StepsTo.single (by simp [stepWasmObs, innerLf])
                have hinnerEq : { innerLf with rest := compileStmt mode e ++ [] } = innerLf := by
                  simp [innerLf, chosen, htk]
                rw [hinnerEq] at hs1
                refine ⟨4 + n1 + 1, cf1, mem1, cost1, [.branch false] ++ ev1,
                  by simp only [compileStmtWasmFuelBound]; have := Nat.le_max_right (compileStmtWasmFuelBound t) (compileStmtWasmFuelBound e); omega,
                  ?_, hrel1, hle1, hpr1,
                  EffEventsBounded.append (hbrBnd false _) hb1, ?_, ?_, ?_⟩
                · simpa [htk, List.append_nil] using (hpre.trans hs1).trans hpopIf
                · rw [projectWasmObs_append, hproj1]; rfl
                · rw [compileStmtWasmCostBound, ← cost_add_assoc]
                  exact WasmCostVec.le_trans hc1
                    (wasmCostVec_add_le_add (WasmCostVec.le_refl _) (wasmCostVec_le_max_right _ _))
                · intro suf
                  simp only [IRObs.append, List.cons_append, List.nil_append, replayWasmObsOfStmt, hrep1 suf]
      · intro ret irObs hev
        unfold evalIRStmtObs at hev; dsimp only at hev
        cases htk : taken with
        | true =>
            have htk' : (ir.slots cond != 0#64) = true := htk
            simp only [htk', ↓reduceIte] at hev
            cases htb : evalIRStmtObs mode t ir with
            | fault => simp [htb] at hev
            | cont _ _ => simp [htb] at hev
            | halted r o1 =>
                simp only [htb, IRStepResultObs.halted.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                have ihT := compileStmt_simulates m mode t ht ir cf { innerLf with rest := [] }
                  (outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [] hrel rfl
                obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, hc1, hrep1⟩ := ihT.2 r o1 htb
                have hinnerEq : { innerLf with rest := compileStmt mode t ++ [] } = innerLf := by
                  simp [innerLf, chosen, htk]
                rw [hinnerEq] at hs1
                refine ⟨4 + n1, cf1, mem1, cost1, [.branch true] ++ ev1,
                  by simp only [compileStmtWasmFuelBound]; have := Nat.le_max_left (compileStmtWasmFuelBound t) (compileStmtWasmFuelBound e); omega,
                  ?_, hrel1, hle1, hpr1,
                  EffEventsBounded.append (hbrBnd true _) hb1, hrs, hrr, hre, ?_, ?_, ?_⟩
                · simpa [htk] using hpre.transHalt hs1
                · rw [projectWasmObs_append, hproj1]; rfl
                · rw [compileStmtWasmCostBound, ← cost_add_assoc]
                  exact WasmCostVec.le_trans hc1
                    (wasmCostVec_add_le_add (WasmCostVec.le_refl _) (wasmCostVec_le_max_left _ _))
                · intro suf
                  simp only [IRObs.append, List.cons_append, List.nil_append, replayWasmObsOfStmt, hrep1 suf]
        | false =>
            have htk' : (ir.slots cond != 0#64) = false := htk
            simp only [htk', Bool.false_eq_true, ↓reduceIte] at hev
            cases heb : evalIRStmtObs mode e ir with
            | fault => simp [heb] at hev
            | cont _ _ => simp [heb] at hev
            | halted r o1 =>
                simp only [heb, IRStepResultObs.halted.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                have ihE := compileStmt_simulates m mode e he ir cf { innerLf with rest := [] }
                  (outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [] hrel rfl
                obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, hc1, hrep1⟩ := ihE.2 r o1 heb
                have hinnerEq : { innerLf with rest := compileStmt mode e ++ [] } = innerLf := by
                  simp [innerLf, chosen, htk]
                rw [hinnerEq] at hs1
                refine ⟨4 + n1, cf1, mem1, cost1, [.branch false] ++ ev1,
                  by simp only [compileStmtWasmFuelBound]; have := Nat.le_max_right (compileStmtWasmFuelBound t) (compileStmtWasmFuelBound e); omega,
                  ?_, hrel1, hle1, hpr1,
                  EffEventsBounded.append (hbrBnd false _) hb1, hrs, hrr, hre, ?_, ?_, ?_⟩
                · simpa [htk] using hpre.transHalt hs1
                · rw [projectWasmObs_append, hproj1]; rfl
                · rw [compileStmtWasmCostBound, ← cost_add_assoc]
                  exact WasmCostVec.le_trans hc1
                    (wasmCostVec_add_le_add (WasmCostVec.le_refl _) (wasmCostVec_le_max_right _ _))
                · intro suf
                  simp only [IRObs.append, List.cons_append, List.nil_append, replayWasmObsOfStmt, hrep1 suf]
  | .whileLoop bound cond body, ⟨hc, hb⟩, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      let loopBody : List Instr :=
        [.local_get cond, .i64_const 0#64, .i64_ne, .if_ .empty (compileStmt mode body ++ [.br 1]) none]
      let loopLf : LabelFrame := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := loopBody }
      let outerLf : LabelFrame := { lf with vals := [], rest := cont }
      have henter : StepsTo m 1
          { mem := mem, cost := cost
            frames := [{ cf with labels := { lf with rest := compileStmt mode (.whileLoop bound cond body) ++ cont } :: restLabels }] }
          { mem := mem, cost := cost.add { branch := 1 }
            frames := [{ cf with labels := loopLf :: outerLf :: restLabels }] } [] := by
        dsimp only [compileStmt, List.cons_append]
        have hst := step_loop_empty m mem cost cf lf restLabels loopBody cont
        simpa [loopLf, loopBody, outerLf, hvals] using StepsTo.single hst
      have hloop := whileSim m mode cond body hc hb
        (fun ir' cf' lf' restL' mem' cost' cont' hrel' hvals' =>
          compileStmt_simulates m mode body hb ir' cf' lf' restL' mem' cost' cont' hrel' hvals')
        outerLf restLabels bound ir cf mem (cost.add { branch := 1 }) hrel
      have hcbEq : (cost.add { branch := 1 }).add
          (WasmCostVec.add { alu := 3, branch := 1 }
            (wasmCostScale bound (WasmCostVec.add { alu := 3, branch := 2 } (compileStmtWasmCostBound mode body)))) =
          cost.add (compileStmtWasmCostBound mode (.whileLoop bound cond body)) := by
        cases cost; simp [compileStmtWasmCostBound, WasmCostVec.add]; omega
      constructor
      · intro ir' irObs hev
        obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ := hloop.1 ir' irObs hev
        refine ⟨1 + n1, cf1, mem1, cost1, ev1, by simp only [compileStmtWasmFuelBound]; omega,
          ?_, hrel1, hle1, hpr1, hb1, hproj1, hcbEq ▸ hc1, hrep1⟩
        simpa using henter.trans hs1
      · intro ret irObs hev
        obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, hc1, hrep1⟩ := hloop.2 ret irObs hev
        refine ⟨1 + n1, cf1, mem1, cost1, ev1, by simp only [compileStmtWasmFuelBound]; omega,
          ?_, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, hcbEq ▸ hc1, hrep1⟩
        simpa using henter.transHalt hs1
  | .returnOk val, hv, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      constructor
      · intro ir' irObs hev; unfold evalIRStmtObs at hev; cases mode <;> simp at hev
      · intro ret irObs hev
        have hret := compileReturnLocal_simulates m ir cf lf restLabels mem cost cont 1#64 val hv hrel hvals
        obtain ⟨hst, hrel3, hpr, hbnd, hrs, hrr, hre⟩ := hret
        have hproj : ∀ mem3, projectWasmObs mem3
            [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
              .memStore (WASM_RET_BASE + 16) 8, .ret, .halt (cost.add { alu := 7, mem := 3, branch := 1 }) ] = [] := fun mem3 => by
          have hw0 : classifyWasmWriteAddr WASM_RET_BASE = none := classifyWasmWriteAddr_ret 0 (by decide)
          have he0 : classifyWasmEffectCommitAddr WASM_RET_BASE = none := classifyWasmEffectCommitAddr_ret 0 (by decide)
          simp only [projectWasmObs, List.filterMap_cons, List.filterMap_nil, projectWasmObsEvent,
            hw0, he0, classifyWasmWriteAddr_ret 8 (by decide), classifyWasmWriteAddr_ret 16 (by decide),
            classifyWasmEffectCommitAddr_ret 8 (by decide), classifyWasmEffectCommitAddr_ret 16 (by decide)]
        cases mode <;> (
          simp only [evalIRStmtObs, IRStepResultObs.halted.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          exact ⟨11, cf, _, _, _, Nat.le_refl _, hst, hrel3, Nat.le_refl _, hpr, hbnd, hrs, hrr, hre,
            hproj _, WasmCostVec.le_refl _, fun _ => rfl⟩)
  | .returnReject err, he, ir, cf, lf, restLabels, mem, cost, cont, hrel, hvals => by
      constructor
      · intro ir' irObs hev; unfold evalIRStmtObs at hev; cases mode <;> simp at hev
      · intro ret irObs hev
        have hproj : ∀ mem3, projectWasmObs mem3
            [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
              .memStore (WASM_RET_BASE + 16) 8, .ret, .halt (cost.add { alu := 7, mem := 3, branch := 1 }) ] = [] := fun mem3 => by
          have hw0 : classifyWasmWriteAddr WASM_RET_BASE = none := classifyWasmWriteAddr_ret 0 (by decide)
          have he0 : classifyWasmEffectCommitAddr WASM_RET_BASE = none := classifyWasmEffectCommitAddr_ret 0 (by decide)
          simp only [projectWasmObs, List.filterMap_cons, List.filterMap_nil, projectWasmObsEvent,
            hw0, he0, classifyWasmWriteAddr_ret 8 (by decide), classifyWasmWriteAddr_ret 16 (by decide),
            classifyWasmEffectCommitAddr_ret 8 (by decide), classifyWasmEffectCommitAddr_ret 16 (by decide)]
        cases mode with
        | pure =>
            simp only [evalIRStmtObs, IRStepResultObs.halted.injEq] at hev
            obtain ⟨rfl, rfl⟩ := hev
            obtain ⟨hst, hrel3, hpr, hbnd, hrs, hrr, hre⟩ :=
              compileReturnConst_simulates m ir cf lf restLabels mem cost cont 0#64 0#64 hrel hvals
            exact ⟨11, cf, _, _, _, Nat.le_refl _, hst, hrel3, Nat.le_refl _, hpr, hbnd, hrs, hrr, hre,
              hproj _, WasmCostVec.le_refl _, fun _ => rfl⟩
        | machine =>
            simp only [evalIRStmtObs, IRStepResultObs.halted.injEq] at hev
            obtain ⟨rfl, rfl⟩ := hev
            obtain ⟨hst, hrel3, hpr, hbnd, hrs, hrr, hre⟩ :=
              compileReturnLocal_simulates m ir cf lf restLabels mem cost cont 0#64 err he hrel hvals
            exact ⟨11, cf, _, _, _, Nat.le_refl _, hst, hrel3, Nat.le_refl _, hpr, hbnd, hrs, hrr, hre,
              hproj _, WasmCostVec.le_refl _, fun _ => rfl⟩
where
  whileSim (m : WasmModule) (mode : IRMode) (cond : Slot) (body : IRStmt)
      (hc : cond < MAX_SLOTS) (_hb : body.wfSlots)
      (ihBody : ∀ (ir : IRState) (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame)
        (mem : WasmMem) (cost : WasmCostVec) (cont : List Instr), WasmRel ir cf mem → lf.vals = [] →
        let st0 : ExecState :=
          { mem := mem, cost := cost
            frames := [{ cf with labels := { lf with rest := compileStmt mode body ++ cont } :: restL }] }
        (∀ ir' irObs, evalIRStmtObs mode body ir = .cont ir' irObs →
          ∃ n cf' mem' cost' evts,
            n ≤ compileStmtWasmFuelBound body ∧
            StepsTo m n st0
              { mem := mem', cost := cost'
                frames := [{ cf' with labels := { lf with vals := [], rest := cont } :: restL }] } evts ∧
            WasmRel ir' cf' mem' ∧
            ir.effects.length ≤ ir'.effects.length ∧
            EffsPreserved mem mem' ir.effects.length ∧
            EffEventsBounded evts ir'.effects.length ∧
            projectWasmObs mem' evts = irObs.events ∧
            cost'.le (cost.add (compileStmtWasmCostBound mode body)) ∧
            (∀ suf, replayWasmObsOfStmt mode body ir.effects.length cost (irObs.events ++ suf) =
              some (false, ir'.effects.length, cost', evts, suf))) ∧
        (∀ ret irObs, evalIRStmtObs mode body ir = .halted ret irObs →
          ∃ n cf' mem' cost' evts,
            n ≤ compileStmtWasmFuelBound body ∧
            StepsHalt m n st0 [.i64 ret.reply] mem' cost' evts ∧
            WasmRel ret.state cf' mem' ∧
            ir.effects.length ≤ ret.state.effects.length ∧
            EffsPreserved mem mem' ir.effects.length ∧
            EffEventsBounded evts ret.state.effects.length ∧
            readWasmRetStatus mem' = ret.status ∧
            readWasmRetReply mem' = ret.reply ∧
            readWasmRetEffCnt mem' = BitVec.ofNat 64 ret.state.effects.length ∧
            projectWasmObs mem' evts = irObs.events ∧
            cost'.le (cost.add (compileStmtWasmCostBound mode body)) ∧
            (∀ suf, replayWasmObsOfStmt mode body ir.effects.length cost (irObs.events ++ suf) =
              some (true, ret.state.effects.length, cost', evts, suf))))
      (outerLf : LabelFrame) (restLabels : List LabelFrame) :
      ∀ (fuel : Nat) (ir : IRState) (cf : CallFrame) (mem : WasmMem) (cost : WasmCostVec),
        WasmRel ir cf mem →
        let loopBody : List Instr :=
          [.local_get cond, .i64_const 0#64, .i64_ne, .if_ .empty (compileStmt mode body ++ [.br 1]) none]
        let loopLf : LabelFrame := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := loopBody }
        let st0 : ExecState :=
          { mem := mem, cost := cost, frames := [{ cf with labels := loopLf :: outerLf :: restLabels }] }
        let remBound : WasmCostVec :=
          WasmCostVec.add { alu := 3, branch := 1 }
            (wasmCostScale fuel (WasmCostVec.add { alu := 3, branch := 2 } (compileStmtWasmCostBound mode body)))
        (∀ ir' irObs,
          evalWhileObsFuel (evalIRStmtObs mode body) fuel cond ir = .cont ir' irObs →
          ∃ n cf' mem' cost' evts,
            n ≤ 6 + fuel * (5 + compileStmtWasmFuelBound body) ∧
            StepsTo m n st0
              { mem := mem', cost := cost', frames := [{ cf' with labels := outerLf :: restLabels }] } evts ∧
            WasmRel ir' cf' mem' ∧
            ir.effects.length ≤ ir'.effects.length ∧
            EffsPreserved mem mem' ir.effects.length ∧
            EffEventsBounded evts ir'.effects.length ∧
            projectWasmObs mem' evts = irObs.events ∧
            cost'.le (cost.add remBound) ∧
            (∀ suf, replayWasmObsOfStmt.replayWhile (replayWasmObsOfStmt mode body) fuel ir.effects.length cost (irObs.events ++ suf) =
              some (false, ir'.effects.length, cost', evts, suf))) ∧
        (∀ ret irObs,
          evalWhileObsFuel (evalIRStmtObs mode body) fuel cond ir = .halted ret irObs →
          ∃ n cf' mem' cost' evts,
            n ≤ 6 + fuel * (5 + compileStmtWasmFuelBound body) ∧
            StepsHalt m n st0 [.i64 ret.reply] mem' cost' evts ∧
            WasmRel ret.state cf' mem' ∧
            ir.effects.length ≤ ret.state.effects.length ∧
            EffsPreserved mem mem' ir.effects.length ∧
            EffEventsBounded evts ret.state.effects.length ∧
            readWasmRetStatus mem' = ret.status ∧
            readWasmRetReply mem' = ret.reply ∧
            readWasmRetEffCnt mem' = BitVec.ofNat 64 ret.state.effects.length ∧
            projectWasmObs mem' evts = irObs.events ∧
            cost'.le (cost.add remBound) ∧
            (∀ suf, replayWasmObsOfStmt.replayWhile (replayWasmObsOfStmt mode body) fuel ir.effects.length cost (irObs.events ++ suf) =
              some (true, ret.state.effects.length, cost', evts, suf)))
    | 0, ir, cf, mem, cost, hrel => by
        let loopBody : List Instr :=
          [.local_get cond, .i64_const 0#64, .i64_ne, .if_ .empty (compileStmt mode body ++ [.br 1]) none]
        let loopLf : LabelFrame := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := loopBody }
        have hcostExit : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
            cost.add { alu := 3, branch := 1 } := by cases cost; simp [WasmCostVec.add]
        constructor
        · intro ir' irObs hev
          unfold evalWhileObsFuel at hev; dsimp only at hev
          cases htk : (ir.slots cond != 0#64) with
          | true => simp [htk] at hev
          | false =>
              simp only [htk, Bool.false_eq_true, ↓reduceIte, IRStepResultObs.cont.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              have hsteps : StepsTo m 6
                  { mem := mem, cost := cost, frames := [{ cf with labels := loopLf :: outerLf :: restLabels }] }
                  { mem := mem, cost := cost.add { alu := 3, branch := 1 },
                    frames := [{ cf with labels := outerLf :: restLabels }] } [.branch false] := by
                dsimp only [loopLf, loopBody]
                apply StepsTo.step (step_local_get (hg := hrel.slots_eq cond hc))
                apply StepsTo.step step_i64_const
                apply StepsTo.step (step_i64_ne ..)
                rw [htk]; dsimp only [boolToI32]
                apply StepsTo.step (step_if_empty ..)
                apply StepsTo.step step_end_empty_label
                rw [← hcostExit]
                exact StepsTo.single step_end_empty_label
              refine ⟨6, cf, mem, cost.add { alu := 3, branch := 1 }, [.branch false], by omega, hsteps, hrel,
                Nat.le_refl _, EffsPreserved.refl _ _,
                fun e he ea hms => (by simp at he; subst he; cases hms),
                rfl, by simp [wasmCostScale_zero, cost_zero_right]; exact WasmCostVec.le_refl _,
                fun _ => rfl⟩
        · intro ret irObs hev
          unfold evalWhileObsFuel at hev; dsimp only at hev; split at hev <;> cases hev
    | fuel + 1, ir, cf, mem, cost, hrel => by
        let loopBody : List Instr :=
          [.local_get cond, .i64_const 0#64, .i64_ne, .if_ .empty (compileStmt mode body ++ [.br 1]) none]
        let loopLf : LabelFrame := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := loopBody }
        let loopDoneLf : LabelFrame := { loopLf with rest := [] }
        have hcostTest : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
            cost.add { alu := 3, branch := 1 } := by cases cost; simp [WasmCostVec.add]
        let stepCost : WasmCostVec := WasmCostVec.add { alu := 3, branch := 2 } (compileStmtWasmCostBound mode body)
        let remFuelBound : WasmCostVec := WasmCostVec.add { alu := 3, branch := 1 } (wasmCostScale fuel stepCost)
        have hbrBnd : ∀ b k, EffEventsBounded [.branch b] k := fun b k x hx ea hms => by
          simp at hx; subst hx; cases hms
        have hbr1Bnd : ∀ k, EffEventsBounded [.br 1] k := fun k x hx ea hms => by
          simp at hx; subst hx; cases hms
        constructor
        · intro ir' irObs hev
          unfold evalWhileObsFuel at hev; dsimp only at hev
          cases htk : (ir.slots cond != 0#64) with
          | false =>
              simp only [htk, Bool.false_eq_true, ↓reduceIte, IRStepResultObs.cont.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              have hsteps : StepsTo m 6
                  { mem := mem, cost := cost, frames := [{ cf with labels := loopLf :: outerLf :: restLabels }] }
                  { mem := mem, cost := cost.add { alu := 3, branch := 1 },
                    frames := [{ cf with labels := outerLf :: restLabels }] } [.branch false] := by
                dsimp only [loopLf, loopBody]
                apply StepsTo.step (step_local_get (hg := hrel.slots_eq cond hc))
                apply StepsTo.step step_i64_const
                apply StepsTo.step (step_i64_ne ..)
                rw [htk]; dsimp only [boolToI32]
                apply StepsTo.step (step_if_empty ..)
                apply StepsTo.step step_end_empty_label
                rw [← hcostTest]
                exact StepsTo.single step_end_empty_label
              refine ⟨6, cf, mem, cost.add { alu := 3, branch := 1 }, [.branch false], by omega, hsteps, hrel,
                Nat.le_refl _, EffsPreserved.refl _ _, hbrBnd false _, rfl, ?_, fun _ => rfl⟩
              rw [← cost_add_assoc]
              exact WasmCostVec.le_add_right _ _
          | true =>
              simp only [htk, ↓reduceIte] at hev
              cases hbd : evalIRStmtObs mode body ir with
              | fault => simp [hbd] at hev
              | halted _ _ => simp [hbd] at hev
              | cont ir1 o1 =>
                  simp only [hbd] at hev
                  cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond ir1 with
                  | fault => simp [hw] at hev
                  | halted _ _ => simp [hw] at hev
                  | cont ir2 o2 =>
                      simp only [hw, IRStepResultObs.cont.injEq] at hev
                      obtain ⟨rfl, rfl⟩ := hev
                      let ifLf : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
                      have hpre : StepsTo m 4
                          { mem := mem, cost := cost, frames := [{ cf with labels := loopLf :: outerLf :: restLabels }] }
                          { mem := mem, cost := cost.add { alu := 3, branch := 1 },
                            frames := [{ cf with labels := { ifLf with rest := compileStmt mode body ++ [.br 1] } :: loopDoneLf :: outerLf :: restLabels }] }
                          [.branch true] := by
                        dsimp only [loopLf, loopBody]
                        apply StepsTo.step (step_local_get (hg := hrel.slots_eq cond hc))
                        apply StepsTo.step step_i64_const
                        apply StepsTo.step (step_i64_ne ..)
                        rw [htk]; dsimp only [boolToI32]
                        dsimp only [ifLf, loopDoneLf, loopLf, loopBody]
                        rw [← hcostTest]
                        exact StepsTo.single (step_if_empty ..)
                      obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ :=
                        (ihBody ir cf ifLf (loopDoneLf :: outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [.br 1] hrel rfl).1 ir1 o1 hbd
                      have hback : StepsTo m 1
                          { mem := mem1, cost := cost1,
                            frames := [{ cf1 with labels := { ifLf with vals := [], rest := [.br 1] } :: loopDoneLf :: outerLf :: restLabels }] }
                          { mem := mem1, cost := cost1.add { branch := 1 },
                            frames := [{ cf1 with labels := loopLf :: outerLf :: restLabels }] } [.br 1] := by
                        simpa [loopDoneLf, loopLf] using StepsTo.single (step_br1_loop (hk := rfl) (ha := rfl))
                      obtain ⟨n2, cf2, mem2, cost2, ev2, hf2, hs2, hrel2, hle2, hpr2, hb2, hproj2, hc2, hrep2⟩ :=
                        (whileSim m mode cond body hc _hb ihBody outerLf restLabels fuel ir1 cf1 mem1 (cost1.add { branch := 1 }) hrel1).1 ir2 o2 hw
                      refine ⟨4 + n1 + 1 + n2, cf2, mem2, cost2, (([.branch true] ++ ev1) ++ [.br 1]) ++ ev2,
                        by rw [Nat.succ_mul]; omega,
                        ((hpre.trans hs1).trans hback).trans hs2, hrel2,
                        Nat.le_trans hle1 hle2, EffsPreserved.trans hle1 hpr1 hpr2,
                        EffEventsBounded.append (EffEventsBounded.append (EffEventsBounded.append (hbrBnd true _) (hb1.mono hle2)) (hbr1Bnd _)) hb2,
                        ?_, ?_, ?_⟩
                      · rw [projectWasmObs_append, projectWasmObs_append, projectWasmObs_append,
                            projectWasmObs_congr_effs hb1 hpr2, hproj1, hproj2]
                        simp [projectWasmObs, projectWasmObsEvent, IRObs.append]
                      · have hiterLe : (cost1.add { branch := 1 }).le (cost.add stepCost) := by
                          have h1 : (cost1.add { branch := 1 }).le
                              (((cost.add { alu := 3, branch := 1 }).add (compileStmtWasmCostBound mode body)).add { branch := 1 }) :=
                            wasmCostVec_add_le_add hc1 (WasmCostVec.le_refl _)
                          have hrew : (((cost.add { alu := 3, branch := 1 }).add (compileStmtWasmCostBound mode body)).add { branch := 1 }) =
                              cost.add stepCost := by
                            dsimp only [stepCost]
                            cases cost; cases compileStmtWasmCostBound mode body
                            simp [WasmCostVec.add]; omega
                          exact hrew ▸ h1
                        have htotEq : (cost.add stepCost).add remFuelBound =
                            cost.add (WasmCostVec.add { alu := 3, branch := 1 } (wasmCostScale (fuel + 1) stepCost)) := by
                          rw [wasmCostScale_succ]
                          dsimp only [remFuelBound]
                          cases cost; cases stepCost; cases wasmCostScale fuel _
                          simp [WasmCostVec.add]; omega
                        exact htotEq ▸ WasmCostVec.le_trans hc2 (wasmCostVec_add_le_add hiterLe (WasmCostVec.le_refl _))
                      · intro suf
                        simp only [replayWasmObsOfStmt.replayWhile, IRObs.append, List.cons_append, List.nil_append,
                          List.append_assoc, hrep1 (o2.events ++ suf), hrep2 suf]
        · intro ret irObs hev
          unfold evalWhileObsFuel at hev; dsimp only at hev
          cases htk : (ir.slots cond != 0#64) with
          | false => simp [htk] at hev
          | true =>
              simp only [htk, ↓reduceIte] at hev
              let ifLf : LabelFrame := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
              have hpre : StepsTo m 4
                  { mem := mem, cost := cost, frames := [{ cf with labels := loopLf :: outerLf :: restLabels }] }
                  { mem := mem, cost := cost.add { alu := 3, branch := 1 },
                    frames := [{ cf with labels := { ifLf with rest := compileStmt mode body ++ [.br 1] } :: loopDoneLf :: outerLf :: restLabels }] }
                  [.branch true] := by
                dsimp only [loopLf, loopBody]
                apply StepsTo.step (step_local_get (hg := hrel.slots_eq cond hc))
                apply StepsTo.step step_i64_const
                apply StepsTo.step (step_i64_ne ..)
                rw [htk]; dsimp only [boolToI32]
                dsimp only [ifLf, loopDoneLf, loopLf, loopBody]
                rw [← hcostTest]
                exact StepsTo.single (step_if_empty ..)
              cases hbd : evalIRStmtObs mode body ir with
              | fault => simp [hbd] at hev
              | halted r o1 =>
                  simp only [hbd, IRStepResultObs.halted.injEq] at hev
                  obtain ⟨rfl, rfl⟩ := hev
                  obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hrs, hrr, hre, hproj1, hc1, hrep1⟩ :=
                    (ihBody ir cf ifLf (loopDoneLf :: outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [.br 1] hrel rfl).2 r o1 hbd
                  refine ⟨4 + n1, cf1, mem1, cost1, [.branch true] ++ ev1,
                    by rw [Nat.succ_mul]; omega,
                    hpre.transHalt hs1, hrel1, hle1, hpr1,
                    EffEventsBounded.append (hbrBnd true _) hb1, hrs, hrr, hre, ?_, ?_, ?_⟩
                  · rw [projectWasmObs_append, hproj1]; rfl
                  · have hsub : ((cost.add { alu := 3, branch := 1 }).add (compileStmtWasmCostBound mode body)).le
                        (cost.add (WasmCostVec.add { alu := 3, branch := 1 } (wasmCostScale (fuel + 1) stepCost))) := by
                      rw [wasmCostScale_succ]
                      dsimp only [stepCost]
                      cases cost; cases compileStmtWasmCostBound mode body; cases wasmCostScale fuel _
                      simp [WasmCostVec.add, WasmCostVec.le]; omega
                    exact WasmCostVec.le_trans hc1 hsub
                  · intro suf
                    simp only [replayWasmObsOfStmt.replayWhile, IRObs.append, List.cons_append, List.nil_append, hrep1 suf]
              | cont ir1 o1 =>
                  simp only [hbd] at hev
                  cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond ir1 with
                  | fault => simp [hw] at hev
                  | cont _ _ => simp [hw] at hev
                  | halted r o2 =>
                      simp only [hw, IRStepResultObs.halted.injEq] at hev
                      obtain ⟨rfl, rfl⟩ := hev
                      obtain ⟨n1, cf1, mem1, cost1, ev1, hf1, hs1, hrel1, hle1, hpr1, hb1, hproj1, hc1, hrep1⟩ :=
                        (ihBody ir cf ifLf (loopDoneLf :: outerLf :: restLabels) mem (cost.add { alu := 3, branch := 1 }) [.br 1] hrel rfl).1 ir1 o1 hbd
                      have hback : StepsTo m 1
                          { mem := mem1, cost := cost1,
                            frames := [{ cf1 with labels := { ifLf with vals := [], rest := [.br 1] } :: loopDoneLf :: outerLf :: restLabels }] }
                          { mem := mem1, cost := cost1.add { branch := 1 },
                            frames := [{ cf1 with labels := loopLf :: outerLf :: restLabels }] } [.br 1] := by
                        simpa [loopDoneLf, loopLf] using StepsTo.single (step_br1_loop (hk := rfl) (ha := rfl))
                      obtain ⟨n2, cf2, mem2, cost2, ev2, hf2, hs2, hrel2, hle2, hpr2, hb2, hrs, hrr, hre, hproj2, hc2, hrep2⟩ :=
                        (whileSim m mode cond body hc _hb ihBody outerLf restLabels fuel ir1 cf1 mem1 (cost1.add { branch := 1 }) hrel1).2 r o2 hw
                      refine ⟨4 + n1 + 1 + n2, cf2, mem2, cost2, (([.branch true] ++ ev1) ++ [.br 1]) ++ ev2,
                        by rw [Nat.succ_mul]; omega,
                        ((hpre.trans hs1).trans hback).transHalt hs2, hrel2,
                        Nat.le_trans hle1 hle2, EffsPreserved.trans hle1 hpr1 hpr2,
                        EffEventsBounded.append (EffEventsBounded.append (EffEventsBounded.append (hbrBnd true _) (hb1.mono hle2)) (hbr1Bnd _)) hb2,
                        hrs, hrr, hre, ?_, ?_, ?_⟩
                      · rw [projectWasmObs_append, projectWasmObs_append, projectWasmObs_append,
                            projectWasmObs_congr_effs hb1 hpr2, hproj1, hproj2]
                        simp [projectWasmObs, projectWasmObsEvent, IRObs.append]
                      · have hiterLe : (cost1.add { branch := 1 }).le (cost.add stepCost) := by
                          have h1 : (cost1.add { branch := 1 }).le
                              (((cost.add { alu := 3, branch := 1 }).add (compileStmtWasmCostBound mode body)).add { branch := 1 }) :=
                            wasmCostVec_add_le_add hc1 (WasmCostVec.le_refl _)
                          have hrew : (((cost.add { alu := 3, branch := 1 }).add (compileStmtWasmCostBound mode body)).add { branch := 1 }) =
                              cost.add stepCost := by
                            dsimp only [stepCost]
                            cases cost; cases compileStmtWasmCostBound mode body
                            simp [WasmCostVec.add]; omega
                          exact hrew ▸ h1
                        have htotEq : (cost.add stepCost).add remFuelBound =
                            cost.add (WasmCostVec.add { alu := 3, branch := 1 } (wasmCostScale (fuel + 1) stepCost)) := by
                          rw [wasmCostScale_succ]
                          dsimp only [remFuelBound]
                          cases cost; cases stepCost; cases wasmCostScale fuel _
                          simp [WasmCostVec.add]; omega
                        exact htotEq ▸ WasmCostVec.le_trans hc2 (wasmCostVec_add_le_add hiterLe (WasmCostVec.le_refl _))
                      · intro suf
                        simp only [replayWasmObsOfStmt.replayWhile, IRObs.append, List.cons_append, List.nil_append,
                          List.append_assoc, hrep1 (o2.events ++ suf), hrep2 suf]

/-! ### Top-Level Generic Simulation Theorems (`compileIRToWasm_simulates`, `_unobs`) -/

private theorem readWasmOutWords_eq_readIROutWords {mem : WasmMem} {ir : IRState} {count : Nat}
    (h : ∀ k, k < count → readWasmWord mem (WASM_OUT_BASE + 8 * k) = ir.outMem k) :
    readWasmOutWords mem count = readIROutWords ir count := by
  unfold readWasmOutWords readIROutWords
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    exact h k (by simpa using hk1)

private theorem readWasmEffects_eq_irEffects {mem : WasmMem} {effs : List EffectRecord}
    (h : ∀ idx (hi : idx < effs.length), readWasmEffectAt mem idx = effs[idx]'hi) :
    readWasmEffects mem effs.length = effs := by
  unfold readWasmEffects
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    exact h k hk2

private theorem initExecState_compileIRToWasm (prog : IRProg) (inp : IRInput) :
    findExportedFunc (compileIRToWasm prog) "wrela_entry" = some 0 ∧
    initExecState (compileIRToWasm prog) 0 (wasmArgsOfIRInput inp) (initWasmMemForIR inp) =
      some
        { mem := initWasmMemForIR inp
          cost := WasmCostVec.zero
          frames :=
            [{ locals := (wasmArgsOfIRInput inp ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
               resultArity := 1
               labels := [{ kind := .func, arity := 1, resultArity := 1,
                            vals := [], rest := compileProgBody prog }] }] } := by
  constructor
  · rfl
  · unfold initExecState
    simp [compileIRToWasm, funcTypeOf?, wrelaEntryType, wasmArgsOfIRInput, compileFuncBody,
      Val.typeOf, Val.default, show (ValType.i64 == ValType.i64) = true by decide]

private theorem initWasmRel (prog : IRProg) (inp : IRInput) (hlen : inp.inWords.length ≤ MAX_ARRAY_LEN) :
    WasmRel (initIRState inp)
      { locals := (wasmArgsOfIRInput inp ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
        resultArity := 1
        labels := [{ kind := .func, arity := 1, resultArity := 1,
                     vals := [], rest := compileProgBody prog }] }
      (initWasmMemForIR inp) := by
  obtain ⟨hp, hsz, hin, hout⟩ := initWasmMemForIR_props inp hlen
  refine ⟨by simp [wasmArgsOfIRInput, WASM_TOTAL_LOCALS], ?_, rfl, by simp [initIRState], rfl, hp, hsz, ?_, ?_, ?_, fun idx hidx => by simp [initIRState] at hidx⟩
  · intro s hs
    unfold MAX_SLOTS at hs
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
           s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro k hk; exact hin k hk
  · intro k hk
    exact hout (WASM_OUT_BASE + 8 * k) (by omega) (by unfold WASM_OUT_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega)
  · intro k hk
    exact hout (WASM_SCRATCH_BASE + 8 * k) (by unfold WASM_OUT_BASE WASM_SCRATCH_BASE at *; omega)
      (by unfold WASM_SCRATCH_BASE MAX_ARRAY_LEN WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE at *; omega)

/-- `evalIRStmtObs` never modifies the read-only input buffer `inMem`. -/
private theorem evalIRStmtObs_inMem_const (mode : IRMode) :
    ∀ (stmt : IRStmt) (st : IRState),
      (∀ st' obs, evalIRStmtObs mode stmt st = .cont st' obs → st'.inMem = st.inMem) ∧
      (∀ ret obs, evalIRStmtObs mode stmt st = .halted ret obs → ret.state.inMem = st.inMem)
  | .nop, _ => ⟨fun _ _ h => by simp [evalIRStmtObs] at h; rw [← h.1], fun _ _ h => by simp [evalIRStmtObs] at h⟩
  | .seq s1 s2, st => by
      have ih1 := evalIRStmtObs_inMem_const mode s1 st
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h
        cases h1 : evalIRStmtObs mode s1 st with
        | fault => simp [h1] at h
        | halted _ _ => simp [h1] at h
        | cont st1 o1 =>
            simp only [h1] at h
            have ih2 := evalIRStmtObs_inMem_const mode s2 st1
            cases h2 : evalIRStmtObs mode s2 st1 with
            | fault => simp [h2] at h
            | halted _ _ => simp [h2] at h
            | cont st2 o2 =>
                simp only [h2, IRStepResultObs.cont.injEq] at h
                rw [← h.1, ih2.1 st2 o2 h2, ih1.1 st1 o1 h1]
      · intro ret obs h; unfold evalIRStmtObs at h
        cases h1 : evalIRStmtObs mode s1 st with
        | fault => simp [h1] at h
        | halted r o1 =>
            simp only [h1, IRStepResultObs.halted.injEq] at h
            rw [← h.1]; exact ih1.2 r o1 h1
        | cont st1 o1 =>
            simp only [h1] at h
            have ih2 := evalIRStmtObs_inMem_const mode s2 st1
            cases h2 : evalIRStmtObs mode s2 st1 with
            | fault => simp [h2] at h
            | cont _ _ => simp [h2] at h
            | halted r o2 =>
                simp only [h2, IRStepResultObs.halted.injEq] at h
                rw [← h.1, ih2.2 r o2 h2, ih1.1 st1 o1 h1]
  | .assignConst _ _, _ => ⟨fun _ _ h => by simp [evalIRStmtObs] at h; rw [← h.1]; rfl, fun _ _ h => by simp [evalIRStmtObs] at h⟩
  | .assignMov _ _, _ => ⟨fun _ _ h => by simp [evalIRStmtObs] at h; rw [← h.1]; rfl, fun _ _ h => by simp [evalIRStmtObs] at h⟩
  | .assignBinOp _ op lhs rhs, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; dsimp only at h
        cases hv : evalIRBinOp op (st.slots lhs) (st.slots rhs) with
        | none => simp [hv] at h
        | some v => simp only [hv, IRStepResultObs.cont.injEq] at h; rw [← h.1]; rfl
      · intro ret obs h; unfold evalIRStmtObs at h; dsimp only at h
        cases hv : evalIRBinOp op (st.slots lhs) (st.slots rhs) <;> simp [hv] at h
  | .select _ _ _ _, _ => ⟨fun _ _ h => by simp [evalIRStmtObs] at h; rw [← h.1]; rfl, fun _ _ h => by simp [evalIRStmtObs] at h⟩
  | .loadWord _ _ _, _ =>
      ⟨fun _ _ h => (by unfold evalIRStmtObs at h; dsimp only at h; split at h <;> cases h; rfl),
       fun _ _ h => (by unfold evalIRStmtObs at h; dsimp only at h; split at h <;> cases h)⟩
  | .storeWord buf _ _, _ =>
      ⟨fun _ _ h => (by unfold evalIRStmtObs at h; dsimp only at h; split at h <;> cases h; cases buf <;> rfl),
       fun _ _ h => (by unfold evalIRStmtObs at h; dsimp only at h; split at h <;> cases h)⟩
  | .emitEffect _ _ _ _, _ =>
      ⟨fun _ _ h => (by unfold evalIRStmtObs at h; dsimp only at h; split at h <;> cases h; rfl),
       fun _ _ h => (by unfold evalIRStmtObs at h; dsimp only at h; split at h <;> cases h)⟩
  | .ifThenElse cond t e, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; dsimp only at h
        cases hc : (st.slots cond != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            cases ht : evalIRStmtObs mode t st with
            | fault => simp [ht] at h
            | halted _ _ => simp [ht] at h
            | cont st1 o => simp only [ht, IRStepResultObs.cont.injEq] at h; rw [← h.1]; exact (evalIRStmtObs_inMem_const mode t st).1 st1 o ht
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            cases he : evalIRStmtObs mode e st with
            | fault => simp [he] at h
            | halted _ _ => simp [he] at h
            | cont st1 o => simp only [he, IRStepResultObs.cont.injEq] at h; rw [← h.1]; exact (evalIRStmtObs_inMem_const mode e st).1 st1 o he
      · intro ret obs h; unfold evalIRStmtObs at h; dsimp only at h
        cases hc : (st.slots cond != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            cases ht : evalIRStmtObs mode t st with
            | fault => simp [ht] at h
            | cont _ _ => simp [ht] at h
            | halted r o => simp only [ht, IRStepResultObs.halted.injEq] at h; rw [← h.1]; exact (evalIRStmtObs_inMem_const mode t st).2 r o ht
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            cases he : evalIRStmtObs mode e st with
            | fault => simp [he] at h
            | cont _ _ => simp [he] at h
            | halted r o => simp only [he, IRStepResultObs.halted.injEq] at h; rw [← h.1]; exact (evalIRStmtObs_inMem_const mode e st).2 r o he
  | .whileLoop bound cond body, st =>
      whileInMem mode cond body (evalIRStmtObs_inMem_const mode body) bound st
  | .returnOk _, _ => ⟨fun _ _ h => by unfold evalIRStmtObs at h; cases mode <;> simp at h, fun _ _ h => by unfold evalIRStmtObs at h; cases mode <;> (simp at h; rw [← h.1])⟩
  | .returnReject _, _ => ⟨fun _ _ h => by unfold evalIRStmtObs at h; cases mode <;> simp at h, fun _ _ h => by unfold evalIRStmtObs at h; cases mode <;> (simp at h; rw [← h.1])⟩
where
  whileInMem (mode : IRMode) (cond : Slot) (body : IRStmt)
      (ihB : ∀ st, (∀ st' o, evalIRStmtObs mode body st = .cont st' o → st'.inMem = st.inMem) ∧
                   (∀ r o, evalIRStmtObs mode body st = .halted r o → r.state.inMem = st.inMem)) :
      ∀ (fuel : Nat) (st : IRState),
        (∀ st' o, evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st = .cont st' o → st'.inMem = st.inMem) ∧
        (∀ r o, evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st = .halted r o → r.state.inMem = st.inMem)
    | 0, st =>
        ⟨fun _ _ h => (by unfold evalWhileObsFuel at h; dsimp only at h; split at h <;> cases h; rfl),
         fun _ _ h => (by unfold evalWhileObsFuel at h; dsimp only at h; split at h <;> cases h)⟩
    | fuel + 1, st => by
        constructor
        · intro st' obs h; unfold evalWhileObsFuel at h; dsimp only at h
          cases hc : (st.slots cond != 0#64) with
          | false => simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResultObs.cont.injEq] at h; rw [← h.1]
          | true =>
              simp only [hc, ↓reduceIte] at h
              cases hb : evalIRStmtObs mode body st with
              | fault => simp [hb] at h
              | halted _ _ => simp [hb] at h
              | cont st1 o1 =>
                  simp only [hb] at h
                  cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st1 with
                  | fault => simp [hw] at h
                  | halted _ _ => simp [hw] at h
                  | cont st2 o2 =>
                      simp only [hw, IRStepResultObs.cont.injEq] at h
                      rw [← h.1, (whileInMem mode cond body ihB fuel st1).1 st2 o2 hw, (ihB st).1 st1 o1 hb]
        · intro ret obs h; unfold evalWhileObsFuel at h; dsimp only at h
          cases hc : (st.slots cond != 0#64) with
          | false => simp [hc] at h
          | true =>
              simp only [hc, ↓reduceIte] at h
              cases hb : evalIRStmtObs mode body st with
              | fault => simp [hb] at h
              | halted r o1 =>
                  simp only [hb, IRStepResultObs.halted.injEq] at h
                  rw [← h.1]; exact (ihB st).2 r o1 hb
              | cont st1 o1 =>
                  simp only [hb] at h
                  cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st1 with
                  | fault => simp [hw] at h
                  | cont _ _ => simp [hw] at h
                  | halted r o2 =>
                      simp only [hw, IRStepResultObs.halted.injEq] at h
                      rw [← h.1, (whileInMem mode cond body ihB fuel st1).2 r o2 hw, (ihB st).1 st1 o1 hb]

/-- Internal full simulation theorem also exposing static `fuel0 ≤ progWasmFuelBound prog`
    and exact deterministic replay `replayWasmObsOfProg prog irObs.events = some (cost, wasmObs)`. -/
private theorem compileIRToWasm_simulates_replay (prog : IRProg) (hwf : prog.wf)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    {res : IRResult} {irObs : IRObs}
    (heval : evalIRProgObs prog inp = some (res, irObs)) (sizeParam : Nat) :
    ∃ fuel0 memFinal cost wasmObs,
      fuel0 ≤ progWasmFuelBound prog ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs (compileIRToWasm prog) "wrela_entry"
          (wasmArgsOfIRInput inp) (initWasmMemForIR inp) fuel =
          .ok [.i64 res.reply] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = res.status ∧
      readWasmRetReply memFinal = res.reply ∧
      readWasmRetEffCnt memFinal = BitVec.ofNat 64 res.effects.length ∧
      readWasmOutWords memFinal prog.outWords = res.outWords ∧
      readWasmEffects memFinal res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      (∀ k, k < MAX_ARRAY_LEN → readWasmWord memFinal (WASM_IN_BASE + 8 * k) = inp.inWords.getD k 0#64) ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound prog).eval sizeParam) ∧
      replayWasmObsOfProg prog irObs.events = some (cost, wasmObs) := by
  obtain ⟨hfind, hinit⟩ := initExecState_compileIRToWasm prog inp
  let cf0 : CallFrame :=
    { locals := (wasmArgsOfIRInput inp ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
      resultArity := 1
      labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] }
  let lf0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }
  have hrel0 : WasmRel (initIRState inp) cf0 (initWasmMemForIR inp) := initWasmRel prog inp hlenIn
  have hsim := compileStmt_simulates (compileIRToWasm prog) prog.mode prog.body hwf.1
    (initIRState inp) cf0 lf0 [] (initWasmMemForIR inp) WasmCostVec.zero compileEpilogue hrel0 rfl
  have hinC := evalIRStmtObs_inMem_const prog.mode prog.body (initIRState inp)
  unfold evalIRProgObs at heval
  cases hst : evalIRStmtObs prog.mode prog.body (initIRState inp) with
  | fault => simp [hst] at heval
  | halted ret o =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨n, cfF, memF, costF, evF, hnf, hhalt, hrelF, _, _, _, hrs, hrr, hre, hproj, hcost, hrep⟩ := hsim.2 ret o hst
      refine ⟨n, memF, costF, evF, by unfold progWasmFuelBound; omega, ?_, hrs, hrr, hre,
        readWasmOutWords_eq_readIROutWords (fun k hk => hrelF.out_eq k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readWasmEffects_eq_irEffects hrelF.effs_eq, hrelF.eff_cnt_le, ?_, hproj, ?_, ?_⟩
      · intro fuel hle
        unfold execModuleObs
        rw [hfind]; dsimp only; rw [hinit]; dsimp only
        exact hhalt.runWasmObs_eq hle
      · intro k hk
        rw [hrelF.in_eq k hk, hinC.2 ret o hst]; rfl
      · rw [irWasmCostBound_eval, progWasmCostVec]
        rw [cost_zero_left] at hcost
        exact WasmCostVec.le_trans hcost (WasmCostVec.le_add_right _ _)
      · have hr0 := hrep []
        simp only [List.append_nil, initIRState, List.length_nil] at hr0
        simp [replayWasmObsOfProg, hr0]
  | cont irC o =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨n1, cf1, mem1, cost1, ev1, hnf1, hs1, hrel1, _, _, hb1, hproj1, hcost1, hrep1⟩ := hsim.1 irC o hst
      obtain ⟨hhepi, hrelF, hprE, _, hrs, hrr, hre⟩ :=
        compileEpilogue_simulates (compileIRToWasm prog) irC cf1 { lf0 with vals := [] } mem1 cost1 hrel1 rfl rfl
      let mE1 := writeWasmWord mem1 WASM_RET_BASE 0#64
      let mE2 := writeWasmWord mE1 (WASM_RET_BASE + 8) 0#64
      let mE3 := writeWasmWord mE2 (WASM_RET_BASE + 16) (BitVec.ofNat 64 irC.effects.length)
      let costF := cost1.add { alu := 7, mem := 3 }
      let obsE : List WasmObsEvent :=
        [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
          .memStore (WASM_RET_BASE + 16) 8, .ret, .halt costF ]
      have hhalt : StepsHalt (compileIRToWasm prog) (n1 + 11)
          { mem := initWasmMemForIR inp, cost := WasmCostVec.zero
            frames := [{ cf0 with labels := [{ lf0 with rest := compileStmt prog.mode prog.body ++ compileEpilogue }] }] }
          [.i64 0#64] mE3 costF (ev1 ++ obsE) := hs1.transHalt hhepi
      have hprojE : ∀ mF, projectWasmObs mF obsE = [] := fun _ => by
        have hw0 : classifyWasmWriteAddr WASM_RET_BASE = none := classifyWasmWriteAddr_ret 0 (by decide)
        have he0 : classifyWasmEffectCommitAddr WASM_RET_BASE = none := classifyWasmEffectCommitAddr_ret 0 (by decide)
        simp [obsE, projectWasmObs, projectWasmObsEvent, hw0, he0,
          classifyWasmWriteAddr_ret 8 (by decide), classifyWasmWriteAddr_ret 16 (by decide),
          classifyWasmEffectCommitAddr_ret 8 (by decide), classifyWasmEffectCommitAddr_ret 16 (by decide)]
      refine ⟨n1 + 11, mE3, costF, ev1 ++ obsE, by unfold progWasmFuelBound; omega, ?_, hrs, hrr, hre,
        readWasmOutWords_eq_readIROutWords (fun k hk => hrelF.out_eq k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readWasmEffects_eq_irEffects hrelF.effs_eq, hrelF.eff_cnt_le, ?_, ?_, ?_, ?_⟩
      · intro fuel hle
        unfold execModuleObs
        rw [hfind]; dsimp only; rw [hinit]; dsimp only
        exact hhalt.runWasmObs_eq hle
      · intro k hk
        rw [hrelF.in_eq k hk, hinC.1 irC o hst]; rfl
      · rw [projectWasmObs_append, projectWasmObs_congr_effs hb1 hprE, hproj1, hprojE _, List.append_nil]
      · rw [irWasmCostBound_eval, progWasmCostVec]
        rw [cost_zero_left] at hcost1
        exact wasmCostVec_add_le_add hcost1 (WasmCostVec.le_refl _)
      · have hr0 := hrep1 []
        simp only [List.append_nil, initIRState, List.length_nil] at hr0
        simp [replayWasmObsOfProg, hr0, obsE, costF]

/-- **Generic Theorem #2 (`compileIRToWasm_simulates`)**:
    For EVERY well-formed `IRProg` and EVERY valid bounded input (`inp.inWords.length ≤ MAX_ARRAY_LEN`)
    where `evalIRProgObs prog inp = some (res, irObs)`, `execModuleObs (compileIRToWasm prog)`
    terminates cleanly with ZERO traps for all `fuel ≥ fuel0`, matching return value,
    `WASM_RET_BASE` header, output/state memory words, emitted effects, read-only input framing,
    projected IR observations, and certified 5-axis `WasmCostVec` upper bound! -/
theorem compileIRToWasm_simulates (prog : IRProg) (hwf : prog.wf)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    {res : IRResult} {irObs : IRObs}
    (heval : evalIRProgObs prog inp = some (res, irObs)) (sizeParam : Nat) :
    ∃ fuel0 memFinal cost wasmObs,
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs (compileIRToWasm prog) "wrela_entry"
          (wasmArgsOfIRInput inp) (initWasmMemForIR inp) fuel =
          .ok [.i64 res.reply] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = res.status ∧
      readWasmRetReply memFinal = res.reply ∧
      readWasmRetEffCnt memFinal = BitVec.ofNat 64 res.effects.length ∧
      readWasmOutWords memFinal prog.outWords = res.outWords ∧
      readWasmEffects memFinal res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      (∀ k, k < MAX_ARRAY_LEN → readWasmWord memFinal (WASM_IN_BASE + 8 * k) = inp.inWords.getD k 0#64) ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound prog).eval sizeParam) := by
  obtain ⟨fuel0, memF, cost, wObs, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
    compileIRToWasm_simulates_replay prog hwf inp hlenIn heval sizeParam
  exact ⟨fuel0, memF, cost, wObs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Unobserved corollary: `compileIRToWasm_simulates_unobs` directly from `evalIRProg prog inp = some res`
    via `WrelaIR.eraseIRObs_prog`. -/
theorem compileIRToWasm_simulates_unobs (prog : IRProg) (hwf : prog.wf)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    {res : IRResult} (heval : evalIRProg prog inp = some res) (sizeParam : Nat) :
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs prog inp = some (res, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs (compileIRToWasm prog) "wrela_entry"
          (wasmArgsOfIRInput inp) (initWasmMemForIR inp) fuel =
          .ok [.i64 res.reply] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = res.status ∧
      readWasmRetReply memFinal = res.reply ∧
      readWasmRetEffCnt memFinal = BitVec.ofNat 64 res.effects.length ∧
      readWasmOutWords memFinal prog.outWords = res.outWords ∧
      readWasmEffects memFinal res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      (∀ k, k < MAX_ARRAY_LEN → readWasmWord memFinal (WASM_IN_BASE + 8 * k) = inp.inWords.getD k 0#64) ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound prog).eval sizeParam) := by
  have her := eraseIRObs_prog prog inp
  rw [heval] at her
  cases hobs : evalIRProgObs prog inp with
  | none => rw [hobs] at her; cases her
  | some p =>
      obtain ⟨res', irObs⟩ := p
      rw [hobs] at her
      simp only [Option.map_some, Option.some.injEq] at her
      subst her
      obtain ⟨fuel0, memF, cost, wObs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        compileIRToWasm_simulates prog hwf inp hlenIn hobs sizeParam
      exact ⟨fuel0, memF, cost, wObs, irObs, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ============================================================================
    7. Paired-Run Observation Preservation & `DeclassifyingNI` Lifting
    ============================================================================ -/

/-- Determinism / uniqueness of `runWasmObsAux` outcomes across any two sufficient fuels. -/
private theorem runWasmObsAux_ok_unique {m : WasmModule} {st : ExecState} {acc : List WasmObsEvent}
    {f1 f2 : Nat} {v1 v2 : List Val} {mem1 mem2 : WasmMem} {c1 c2 : WasmCostVec}
    {obs1 obs2 : List WasmObsEvent}
    (h1 : runWasmObsAux m f1 st acc = .ok v1 mem1 c1 obs1)
    (h2 : runWasmObsAux m f2 st acc = .ok v2 mem2 c2 obs2) :
    v1 = v2 ∧ mem1 = mem2 ∧ c1 = c2 ∧ obs1 = obs2 := by
  induction f1 generalizing f2 st acc with
  | zero => simp [runWasmObsAux] at h1
  | succ f1 ih =>
      cases f2 with
      | zero => simp [runWasmObsAux] at h2
      | succ f2 =>
          simp only [runWasmObsAux] at h1 h2
          cases hs : stepWasmObs m st with
          | trap t => simp [hs] at h1
          | halt rv mem c ev =>
              simp only [hs, ExecOutcomeObs.ok.injEq] at h1 h2
              exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1,
                     h1.2.2.1.symm.trans h2.2.2.1, h1.2.2.2.symm.trans h2.2.2.2⟩
          | cont st' ev =>
              simp only [hs] at h1 h2
              exact ih h1 h2

/-- Determinism / uniqueness of `runWasmObs` outcomes across any two sufficient fuels. -/
theorem runWasmObs_ok_unique {m : WasmModule} {st : ExecState}
    {f1 f2 : Nat} {v1 v2 : List Val} {mem1 mem2 : WasmMem} {c1 c2 : WasmCostVec}
    {obs1 obs2 : List WasmObsEvent}
    (h1 : runWasmObs m f1 st = .ok v1 mem1 c1 obs1)
    (h2 : runWasmObs m f2 st = .ok v2 mem2 c2 obs2) :
    v1 = v2 ∧ mem1 = mem2 ∧ c1 = c2 ∧ obs1 = obs2 :=
  runWasmObsAux_ok_unique h1 h2

/-- Determinism / uniqueness of `execModuleObs` outcomes across any two sufficient fuels. -/
theorem execModuleObs_ok_unique {m : WasmModule} {name : String} {args : List Val} {mem0 : WasmMem}
    {f1 f2 : Nat} {v1 v2 : List Val} {mem1 mem2 : WasmMem} {c1 c2 : WasmCostVec}
    {obs1 obs2 : List WasmObsEvent}
    (h1 : execModuleObs m name args mem0 f1 = .ok v1 mem1 c1 obs1)
    (h2 : execModuleObs m name args mem0 f2 = .ok v2 mem2 c2 obs2) :
    v1 = v2 ∧ mem1 = mem2 ∧ c1 = c2 ∧ obs1 = obs2 := by
  unfold execModuleObs at h1 h2
  cases hf : findExportedFunc m name with
  | none => simp [hf] at h1
  | some fidx =>
      simp only [hf] at h1 h2
      cases hi : initExecState m fidx args mem0 with
      | none => simp [hi] at h1
      | some st0 =>
          simp only [hi] at h1 h2
          exact runWasmObs_ok_unique h1 h2

/-- **Paired-Run Wasm Observation Equality (`compileIRToWasm_obs_eq_of_ir_obs_eq`)**:
    For EVERY well-formed `IRProg`, whenever two valid runs agree on their IR-level
    observation event stream (`irObs1.events = irObs2.events`), their compiled Wasm
    executions produce LITERALLY IDENTICAL raw `List WasmObsEvent` (`wObs1 = wObs2`)
    AND literally identical five-axis `WasmCostVec` (`c1 = c2`)! -/
theorem compileIRToWasm_obs_eq_of_ir_obs_eq (prog : IRProg) (hwf : prog.wf)
    {inp1 inp2 : IRInput}
    (hlen1 : inp1.inWords.length ≤ MAX_ARRAY_LEN)
    (hlen2 : inp2.inWords.length ≤ MAX_ARRAY_LEN)
    {res1 res2 : IRResult} {irObs1 irObs2 : IRObs}
    (heval1 : evalIRProgObs prog inp1 = some (res1, irObs1))
    (heval2 : evalIRProgObs prog inp2 = some (res2, irObs2))
    (hirEq : irObs1.events = irObs2.events)
    {f1 f2 : Nat} {v1 v2 : List Val} {mem1 mem2 : WasmMem} {c1 c2 : WasmCostVec}
    {wObs1 wObs2 : List WasmObsEvent}
    (hx1 : execModuleObs (compileIRToWasm prog) "wrela_entry"
      (wasmArgsOfIRInput inp1) (initWasmMemForIR inp1) f1 = .ok v1 mem1 c1 wObs1)
    (hx2 : execModuleObs (compileIRToWasm prog) "wrela_entry"
      (wasmArgsOfIRInput inp2) (initWasmMemForIR inp2) f2 = .ok v2 mem2 c2 wObs2) :
    wObs1 = wObs2 ∧ c1 = c2 := by
  obtain ⟨fuel1, m1', c1', o1', _, hrun1, _, _, _, _, _, _, _, _, _, hrep1⟩ :=
    compileIRToWasm_simulates_replay prog hwf inp1 hlen1 heval1 0
  obtain ⟨fuel2, m2', c2', o2', _, hrun2, _, _, _, _, _, _, _, _, _, hrep2⟩ :=
    compileIRToWasm_simulates_replay prog hwf inp2 hlen2 heval2 0
  obtain ⟨_, _, hc1, ho1⟩ := execModuleObs_ok_unique hx1 (hrun1 fuel1 (Nat.le_refl _))
  obtain ⟨_, _, hc2, ho2⟩ := execModuleObs_ok_unique hx2 (hrun2 fuel2 (Nat.le_refl _))
  rw [hirEq] at hrep1
  have hp : (c1', o1') = (c2', o2') := Option.some.inj (hrep1.symm.trans hrep2)
  exact ⟨ho1.trans ((Prod.mk.inj hp).2.trans ho2.symm),
         hc1.trans ((Prod.mk.inj hp).1.trans hc2.symm)⟩

/-- Generic Wasm machine `TransitionContract` for a compiled Wasm module `m`. -/
noncomputable def wasmMachineContract {I E : Type}
    (m : WasmModule) (outWords : Nat) (bound : WasmCostBound)
    (initP invP : List U64 → Prop) (domP accP : List U64 → I → Prop)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E) :
    TransitionContract (List U64) I U64 E EffectRecord where
  init   := initP
  inv    := invP
  dom    := domP
  accept := accP
  step   := fun st inp st' out effs =>
    let (cmd, a0, a1, a2) := encodeIn inp
    let irIn := IRInput.ofMachine st cmd a0 a1 a2
    ∃ fuel retVals memFinal cost wasmObs,
      execModuleObs m "wrela_entry" (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
        .ok retVals memFinal cost wasmObs ∧
      retVals = [.i64 (readWasmRetReply memFinal)] ∧
      cost.le (bound.eval outWords) ∧
      (readWasmRetEffCnt memFinal).toNat ≤ MAX_EFFECTS ∧
      st' = readWasmOutWords memFinal outWords ∧
      out = decodeOut (readWasmRetStatus memFinal) (readWasmRetReply memFinal) ∧
      effs = readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat

/-- Concrete observed Wasm runner (`ObservedRun ... (List WasmObsEvent)`) executing a compiled
    Wasm module at its certified static fuel bound `progWasmFuelBound prog`. -/
noncomputable def wasmObservedRun {I E : Type}
    (prog : IRProg)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E) :
    ObservedRun (List U64) I U64 E EffectRecord (List WasmObsEvent) :=
  fun st inp =>
    let (cmd, a0, a1, a2) := encodeIn inp
    let irIn := IRInput.ofMachine st cmd a0 a1 a2
    match execModuleObs (compileIRToWasm prog) "wrela_entry"
        (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) (progWasmFuelBound prog) with
    | .ok _ memFinal _ wasmObs =>
        some (readWasmOutWords memFinal prog.outWords,
              decodeOut (readWasmRetStatus memFinal) (readWasmRetReply memFinal),
              readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat,
              wasmObs)
    | .trap _ _ _ _ => none
    | .outOfFuel _ _ _ => none

/-- Canonical IR-level observed runner emitting `List IRObsEvent` for a machine `IRProg`. -/
noncomputable def irObservedRun {I E : Type}
    (prog : IRProg)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E) :
    ObservedRun (List U64) I U64 E EffectRecord (List IRObsEvent) :=
  fun st inp =>
    let (cmd, a0, a1, a2) := encodeIn inp
    match evalIRProgObs prog (IRInput.ofMachine st cmd a0 a1 a2) with
    | some (res, irObs) =>
        some (res.outWords, decodeOut res.status res.reply, res.effects, irObs.events)
    | none => none

/-- Generic lowering refinement lemma: ANY compiled machine `IRProg` refines its IR-level
    `TransitionContract` via `Refines Eq`! Composes immediately with `WrelaIRSpecLib` via
    `Refines.trans`! -/
theorem wasmMachineContract_refines_ir {I E : Type}
    (prog : IRProg) (hwf : prog.wf)
    (initP invP : List U64 → Prop) (domP accP : List U64 → I → Prop)
    (hinvLen : ∀ st, invP st → st.length ≤ MAX_ARRAY_LEN)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E)
    (irContract : TransitionContract (List U64) I U64 E EffectRecord)
    (hinit : irContract.init = initP) (_hinv : irContract.inv = invP)
    (hdom : irContract.dom = domP) (hacc : irContract.accept = accP)
    (hstepIR : ∀ st inp, invP st → domP st inp →
      let (cmd, a0, a1, a2) := encodeIn inp
      ∃ res, evalIRProg prog (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
        irContract.step st inp res.outWords (decodeOut res.status res.reply) res.effects) :
    Refines Eq
      (wasmMachineContract (compileIRToWasm prog) prog.outWords (irWasmCostBound prog)
        initP invP domP accP encodeIn decodeOut)
      irContract where
  init_sim := fun sc hi => ⟨sc, hinit ▸ hi, rfl⟩
  dom_preserve := fun _ _ _ heq _ _ hd => by subst heq; exact hdom ▸ hd
  accept_preserve := fun _ _ _ heq _ _ _ => by subst heq; simp only [wasmMachineContract, hacc]
  step_sim := fun sc sa inp sc' out effs heq hcInv _ hsDom hstep => by
    subst heq
    have hdom' : domP sc inp := hdom ▸ hsDom
    rcases hargs : encodeIn inp with ⟨cmd, a0, a1, a2⟩
    have hstepIR' := hstepIR sc inp hcInv hdom'
    unfold wasmMachineContract at hstep
    dsimp only at hstepIR' hstep
    rw [hargs] at hstepIR' hstep
    dsimp only at hstepIR' hstep
    obtain ⟨res, heval, hirStep⟩ := hstepIR'
    obtain ⟨fuel1, mem1, c1, o1, _, _, hrun1, hrs1, hrr1, hre1, hout1, heff1, heffBnd1, _, _, _⟩ :=
      compileIRToWasm_simulates_unobs prog hwf (IRInput.ofMachine sc cmd a0 a1 a2)
        (by simp [IRInput.ofMachine]; exact hinvLen sc hcInv) heval prog.outWords
    obtain ⟨fuel2, rv2, mem2, c2, o2, hrun2, _, _, _, hsc', hout', heffs'⟩ := hstep
    obtain ⟨_, hmemEq, _, _⟩ := execModuleObs_ok_unique hrun2 (hrun1 fuel1 (Nat.le_refl _))
    subst hmemEq
    have heffNat : (readWasmRetEffCnt mem2).toNat = res.effects.length := by
      rw [hre1]; exact bv64_toNat_ofNat_lt (by simp only [MAX_EFFECTS] at heffBnd1; omega)
    rw [hsc', hout1, hout', hrs1, hrr1, heffs', heffNat, heff1]
    exact ⟨res.outWords, hirStep, rfl⟩

/-- **Generic Theorem #3 (`compileIRToWasm_paired_run_ni`)**:
    Builds a full `WrelaCore.Core.Refinement.HyperRefines` from compiled Wasm execution
    to IR execution and invokes `HyperRefines.preserves_declassifyingNI` to lift ANY
    IR-level `DeclassifyingNI` proof directly to Wasm-level `DeclassifyingNI` over raw
    `WasmObsTrace`! -/
theorem compileIRToWasm_paired_run_ni {I E PS PI PO PEff R_rel : Type}
    (prog : IRProg) (hwf : prog.wf)
    (initP invP : List U64 → Prop) (domP accP : List U64 → I → Prop)
    (hinvLen : ∀ st, invP st → st.length ≤ MAX_ARRAY_LEN)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E)
    (irContract : TransitionContract (List U64) I U64 E EffectRecord)
    (hinit : irContract.init = initP) (hinv : irContract.inv = invP)
    (hdom : irContract.dom = domP) (hacc : irContract.accept = accP)
    (hstepIR : ∀ st inp, invP st → domP st inp →
      let (cmd, a0, a1, a2) := encodeIn inp
      ∃ res, evalIRProg prog (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
        irContract.step st inp res.outWords (decodeOut res.status res.reply) res.effects)
    (view : PublicView (List U64) I U64 E EffectRecord PS PI PO PEff)
    (pol : ReleasePolicy (List U64) I U64 E R_rel)
    (hniIR : DeclassifyingNI irContract (irObservedRun prog encodeIn decodeOut) view pol) :
    DeclassifyingNI
      (wasmMachineContract (compileIRToWasm prog) prog.outWords (irWasmCostBound prog)
        initP invP domP accP encodeIn decodeOut)
      (wasmObservedRun prog encodeIn decodeOut) view pol := by
  let implC := wasmMachineContract (compileIRToWasm prog) prog.outWords (irWasmCostBound prog)
    initP invP domP accP encodeIn decodeOut
  have href : Refines Eq implC irContract :=
    wasmMachineContract_refines_ir prog hwf initP invP domP accP hinvLen encodeIn decodeOut
      irContract hinit hinv hdom hacc hstepIR
  have hhyper : HyperRefines Eq implC irContract
      (wasmObservedRun prog encodeIn decodeOut)
      (irObservedRun prog encodeIn decodeOut)
      view view pol pol :=
    { refines := href
      inv_cover := fun sc hc => ⟨sc, hinv ▸ hc, rfl⟩
      dom_reflect := fun _ _ _ heq _ _ hd => by subst heq; exact hdom ▸ hd
      pub_state_fwd := fun _ _ _ _ h1 h2 h => by subst h1; subst h2; exact h
      pub_in_fwd := fun _ _ h => h
      pub_state_back := fun _ _ _ _ h1 h2 h => by subst h1; subst h2; exact h
      pub_out_back := fun _ _ h => h
      pub_eff_back := fun _ _ h => h
      auth_iff := fun _ _ _ _ h => by subst h; exact Iff.rfl
      release_fwd := fun _ _ _ _ _ _ _ _ h1 h2 h => by subst h1; subst h2; exact h
      run_sim := fun sc sa inp heq hcInv _ hsDom => by
        subst heq
        have hdom' : domP sc inp := hdom ▸ hsDom
        rcases hargs : encodeIn inp with ⟨cmd, a0, a1, a2⟩
        have hstepIR' := hstepIR sc inp hcInv hdom'
        dsimp only at hstepIR'
        rw [hargs] at hstepIR'
        obtain ⟨res, heval, _⟩ := hstepIR'
        have her := eraseIRObs_prog prog (IRInput.ofMachine sc cmd a0 a1 a2)
        rw [heval] at her
        cases hobs : evalIRProgObs prog (IRInput.ofMachine sc cmd a0 a1 a2) with
        | none => rw [hobs] at her; cases her
        | some p =>
            obtain ⟨res', irObs⟩ := p
            rw [hobs] at her; simp only [Option.map_some, Option.some.injEq] at her
            cases her
            obtain ⟨fuel0, memF, cF, wObs, hfb, hrun, hrs, hrr, hre, hout, heff, heffBnd, _, _, _, _⟩ :=
              compileIRToWasm_simulates_replay prog hwf (IRInput.ofMachine sc cmd a0 a1 a2)
                (by simp [IRInput.ofMachine]; exact hinvLen sc hcInv) hobs prog.outWords
            have hex := hrun (progWasmFuelBound prog) hfb
            have heffNat : (readWasmRetEffCnt memF).toNat = res.effects.length := by
              rw [hre]; exact bv64_toNat_ofNat_lt (by simp only [MAX_EFFECTS] at heffBnd; omega)
            have hwEq : wasmObservedRun prog encodeIn decodeOut sc inp =
                some (res.outWords, decodeOut res.status res.reply, res.effects, wObs) := by
              unfold wasmObservedRun; dsimp only; rw [hargs]; dsimp only; rw [hex]
              simp [hout, hrs, hrr, heffNat, heff]
            have hiEq : irObservedRun prog encodeIn decodeOut sc inp =
                some (res.outWords, decodeOut res.status res.reply, res.effects, irObs.events) := by
              unfold irObservedRun; dsimp only; rw [hargs]; dsimp only; rw [hobs]
            constructor
            · rw [hwEq, hiEq]; exact Iff.rfl
            · intro sc' out effs obsC hwc
              rw [hwEq, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hwc
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hwc
              exact ⟨res.outWords, irObs.events, hiEq, rfl⟩
      paired_obs_sim := fun sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 eff1 eff2
          obsC1 obsC2 obsA1 obsA2 h1 h2 hcInv1 hcInv2 _ _ _ _ _ _ _ hwc1 hwc2 hwa1 hwa2 hobsEq => by
        subst h1; subst h2
        rcases hargs1 : encodeIn i1 with ⟨cmd1, a01, a11, a21⟩
        rcases hargs2 : encodeIn i2 with ⟨cmd2, a02, a12, a22⟩
        unfold irObservedRun at hwa1 hwa2; dsimp only at hwa1 hwa2
        rw [hargs1] at hwa1; rw [hargs2] at hwa2; dsimp only at hwa1 hwa2
        cases hev1 : evalIRProgObs prog (IRInput.ofMachine sc1 cmd1 a01 a11 a21) with
        | none => simp [hev1] at hwa1
        | some p1 =>
            cases hev2 : evalIRProgObs prog (IRInput.ofMachine sc2 cmd2 a02 a12 a22) with
            | none => simp [hev2] at hwa2
            | some p2 =>
                obtain ⟨res1, irObs1⟩ := p1
                obtain ⟨res2, irObs2⟩ := p2
                simp only [hev1, Option.some.injEq, Prod.mk.injEq] at hwa1
                simp only [hev2, Option.some.injEq, Prod.mk.injEq] at hwa2
                have hirEvEq : irObs1.events = irObs2.events := hwa1.2.2.2.trans (hobsEq.trans hwa2.2.2.2.symm)
                unfold wasmObservedRun at hwc1 hwc2; dsimp only at hwc1 hwc2
                rw [hargs1] at hwc1; rw [hargs2] at hwc2; dsimp only at hwc1 hwc2
                cases hx1 : execModuleObs (compileIRToWasm prog) "wrela_entry"
                    (wasmArgsOfIRInput (IRInput.ofMachine sc1 cmd1 a01 a11 a21))
                    (initWasmMemForIR (IRInput.ofMachine sc1 cmd1 a01 a11 a21))
                    (progWasmFuelBound prog) with
                | trap _ _ _ _ => simp [hx1] at hwc1
                | outOfFuel _ _ _ => simp [hx1] at hwc1
                | ok rv1 mem1 c1 w1 =>
                    cases hx2 : execModuleObs (compileIRToWasm prog) "wrela_entry"
                        (wasmArgsOfIRInput (IRInput.ofMachine sc2 cmd2 a02 a12 a22))
                        (initWasmMemForIR (IRInput.ofMachine sc2 cmd2 a02 a12 a22))
                        (progWasmFuelBound prog) with
                    | trap _ _ _ _ => simp [hx2] at hwc2
                    | outOfFuel _ _ _ => simp [hx2] at hwc2
                    | ok rv2 mem2 c2 w2 =>
                        simp only [hx1, Option.some.injEq, Prod.mk.injEq] at hwc1
                        simp only [hx2, Option.some.injEq, Prod.mk.injEq] at hwc2
                        have hwEq := (compileIRToWasm_obs_eq_of_ir_obs_eq prog hwf
                          (by simp [IRInput.ofMachine]; exact hinvLen sc1 hcInv1)
                          (by simp [IRInput.ofMachine]; exact hinvLen sc2 hcInv2)
                          hev1 hev2 hirEvEq hx1 hx2).1
                        exact hwc1.2.2.2.symm.trans (hwEq.trans hwc2.2.2.2) }
  exact hhyper.preserves_declassifyingNI hniIR

/-! ============================================================================
    8. End-to-End Wasm Instantiations for ALL FOUR Programs (Reusing `WrelaIRSpecLib`)
    ============================================================================ -/

/-- Compiled `wasm_int` modules for ALL FOUR exact unchanged `WrelaIR` programs. -/
noncomputable def wasmSearchArgminMod   : WasmModule := compileIRToWasm searchArgminIR
noncomputable def wasmFundedLedgerMod   : WasmModule := compileIRToWasm fundedLedgerIR
noncomputable def wasmSeatsBitsetMod    : WasmModule := compileIRToWasm seatsBitsetIR
noncomputable def wasmSeatsSortedSetMod : WasmModule := compileIRToWasm seatsSortedSetIR

/-- Structural AST node count for `IRStmt` (gives an instant byte-size upper bound
    for `encodeFuncBodyPayload` without evaluating LEB128 byte arrays inside `decide`). -/
private noncomputable def irStmtNodes : IRStmt → Nat
  | .nop => 1
  | .seq s1 s2 => 1 + irStmtNodes s1 + irStmtNodes s2
  | .ifThenElse _ t e => 1 + irStmtNodes t + irStmtNodes e
  | .whileLoop _ _ b => 1 + irStmtNodes b
  | _ => 1

private theorem encodeSignedLebGo_len_le : ∀ (fuel : Nat) (val : Int),
    (encodeSignedLebGo fuel val).length ≤ fuel + 1
  | 0, _ => by simp [encodeSignedLebGo]
  | fuel + 1, val => by
      unfold encodeSignedLebGo
      dsimp only
      split
      · simp
      · simp only [List.length_cons]
        have := encodeSignedLebGo_len_le fuel (val.ediv 128)
        omega

private theorem encodeI32Leb_len_le (v : BitVec 32) : (encodeI32Leb v).length ≤ 5 :=
  encodeSignedLebGo_len_le 4 v.toInt

private theorem encodeI64Leb_len_le (v : BitVec 64) : (encodeI64Leb v).length ≤ 10 :=
  encodeSignedLebGo_len_le 9 v.toInt

private theorem encodeMemArg_len_le (ma : MemArg) : (encodeMemArg ma).length ≤ 10 := by
  simp only [encodeMemArg, List.length_append]
  have h1 := encodeU32Leb_len_le_5 ma.align
  have h2 := encodeU32Leb_len_le_5 ma.offset
  omega

private theorem encodeInstrs_append_len (a b : List Instr) :
    (encodeInstrs (a ++ b)).length = (encodeInstrs a).length + (encodeInstrs b).length := by
  induction a with
  | nil => simp [encodeInstrs]
  | cons x xs ih => simp [encodeInstrs, ih, Nat.add_assoc]

private theorem encodeInstrs_compileStmt_len_le (mode : IRMode) :
    ∀ (s : IRStmt), (encodeInstrs (compileStmt mode s)).length ≤ 256 * irStmtNodes s
  | .nop => by simp [compileStmt, encodeInstrs, irStmtNodes]
  | .seq s1 s2 => by
      simp only [compileStmt, encodeInstrs_append_len, irStmtNodes]
      have h1 := encodeInstrs_compileStmt_len_le mode s1
      have h2 := encodeInstrs_compileStmt_len_le mode s2
      omega
  | .assignConst dst val => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have h1 := encodeI64Leb_len_le val; have h2 := encodeU32Leb_len_le_5 dst; omega
  | .assignMov dst src => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have h1 := encodeU32Leb_len_le_5 src; have h2 := encodeU32Leb_len_le_5 dst; omega
  | .assignBinOp dst op lhs rhs => by
      cases op <;> (
        simp only [compileStmt, compileBinOp, compileSafeDivU, compileSafeRemU,
          encodeInstrs_append_len, encodeInstrs, encodeInstr,
          List.length_append, List.length_cons, List.length_nil, irStmtNodes]
        have h1 := encodeU32Leb_len_le_5 dst; have h2 := encodeU32Leb_len_le_5 lhs
        have h3 := encodeU32Leb_len_le_5 rhs
        have h4 := encodeI64Leb_len_le 0#64; have h5 := encodeI64Leb_len_le 1#64
        omega)
  | .select dst c t f => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have h1 := encodeU32Leb_len_le_5 dst; have h2 := encodeU32Leb_len_le_5 c
      have h3 := encodeU32Leb_len_le_5 t; have h4 := encodeU32Leb_len_le_5 f
      have h5 := encodeI64Leb_len_le 0#64; omega
  | .loadWord dst buf idx => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have h1 := encodeU32Leb_len_le_5 dst; have h2 := encodeU32Leb_len_le_5 idx
      have h3 := encodeI32Leb_len_le 3#32; have h4 := encodeMemArg_len_le (i64MemArg (wasmBufBase buf)); omega
  | .storeWord buf idx val => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have h1 := encodeU32Leb_len_le_5 idx; have h2 := encodeU32Leb_len_le_5 val
      have h3 := encodeI32Leb_len_le 3#32; have h4 := encodeMemArg_len_le (i64MemArg (wasmWriteBufBase buf)); omega
  | .emitEffect tag a0 a1 a2 => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have h1 := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL; have h2 := encodeU32Leb_len_le_5 EFF_ADDR_LOCAL
      have h3 := encodeU32Leb_len_le_5 tag; have h4 := encodeU32Leb_len_le_5 a0
      have h5 := encodeU32Leb_len_le_5 a1; have h6 := encodeU32Leb_len_le_5 a2
      have h7 := encodeI32Leb_len_le 5#32; have h8 := encodeI64Leb_len_le 1#64
      have hm0 := encodeMemArg_len_le (i64MemArg WASM_EFFECT_BASE)
      have hm1 := encodeMemArg_len_le (i64MemArg (WASM_EFFECT_BASE + 8))
      have hm2 := encodeMemArg_len_le (i64MemArg (WASM_EFFECT_BASE + 16))
      have hm3 := encodeMemArg_len_le (i64MemArg (WASM_EFFECT_BASE + 24))
      omega
  | .ifThenElse cond t e => by
      simp only [compileStmt, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have hc := encodeU32Leb_len_le_5 cond; have h0 := encodeI64Leb_len_le 0#64
      have ht := encodeInstrs_compileStmt_len_le mode t
      have he := encodeInstrs_compileStmt_len_le mode e
      omega
  | .whileLoop _ cond body => by
      simp only [compileStmt, encodeInstrs, encodeInstr, encodeInstrs_append_len,
        List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have hc := encodeU32Leb_len_le_5 cond; have h0 := encodeI64Leb_len_le 0#64
      have hbr := encodeU32Leb_len_le_5 1
      have hb := encodeInstrs_compileStmt_len_le mode body
      omega
  | .returnOk val => by
      simp only [compileStmt, compileReturnLocal, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, irStmtNodes]
      have hv := encodeU32Leb_len_le_5 val; have he := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL
      have hr := encodeI32Leb_len_le (BitVec.ofNat 32 WASM_RET_BASE)
      have h1 := encodeI64Leb_len_le 1#64
      have hm0 := encodeMemArg_len_le (i64MemArg 0)
      have hm1 := encodeMemArg_len_le (i64MemArg 8)
      have hm2 := encodeMemArg_len_le (i64MemArg 16)
      omega
  | .returnReject err => by
      cases mode <;> (
        simp only [compileStmt, compileReturnLocal, compileReturnConst, encodeInstrs, encodeInstr,
          List.length_append, List.length_cons, List.length_nil, irStmtNodes]
        have hv := encodeU32Leb_len_le_5 err; have he := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL
        have hr := encodeI32Leb_len_le (BitVec.ofNat 32 WASM_RET_BASE)
        have h0 := encodeI64Leb_len_le 0#64
        have hm0 := encodeMemArg_len_le (i64MemArg 0)
        have hm1 := encodeMemArg_len_le (i64MemArg 8)
        have hm2 := encodeMemArg_len_le (i64MemArg 16)
        omega)

theorem compileFuncBody_payload_lt_canon (prog : IRProg) (hnodes : irStmtNodes prog.body < 1000000) :
    (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 2048 := by
  simp only [encodeFuncBodyPayload, compileFuncBody, compileProgBody, encodeInstrs_append_len,
    List.length_append, List.length_cons, List.length_nil]
  have hloc : (encodeVec encodeLocalDecl [{ count := 12, ty := .i64 }, { count := 1, ty := .i32 }]).length ≤ 32 := by decide
  have hepi : (encodeInstrs compileEpilogue).length ≤ 128 := by
    simp only [compileEpilogue, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil]
    have hr := encodeI32Leb_len_le (BitVec.ofNat 32 WASM_RET_BASE)
    have h0 := encodeI64Leb_len_le 0#64
    have he := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL
    have hm0 := encodeMemArg_len_le (i64MemArg 0)
    have hm1 := encodeMemArg_len_le (i64MemArg 8)
    have hm2 := encodeMemArg_len_le (i64MemArg 16)
    omega
  have hb := encodeInstrs_compileStmt_len_le prog.mode prog.body
  omega

private theorem compileFuncBody_payload_lt (prog : IRProg) (hnodes : irStmtNodes prog.body < 1000000) :
    (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 16 := by
  have h := compileFuncBody_payload_lt_canon prog hnodes
  omega

theorem wasmSearchArgminMod_encodable_and_valid :
    decodeModule (encodeModule wasmSearchArgminMod) = .ok wasmSearchArgminMod ∧
    validateModule wasmSearchArgminMod = .ok ⟨wasmSearchArgminMod⟩ :=
  compileIRToWasm_encodable_and_valid searchArgminIR searchArgminIR_wf (compileFuncBody_payload_lt _ (by decide))

theorem wasmFundedLedgerMod_encodable_and_valid :
    decodeModule (encodeModule wasmFundedLedgerMod) = .ok wasmFundedLedgerMod ∧
    validateModule wasmFundedLedgerMod = .ok ⟨wasmFundedLedgerMod⟩ :=
  compileIRToWasm_encodable_and_valid fundedLedgerIR fundedLedgerIR_wf (compileFuncBody_payload_lt _ (by decide))

theorem wasmSeatsBitsetMod_encodable_and_valid :
    decodeModule (encodeModule wasmSeatsBitsetMod) = .ok wasmSeatsBitsetMod ∧
    validateModule wasmSeatsBitsetMod = .ok ⟨wasmSeatsBitsetMod⟩ :=
  compileIRToWasm_encodable_and_valid seatsBitsetIR seatsBitsetIR_wf (compileFuncBody_payload_lt _ (by decide))

theorem wasmSeatsSortedSetMod_encodable_and_valid :
    decodeModule (encodeModule wasmSeatsSortedSetMod) = .ok wasmSeatsSortedSetMod ∧
    validateModule wasmSeatsSortedSetMod = .ok ⟨wasmSeatsSortedSetMod⟩ :=
  compileIRToWasm_encodable_and_valid seatsSortedSetIR seatsSortedSetIR_wf (compileFuncBody_payload_lt _ (by decide))

/-- **End-to-End Wasm Theorem #1 (`wasm_search_argmin_correct`)**:
    Instantiates `compileIRToWasm_simulates_unobs` + unchanged `searchArgminIR_correct`!
    Proves trap-free Wasm execution, exact smallest-index argmin return `[.i64 idx]`,
    `WASM_RET_BASE` header, read-only input framing, exact observation preservation,
    and certified 5-axis `WasmCostBound`! -/
theorem wasm_search_argmin_correct
    (xs : List U64) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∃ fuel0 memFinal cost wasmObs irObs idx,
      evalIRProgObs searchArgminIR (IRInput.ofPureArray xs) =
        some ({ status := 1#64, reply := idx, outWords := [], effects := [] }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmSearchArgminMod "wrela_entry"
          (wasmArgsOfIRInput (IRInput.ofPureArray xs))
          (initWasmMemForIR (IRInput.ofPureArray xs)) fuel =
          .ok [.i64 idx] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = 1#64 ∧
      readWasmRetReply memFinal = idx ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      IsArgminSmallest xs idx ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound searchArgminIR).eval xs.length) := by
  obtain ⟨res, heval, hst, heff, harg⟩ := searchArgminIR_correct xs h1len hmax
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs searchArgminIR searchArgminIR_wf
      (IRInput.ofPureArray xs) hmax heval xs.length
  have houtNil : res.outWords = [] := by simpa [readWasmOutWords, searchArgminIR] using hout.symm
  have hresEq : res = { status := 1#64, reply := res.reply, outWords := [], effects := [] } := by
    cases res; congr 1
  exact ⟨fuel0, memF, cost, wObs, irObs, res.reply, hresEq ▸ hobs, hrun,
    by rw [hrs, hst], hrr, by rw [hre, heff]; rfl, harg, hproj, hcost⟩

/-- **End-to-End Wasm Theorem #2 (`wasm_funded_ledger_refines_abs`, `wasm_funded_ledger_correct`)**:
    Composes `wasmMachineContract_refines_ir` with UNCHANGED `fundedLedgerIR_refines_ledgerAbs`
    via `Refines.trans`! -/
noncomputable def wasmFundedLedgerContract :
    TransitionContract (List U64) LedgerInput U64 LedgerErr EffectRecord :=
  wasmMachineContract wasmFundedLedgerMod LEDGER_ACCOUNTS (irWasmCostBound fundedLedgerIR)
    (fun st => st = ledgerInitState) (fun st => st.length = LEDGER_ACCOUNTS)
    (fun _ _ => True) ledgerAccept
    (fun inp => (0#64, inp.src, inp.dst, inp.amt)) decodeLedgerOutcome

theorem wasm_funded_ledger_refines_abs :
    Refines (relCompInv fundedLedgerContract.inv Eq Eq)
      wasmFundedLedgerContract ledgerAbstractContract :=
  Refines.trans fundedLedgerIR_refines_ledgerAbs.1.1
    (wasmMachineContract_refines_ir fundedLedgerIR fundedLedgerIR_wf
      _ _ _ _ (fun st h => by rw [h]; decide) _ _ fundedLedgerContract rfl rfl rfl rfl
      (fun st inp hinv _ => by
        obtain ⟨res, heval, _⟩ := fundedLedgerIR_eval_spec st hinv inp
        exact ⟨res, heval, res, heval, rfl, rfl, rfl⟩))
    fundedLedgerIR_refines_ledgerAbs.2

theorem wasm_funded_ledger_conserves :
    Conserves ledgerSumInt wasmFundedLedgerContract :=
  fun s inp s' out effs hsInv hdom hstep =>
    wasm_funded_ledger_refines_abs.preserves_conserves
      ledgerAbstractContract_conserves
      (fun _ _ ⟨_, _, h1, h2⟩ => by subst h1; subst h2; rfl)
      ⟨s, hsInv, rfl, rfl⟩ hsInv hsInv hdom hstep

theorem wasm_funded_ledger_frame_closed :
    InputFrameClosed wasmFundedLedgerContract ledgerOtherAccounts :=
  fun s inp s' out effs hsInv hdom hstep =>
    wasm_funded_ledger_refines_abs.preserves_inputFrame
      ledgerAbstractContract_inputFrameClosed
      (fun _ _ _ ⟨_, _, h1, h2⟩ => by subst h1; subst h2; rfl)
      ⟨s, hsInv, rfl, rfl⟩ hsInv hsInv hdom hstep

theorem wasm_funded_ledger_correct
    (st : List U64) (hinv : st.length = LEDGER_ACCOUNTS) (inp : LedgerInput) :
    let irIn := IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs fundedLedgerIR irIn =
        some ({ status := readWasmRetStatus memFinal,
                reply := readWasmRetReply memFinal,
                outWords := readWasmOutWords memFinal LEDGER_ACCOUNTS,
                effects := readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmFundedLedgerMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (readWasmRetReply memFinal)] memFinal cost wasmObs) ∧
      (readWasmRetEffCnt memFinal).toNat ≤ 1 ∧
      ledgerAbstractContract.step st inp
        (readWasmOutWords memFinal LEDGER_ACCOUNTS)
        (decodeLedgerOutcome (readWasmRetStatus memFinal) (readWasmRetReply memFinal))
        (readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat) ∧
      ledgerSumInt (readWasmOutWords memFinal LEDGER_ACCOUNTS) = ledgerSumInt st ∧
      projectWasmObs memFinal wasmObs = (irObs : IRObs).events ∧
      cost.le ((irWasmCostBound fundedLedgerIR).eval LEDGER_ACCOUNTS) := by
  dsimp only
  obtain ⟨res, heval, hstepA⟩ := fundedLedgerIR_eval_spec st hinv inp
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, heff, heffBnd, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs fundedLedgerIR fundedLedgerIR_wf
      (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt)
      (by simp [IRInput.ofMachine, hinv, LEDGER_ACCOUNTS, MAX_ARRAY_LEN]) heval LEDGER_ACCOUNTS
  have hout' : readWasmOutWords memF LEDGER_ACCOUNTS = res.outWords := hout
  have heffNat : (readWasmRetEffCnt memF).toNat = res.effects.length := by
    rw [hre]; exact bv64_toNat_ofNat_lt (by simp only [MAX_EFFECTS] at heffBnd; omega)
  have heffLe1 : res.effects.length ≤ 1 := by
    rcases hstepA.2 with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ <;> simp [he]
  have hcons := ledgerAbstractContract_conserves st inp res.outWords
    (decodeLedgerOutcome res.status res.reply) res.effects hinv trivial hstepA
  exact ⟨fuel0, memF, cost, wObs, irObs,
    by rw [hrs, hrr, hout', heffNat, heff]; exact hobs,
    by rw [hrr]; exact hrun,
    heffNat ▸ heffLe1,
    by rw [hout', hrs, hrr, heffNat, heff]; exact hstepA,
    by rw [hout']; exact hcons, hproj, hcost⟩

/-- **End-to-End Wasm Theorem #3 (`wasm_seats_bitset_refines_abs`, `wasm_seats_bitset_correct`)**:
    Composes `wasmMachineContract_refines_ir` with UNCHANGED `seatsBitsetIR_refines_seatsAbs`
    via `Refines.trans`! -/
noncomputable def wasmSeatsBitsetContract :
    TransitionContract (List U64) SeatsInput U64 SeatsErr EffectRecord :=
  wasmMachineContract wasmSeatsBitsetMod 1 (irWasmCostBound seatsBitsetIR)
    (fun st => st = [0#64]) (fun st => st.length = 1) (fun _ _ => True)
    seatsBitsetContract.accept SeatsInput.toCmdArgs decodeSeatsOutcome

theorem wasm_seats_bitset_refines_abs :
    Refines (relCompInv seatsBitsetContract.inv Eq R_bitset)
      wasmSeatsBitsetContract seatsAbstractContract :=
  Refines.trans seatsBitsetIR_refines_seatsAbs.1.1
    (wasmMachineContract_refines_ir seatsBitsetIR seatsBitsetIR_wf
      _ _ _ _ (fun st h => by rw [h]; decide) _ _ seatsBitsetContract rfl rfl rfl rfl
      (fun st inp hinv _ => by
        cases st with
        | nil => cases hinv
        | cons mask rest =>
            cases rest with
            | cons _ _ => cases hinv
            | nil =>
                obtain ⟨res, heval, _, _⟩ := seatsBitsetIR_eval_spec mask inp
                exact ⟨res, heval, res, heval, rfl, rfl, rfl⟩))
    seatsBitsetIR_refines_seatsAbs.2

theorem wasm_seats_bitset_correct (mask : U64) (inp : SeatsInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let irIn := IRInput.ofMachine [mask] cmd a0 a1 a2
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs seatsBitsetIR irIn =
        some ({ status := readWasmRetStatus memFinal,
                reply := readWasmRetReply memFinal,
                outWords := readWasmOutWords memFinal 1,
                effects := readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmSeatsBitsetMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (readWasmRetReply memFinal)] memFinal cost wasmObs) ∧
      seatsAbstractContract.step (bitsetDenotes mask) inp
        (bitsetDenotes ((readWasmOutWords memFinal 1).getD 0 0#64))
        (decodeSeatsOutcome (readWasmRetStatus memFinal) (readWasmRetReply memFinal))
        (readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat) ∧
      projectWasmObs memFinal wasmObs = (irObs : IRObs).events ∧
      cost.le ((irWasmCostBound seatsBitsetIR).eval 1) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hspec := seatsBitsetIR_eval_spec mask inp
  dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
  obtain ⟨res, heval, hstepA, _⟩ := hspec
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, heff, heffBnd, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs seatsBitsetIR seatsBitsetIR_wf
      (IRInput.ofMachine [mask] cmd a0 a1 a2) (by simp [IRInput.ofMachine, MAX_ARRAY_LEN]) heval 1
  have hout' : readWasmOutWords memF 1 = res.outWords := hout
  have heffNat : (readWasmRetEffCnt memF).toNat = res.effects.length := by
    rw [hre]; exact bv64_toNat_ofNat_lt (by simp only [MAX_EFFECTS] at heffBnd; omega)
  exact ⟨fuel0, memF, cost, wObs, irObs,
    by rw [hrs, hrr, hout', heffNat, heff]; exact hobs,
    by rw [hrr]; exact hrun,
    by rw [hout', hrs, hrr, heffNat, heff]; exact hstepA, hproj, hcost⟩

/-- **End-to-End Wasm Theorem #4 (`wasm_seats_sorted_set_refines_abs`, `wasm_seats_sorted_set_correct`)**:
    Composes `wasmMachineContract_refines_ir` with UNCHANGED `seatsSortedSetIR_refines_seatsAbs`
    via `Refines.trans` — proving the SECOND radically different Wasm binary against the
    EXACT SAME `seatsAbstractContract`! -/
noncomputable def wasmSeatsSortedSetContract :
    TransitionContract (List U64) SeatsInput U64 SeatsErr EffectRecord :=
  wasmMachineContract wasmSeatsSortedSetMod 65 (irWasmCostBound seatsSortedSetIR)
    (fun st => st = sortedSetInit) SortedSetInv (fun _ _ => True)
    seatsSortedSetContract.accept SeatsInput.toCmdArgs decodeSeatsOutcome

theorem wasm_seats_sorted_set_refines_abs :
    Refines (relCompInv seatsSortedSetContract.inv Eq R_sorted)
      wasmSeatsSortedSetContract seatsAbstractContract :=
  Refines.trans seatsSortedSetIR_refines_seatsAbs.1.1
    (wasmMachineContract_refines_ir seatsSortedSetIR seatsSortedSetIR_wf
      _ _ _ _ (fun st h => by rw [h.len65]; decide) _ _ seatsSortedSetContract rfl rfl rfl rfl
      (fun st inp hinv _ => by
        obtain ⟨res, heval, _, _⟩ := seatsSortedSetIR_eval_spec st hinv inp
        exact ⟨res, heval, res, heval, rfl, rfl, rfl⟩))
    seatsSortedSetIR_refines_seatsAbs.2

theorem wasm_seats_sorted_set_correct (st : List U64) (hinv : SortedSetInv st) (inp : SeatsInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let irIn := IRInput.ofMachine st cmd a0 a1 a2
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs seatsSortedSetIR irIn =
        some ({ status := readWasmRetStatus memFinal,
                reply := readWasmRetReply memFinal,
                outWords := readWasmOutWords memFinal 65,
                effects := readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmSeatsSortedSetMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (readWasmRetReply memFinal)] memFinal cost wasmObs) ∧
      SortedSetInv (readWasmOutWords memFinal 65) ∧
      seatsAbstractContract.step (sortedSetDenotes st) inp
        (sortedSetDenotes (readWasmOutWords memFinal 65))
        (decodeSeatsOutcome (readWasmRetStatus memFinal) (readWasmRetReply memFinal))
        (readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat) ∧
      projectWasmObs memFinal wasmObs = (irObs : IRObs).events ∧
      cost.le ((irWasmCostBound seatsSortedSetIR).eval 65) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hspec := seatsSortedSetIR_eval_spec st hinv inp
  dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
  obtain ⟨res, heval, hinv', hstepA⟩ := hspec
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, heff, heffBnd, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs seatsSortedSetIR seatsSortedSetIR_wf
      (IRInput.ofMachine st cmd a0 a1 a2) (by simp [IRInput.ofMachine, hinv.len65, MAX_ARRAY_LEN]) heval 65
  have hout' : readWasmOutWords memF 65 = res.outWords := hout
  have heffNat : (readWasmRetEffCnt memF).toNat = res.effects.length := by
    rw [hre]; exact bv64_toNat_ofNat_lt (by simp only [MAX_EFFECTS] at heffBnd; omega)
  exact ⟨fuel0, memF, cost, wObs, irObs,
    by rw [hrs, hrr, hout', heffNat, heff]; exact hobs,
    by rw [hrr]; exact hrun,
    hout' ▸ hinv', by rw [hout', hrs, hrr, heffNat, heff]; exact hstepA, hproj, hcost⟩

/-- Helper: `seatsAbstractContract.step` is deterministic (unique next `SeatSet`, unique `Outcome`,
    unique `List EffectRecord`). -/
private theorem seatsAbstractContract_step_det {sa sa1 sa2 : SeatSet} {inp : SeatsInput}
    {o1 o2 : Outcome U64 SeatsErr} {e1 e2 : List EffectRecord}
    (h1 : seatsAbstractContract.step sa inp sa1 o1 e1)
    (h2 : seatsAbstractContract.step sa inp sa2 o2 e2) :
    sa1 = sa2 ∧ o1 = o2 ∧ e1 = e2 := by
  cases inp with
  | reserve =>
      rcases h1 with ⟨r1, hm1, hsa1, ho1, he1⟩ | ⟨hnf1, hsa1, ho1, he1⟩
      · rcases h2 with ⟨r2, hm2, hsa2, ho2, he2⟩ | ⟨hnf2, _, _, _⟩
        · have hrEq : r1 = r2 := by
            apply Fin.ext
            rcases Nat.lt_trichotomy r1.val r2.val with hlt | heq | hgt
            · have := hm2.2 r1 hlt; rw [hm1.1] at this; cases this
            · exact heq
            · have := hm1.2 r2 hgt; rw [hm2.1] at this; cases this
          subst hrEq
          exact ⟨hsa1.trans hsa2.symm, ho1.trans ho2.symm, he1.trans he2.symm⟩
        · exact absurd ⟨r1, hm1.1⟩ hnf2
      · rcases h2 with ⟨r2, hm2, _, _, _⟩ | ⟨_, hsa2, ho2, he2⟩
        · exact absurd ⟨r2, hm2.1⟩ hnf1
        · exact ⟨hsa1.trans hsa2.symm, ho1.trans ho2.symm, he1.trans he2.symm⟩
  | release seat =>
      obtain ⟨hsa1, ho1, he1⟩ := h1
      obtain ⟨hsa2, ho2, he2⟩ := h2
      exact ⟨hsa1.trans hsa2.symm, ho1.trans ho2.symm, he1.trans he2.symm⟩

/-- **Dual-Representation Wasm Equivalence (`wasm_seats_dual_repr_equiv`)**:
    Proves BOTH `wasmSeatsBitsetContract` AND `wasmSeatsSortedSetContract` refine the
    **EXACT SAME `seatsAbstractContract`**, AND on ANY bitset state `[mask]` and sorted-set
    state `stSorted` representing the same `SeatSet` and ANY `inp : SeatsInput`, both
    compiled Wasm binaries terminate cleanly and agree on:
    - exact observable `Outcome U64 SeatsErr`,
    - exact emitted `List EffectRecord`, AND
    - exact resulting abstract `SeatSet` (`bitsetDenotes mask' = sortedSetDenotes stSorted'`)! -/
theorem wasm_seats_dual_repr_equiv :
    Refines (relCompInv seatsBitsetContract.inv Eq R_bitset)
      wasmSeatsBitsetContract seatsAbstractContract ∧
    Refines (relCompInv seatsSortedSetContract.inv Eq R_sorted)
      wasmSeatsSortedSetContract seatsAbstractContract ∧
    ∀ (mask : U64) (stSorted : List U64) (_hinv : SortedSetInv stSorted)
      (_hden : bitsetDenotes mask = sortedSetDenotes stSorted) (inp : SeatsInput),
      let (cmd, a0, a1, a2) := inp.toCmdArgs
      ∃ f1 m1 c1 o1 f2 m2 c2 o2,
        (∀ fuel, f1 ≤ fuel →
          execModuleObs wasmSeatsBitsetMod "wrela_entry"
            (wasmArgsOfIRInput (IRInput.ofMachine [mask] cmd a0 a1 a2))
            (initWasmMemForIR (IRInput.ofMachine [mask] cmd a0 a1 a2)) fuel =
            .ok [.i64 (readWasmRetReply m1)] m1 c1 o1) ∧
        (∀ fuel, f2 ≤ fuel →
          execModuleObs wasmSeatsSortedSetMod "wrela_entry"
            (wasmArgsOfIRInput (IRInput.ofMachine stSorted cmd a0 a1 a2))
            (initWasmMemForIR (IRInput.ofMachine stSorted cmd a0 a1 a2)) fuel =
            .ok [.i64 (readWasmRetReply m2)] m2 c2 o2) ∧
        decodeSeatsOutcome (readWasmRetStatus m1) (readWasmRetReply m1) =
          decodeSeatsOutcome (readWasmRetStatus m2) (readWasmRetReply m2) ∧
        readWasmEffects m1 (readWasmRetEffCnt m1).toNat =
          readWasmEffects m2 (readWasmRetEffCnt m2).toNat ∧
        bitsetDenotes ((readWasmOutWords m1 1).getD 0 0#64) =
          sortedSetDenotes (readWasmOutWords m2 65) := by
  refine ⟨wasm_seats_bitset_refines_abs, wasm_seats_sorted_set_refines_abs, ?_⟩
  intro mask stSorted hinv hden inp
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hb := wasm_seats_bitset_correct mask inp
  have hs := wasm_seats_sorted_set_correct stSorted hinv inp
  dsimp only at hb hs; rw [hargs] at hb hs; dsimp only at hb hs
  obtain ⟨f1, m1, c1, o1, _, _, hrun1, hst1, _, _⟩ := hb
  obtain ⟨f2, m2, c2, o2, _, _, hrun2, _, hst2, _, _⟩ := hs
  rw [hden] at hst1
  obtain ⟨hsaEq, hoEq, heEq⟩ := seatsAbstractContract_step_det hst1 hst2
  exact ⟨f1, m1, c1, o1, f2, m2, c2, o2, hrun1, hrun2, hoEq, heEq, hsaEq⟩

/-! ============================================================================
    9. Negative Checked Theorems (`¬ ...`)
    ============================================================================ -/

/-- Local computable sequential-composition helper for concrete negative test IR programs. -/
private noncomputable def seqL : List IRStmt → IRStmt
  | []      => .nop
  | [s]     => s
  | s :: ss => .seq s (seqL ss)

/-- Mutated `search_argmin` IR program using `.ule` (`<=`) instead of `.ult` (`<`), breaking
    smallest-index tie-breaking on equal minima! -/
noncomputable def wrongTieSearchArgminIR : IRProg where
  name       := "search_argmin_wrong_tie"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := seqL
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .loadWord 7 .inBuf 5
    , .assignConst 8 0#64
    , .assignConst 9 1#64
    , .assignBinOp 10 .ult 9 0
    , .whileLoop MAX_ARRAY_LEN 10
        (seqL
          [ .loadWord 11 .inBuf 9
          , .assignBinOp 12 .ule 11 7     -- BUG: `<=` instead of `<` picks LAST min index!
          , .select 7 12 11 7
          , .select 8 12 9 8
          , .assignBinOp 9 .add 9 6
          , .assignBinOp 10 .ult 9 0
          ])
    , .returnOk 8
    ]

theorem wrongTieSearchArgminIR_wf : wrongTieSearchArgminIR.wf := by
  refine ⟨?_, by decide, by decide⟩
  simp [wrongTieSearchArgminIR, seqL, IRStmt.wfSlots, MAX_SLOTS]

/-- **Negative Checked Theorem #1 (`neg_wasm_wrong_tie`)**:
    Mutating `search_argmin`'s tie-break comparison from `<` (`.ult`) to `<=` (`.ule`)
    compiles to a valid Wasm module that STRICTLY FAILS `IsArgminSmallest`! -/
theorem neg_wasm_wrong_tie :
    ¬ (∀ (xs : List U64), 1 ≤ xs.length → xs.length ≤ MAX_ARRAY_LEN →
        ∃ fuel memFinal cost wasmObs idx,
          execModuleObs (compileIRToWasm wrongTieSearchArgminIR) "wrela_entry"
            (wasmArgsOfIRInput (IRInput.ofPureArray xs))
            (initWasmMemForIR (IRInput.ofPureArray xs)) fuel =
            .ok [.i64 idx] memFinal cost wasmObs ∧
          IsArgminSmallest xs idx) := by
  intro hspec
  let xs : List U64 := [10#64, 5#64, 5#64]
  obtain ⟨fuel, memF, cost, obs, idx, hrun, harg⟩ := hspec xs (by decide) (by decide)
  have heval : evalIRProg wrongTieSearchArgminIR (IRInput.ofPureArray xs) =
      some { status := 1#64, reply := 2#64, outWords := [], effects := [] } := by
    decide
  obtain ⟨f0, m0, c0, o0, _, _, hrun0, _, _, _, _, _, _, _, _, _⟩ :=
    compileIRToWasm_simulates_unobs wrongTieSearchArgminIR wrongTieSearchArgminIR_wf
      (IRInput.ofPureArray xs) (by decide) heval xs.length
  obtain ⟨hv, _, _, _⟩ := execModuleObs_ok_unique hrun (hrun0 f0 (Nat.le_refl _))
  have hidx : idx = 2#64 := by simpa using hv
  subst hidx
  have hstrict := harg.2.2 1 (by decide)
  simp [xs] at hstrict

/-- Simple 1-word output store IR program (`outBuf[0] := 42; returnOk 1`). -/
noncomputable def storeOneIR : IRProg where
  name       := "store_one"
  mode       := .machine
  outWords   := 1
  maxEffects := 0
  body := seqL
    [ .assignConst 5 0#64
    , .assignConst 6 42#64
    , .storeWord .outBuf 5 6
    , .assignConst 7 1#64
    , .returnOk 7
    ]

/-- Buggy Wasm module whose output store frame is shifted by +8 bytes (`WASM_OUT_BASE + 8`)! -/
def shiftedFrameMod : WasmModule where
  types   := [wrelaEntryType]
  funcs   := [0]
  memory  := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }
  exports := [{ name := "memory", desc := .mem 0 }, { name := "wrela_entry", desc := .func 0 }]
  codes   := [{
    locals := []
    body :=
      [ .i32_const 0#32
      , .i64_const 42#64
      , .i64_store (i64MemArg (WASM_OUT_BASE + 8))   -- BUG: shifted frame +8 bytes!
      , .i64_const 1#64
      , .return_
      ]
  }]

/-- Helper: evaluate `execModuleObs` cleanly from `findExportedFunc`, `initExecState`, and `StepsHalt`
    without triggering kernel WHNF on concrete `WasmMem` terms. -/
private theorem execModuleObs_of_stepsHalt {m : WasmModule} {name : String} {fidx : Nat}
    {args : List Val} {mem0 : WasmMem} {st0 : ExecState} {n fuel : Nat}
    {vals : List Val} {memF : WasmMem} {cost : WasmCostVec} {obs : List WasmObsEvent}
    (hf : findExportedFunc m name = some fidx)
    (hi : initExecState m fidx args mem0 = some st0)
    (hh : StepsHalt m n st0 vals memF cost obs) (hle : n ≤ fuel) :
    execModuleObs m name args mem0 fuel = .ok vals memF cost obs := by
  unfold execModuleObs
  rw [hf]; dsimp only
  rw [hi]; dsimp only
  exact hh.runWasmObs_eq hle

/-- Helper: single `cont` step of `runWasmObsAux` (avoids kernel WHNF). -/
private theorem runWasmObsAux_cont {m : WasmModule} {fuel : Nat} {st st' : ExecState}
    {ev acc : List WasmObsEvent}
    (hs : stepWasmObs m st = .cont st' ev) :
    runWasmObsAux m (fuel + 1) st acc = runWasmObsAux m fuel st' (ev.reverse ++ acc) := by
  conv => lhs; unfold runWasmObsAux
  rw [hs]

/-- Helper: single `trap` step of `runWasmObsAux` (avoids kernel WHNF). -/
private theorem runWasmObsAux_trap {m : WasmModule} {fuel : Nat} {st : ExecState}
    {tk : TrapKind} {mem : WasmMem} {cost : WasmCostVec} {ev acc : List WasmObsEvent}
    (hs : stepWasmObs m st = .trap tk mem cost ev) :
    runWasmObsAux m (fuel + 1) st acc = .trap tk mem cost (ev.reverse ++ acc).reverse := by
  unfold runWasmObsAux; rw [hs]

/-- Helper: evaluate `wasmObservedRun` cleanly from an `execModuleObs = .ok` witness without
    triggering kernel WHNF on `initWasmMemForIR`. -/
private theorem wasmObservedRun_eq_of_exec {I E : Type} (prog : IRProg)
    (encodeIn : I → U64 × U64 × U64 × U64) (decodeOut : U64 → U64 → Outcome U64 E)
    (st : List U64) (inp : I) {retVals : List Val} {memF : WasmMem} {cost : WasmCostVec}
    {wasmObs : List WasmObsEvent}
    (hx : let (cmd, a0, a1, a2) := encodeIn inp
          let irIn := IRInput.ofMachine st cmd a0 a1 a2
          execModuleObs (compileIRToWasm prog) "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) (progWasmFuelBound prog) =
            .ok retVals memF cost wasmObs) :
    wasmObservedRun prog encodeIn decodeOut st inp =
      some (readWasmOutWords memF prog.outWords,
            decodeOut (readWasmRetStatus memF) (readWasmRetReply memF),
            readWasmEffects memF (readWasmRetEffCnt memF).toNat,
            wasmObs) := by
  unfold wasmObservedRun
  rcases h : encodeIn inp with ⟨cmd, a0, a1, a2⟩
  rw [h] at hx
  dsimp only at hx ⊢
  rw [hx]

/-- **Negative Checked Theorem #2 (`neg_wasm_shifted_frame`)**:
    Shifting the output linear-memory frame offset by +8 bytes (`WASM_OUT_BASE + 8` vs
    `WASM_OUT_BASE`) STRICTLY FAILS Wasm simulation against `evalIRProg storeOneIR`! -/
theorem neg_wasm_shifted_frame :
    ¬ (∀ (inp : IRInput) (res : IRResult),
        evalIRProg storeOneIR inp = some res →
        ∃ fuel vals memFinal cost obs,
          execModuleObs shiftedFrameMod "wrela_entry"
            (wasmArgsOfIRInput inp) (initWasmMemForIR inp) fuel =
            .ok vals memFinal cost obs ∧
          readWasmOutWords memFinal 1 = res.outWords) := by
  intro hsim
  let inp : IRInput := IRInput.ofMachine [0#64] 0#64 0#64 0#64 0#64
  have heval : evalIRProg storeOneIR inp =
      some { status := 1#64, reply := 1#64, outWords := [42#64], effects := [] } := by
    decide
  obtain ⟨fuel, vals, memF, cost, obs, hrun, hout⟩ := hsim inp _ heval
  obtain ⟨_, hm0sz, _, hm0zero⟩ := initWasmMemForIR_props inp (by decide)
  generalize initWasmMemForIR inp = mem0 at hrun hm0sz hm0zero
  have hbA : WASM_OUT_BASE + 8 + 8 ≤ mem0.bytes.size := by rw [hm0sz]; decide
  let m1 := writeWasmWord mem0 (WASM_OUT_BASE + 8) 42#64
  have hfind : findExportedFunc shiftedFrameMod "wrela_entry" = some 0 := rfl
  let shiftedBody : List Instr :=
    [ .i32_const 0#32
    , .i64_const 42#64
    , .i64_store (i64MemArg (WASM_OUT_BASE + 8))
    , .i64_const 1#64
    , .return_
    ]
  let lf0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := shiftedBody }
  let cf0 : CallFrame :=
    { locals := (wasmArgsOfIRInput inp).toArray
      resultArity := 1
      labels := [lf0] }
  have hinit : initExecState shiftedFrameMod 0 (wasmArgsOfIRInput inp) mem0 =
      some { mem := mem0, cost := WasmCostVec.zero, frames := [cf0] } := by
    unfold initExecState
    simp [shiftedFrameMod, funcTypeOf?, wrelaEntryType, wasmArgsOfIRInput, Val.typeOf,
      show (ValType.i64 == ValType.i64) = true by decide, cf0, lf0, shiftedBody]
  have h0toNat : (0#32 : BitVec 32).toNat = 0 := rfl
  let cF : WasmCostVec :=
    ((((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { branch := 1 }
  let oF : List WasmObsEvent := [.memStore (WASM_OUT_BASE + 8) 8, .ret, .halt cF]
  have hh : StepsHalt shiftedFrameMod 5
      { mem := mem0, cost := WasmCostVec.zero, frames := [cf0] } [.i64 1#64] m1 cF oF := by
    change StepsHalt shiftedFrameMod 5
      { mem := mem0, cost := WasmCostVec.zero,
        frames := [{ cf0 with labels := [{ lf0 with vals := [], rest := shiftedBody }] }] }
      [.i64 1#64] m1 cF oF
    dsimp only [shiftedBody, oF]
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i64_const
    have hst := @step_i64_store shiftedFrameMod mem0 ((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 })
      cf0 lf0 [] 0#32 42#64 [] (i64MemArg (WASM_OUT_BASE + 8)) [.i64_const 1#64, .return_]
      (by simp only [i64MemArg, h0toNat, Nat.zero_add]; exact hbA)
    simp only [i64MemArg, h0toNat, Nat.zero_add] at hst
    apply StepsHalt.step hst
    apply StepsHalt.step step_i64_const
    exact StepsHalt.halt (step_return_top shiftedFrameMod m1 _ cf0 lf0 [] (.i64 1#64) [] [] rfl)
  have hex : execModuleObs shiftedFrameMod "wrela_entry" (wasmArgsOfIRInput inp) mem0 5 =
      .ok [.i64 1#64] m1 cF oF :=
    execModuleObs_of_stepsHalt hfind hinit hh (Nat.le_refl _)
  obtain ⟨_, hmemEq, _, _⟩ := execModuleObs_ok_unique hrun hex
  rw [hmemEq] at hout
  have hword0 : readWasmWord m1 WASM_OUT_BASE = 0#64 := by
    rw [readWasmWord_write_disjoint mem0 (WASM_OUT_BASE + 8) WASM_OUT_BASE 42#64 hbA
          (by rw [hm0sz]; decide) (Or.inl (by decide))]
    exact hm0zero WASM_OUT_BASE (Nat.le_refl _) (by decide)
  have h0eq : readWasmWord m1 WASM_OUT_BASE = 42#64 := by
    have hhead := congrArg List.head? hout
    simp only [readWasmOutWords, List.range_succ, List.range_zero, List.nil_append,
      List.map_singleton, List.head?_cons, Option.some.injEq, Nat.mul_zero, Nat.add_zero] at hhead
    exact hhead
  rw [hword0] at h0eq
  exact absurd h0eq (by decide)

/-- Unguarded Wasm division module omitting `compileSafeDivU`'s divisor-zero guard! -/
def unguardedDivUMod : WasmModule where
  types   := [wrelaEntryType]
  funcs   := [0]
  memory  := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }
  exports := [{ name := "memory", desc := .mem 0 }, { name := "wrela_entry", desc := .func 0 }]
  codes   := [{
    locals := []
    body   := [.local_get 1, .local_get 2, .i64_div_u, .return_]
  }]

/-- Guarded Wasm division module using `compileSafeDivU` (divisor-zero safe!). -/
def guardedDivUMod : WasmModule where
  types   := [wrelaEntryType]
  funcs   := [0]
  memory  := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }
  exports := [{ name := "memory", desc := .mem 0 }, { name := "wrela_entry", desc := .func 0 }]
  codes   := [{
    locals := []
    body   := compileSafeDivU 1 2 ++ [.return_]
  }]

/-- **Negative Checked Theorem #3 (`neg_wasm_omitted_div_guard`)**:
    Omitting `compileSafeDivU`'s divisor-zero guard causes Wasm to TRAP with `.intDivByZero`
    on `(10#64, 0#64)`, whereas total Wrela semantics yields `evalArith .div 10#64 0#64 = 0#64`
    and `guardedDivUMod` returns `.ok [.i64 0#64]` with ZERO traps! -/
theorem neg_wasm_omitted_div_guard :
    evalArith .div 10#64 0#64 = 0#64 ∧
    (∀ fuel, 12 ≤ fuel →
      ∃ cost obs,
        execModuleObs guardedDivUMod "wrela_entry"
          [.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64] (WasmMem.empty WASM_PAGES) fuel =
          .ok [.i64 0#64] (WasmMem.empty WASM_PAGES) cost obs) ∧
    ¬ (∃ fuel memF cost obs,
        execModuleObs unguardedDivUMod "wrela_entry"
          [.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64] (WasmMem.empty WASM_PAGES) fuel =
          .ok [.i64 0#64] memF cost obs) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro fuel hle
    generalize WasmMem.empty WASM_PAGES = m0
    have hfind : findExportedFunc guardedDivUMod "wrela_entry" = some 0 := rfl
    let cf0 : CallFrame :=
      { locals := #[.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64]
        resultArity := 1
        labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                     rest := compileSafeDivU 1 2 ++ [.return_] }] }
    have hinit : initExecState guardedDivUMod 0
        [.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64] m0 =
        some { mem := m0, cost := WasmCostVec.zero, frames := [cf0] } := by
      unfold initExecState
      simp [guardedDivUMod, funcTypeOf?, wrelaEntryType, Val.typeOf,
        show (ValType.i64 == ValType.i64) = true by decide, cf0]
    have hsafe := compileSafeDivU_no_trap guardedDivUMod cf0
      { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [] }
      [] m0 WasmCostVec.zero [.return_] 1 2 10#64 0#64 rfl rfl
    have hret : StepsHalt guardedDivUMod 1
        { mem := m0, cost := WasmCostVec.zero.add { alu := 10, mulDiv := 1 }
          frames := [{ cf0 with labels := [{ kind := .func, arity := 1, resultArity := 1,
                                             vals := [.i64 0#64], rest := [.return_] }] }] }
        [.i64 0#64] m0 ((WasmCostVec.zero.add { alu := 10, mulDiv := 1 }).add { branch := 1 })
        [.ret, .halt ((WasmCostVec.zero.add { alu := 10, mulDiv := 1 }).add { branch := 1 })] :=
      StepsHalt.halt (step_return_top guardedDivUMod m0 _ cf0
        { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [] } [] (.i64 0#64) [] [] rfl)
    have hhalt := hsafe.transHalt hret
    refine ⟨((WasmCostVec.zero.add { alu := 10, mulDiv := 1 }).add { branch := 1 }),
      [.divRem64 false false 0#64 1#64, .ret,
       .halt ((WasmCostVec.zero.add { alu := 10, mulDiv := 1 }).add { branch := 1 })], ?_⟩
    unfold execModuleObs; rw [hfind]; dsimp only; rw [hinit]; dsimp only
    exact hhalt.runWasmObs_eq hle
  · rintro ⟨fuel, memF, cost, obs, hok⟩
    generalize WasmMem.empty WASM_PAGES = m0 at hok
    have hnoOk : ∀ f, execModuleObs unguardedDivUMod "wrela_entry"
        [.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64] m0 f ≠
        .ok [.i64 0#64] memF cost obs := by
      intro f
      match f with
      | 0 => intro h; cases h
      | 1 => intro h; cases h
      | 2 => intro h; cases h
      | 3 => intro h; cases h
      | k + 4 =>
          let args : List Val := [.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64]
          let cfU : CallFrame :=
            { locals := args.toArray, resultArity := 1
              labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                           rest := [.local_get 1, .local_get 2, .i64_div_u, .return_] }] }
          have hfindU : findExportedFunc unguardedDivUMod "wrela_entry" = some 0 := rfl
          have hinitU : initExecState unguardedDivUMod 0 args m0 =
              some { mem := m0, cost := WasmCostVec.zero, frames := [cfU] } := by
            unfold initExecState
            simp [unguardedDivUMod, funcTypeOf?, wrelaEntryType, Val.typeOf,
              show (ValType.i64 == ValType.i64) = true by decide, cfU, args]
          have hs1 : stepWasmObs unguardedDivUMod
              { mem := m0, cost := WasmCostVec.zero, frames := [cfU] } =
              .cont { mem := m0, cost := WasmCostVec.zero.add { alu := 1 },
                      frames := [{ cfU with labels := [{ kind := .func, arity := 1, resultArity := 1,
                                                         vals := [.i64 10#64],
                                                         rest := [.local_get 2, .i64_div_u, .return_] }] }] } [] := rfl
          have hs2 : stepWasmObs unguardedDivUMod
              { mem := m0, cost := WasmCostVec.zero.add { alu := 1 },
                frames := [{ cfU with labels := [{ kind := .func, arity := 1, resultArity := 1,
                                                   vals := [.i64 10#64],
                                                   rest := [.local_get 2, .i64_div_u, .return_] }] }] } =
              .cont { mem := m0, cost := (WasmCostVec.zero.add { alu := 1 }).add { alu := 1 },
                      frames := [{ cfU with labels := [{ kind := .func, arity := 1, resultArity := 1,
                                                         vals := [.i64 0#64, .i64 10#64],
                                                         rest := [.i64_div_u, .return_] }] }] } [] := rfl
          have hs3 : stepWasmObs unguardedDivUMod
              { mem := m0, cost := (WasmCostVec.zero.add { alu := 1 }).add { alu := 1 },
                frames := [{ cfU with labels := [{ kind := .func, arity := 1, resultArity := 1,
                                                   vals := [.i64 0#64, .i64 10#64],
                                                   rest := [.i64_div_u, .return_] }] }] } =
              .trap .intDivByZero m0
                (((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { mulDiv := 1 })
                [.divRem64 false false 10#64 0#64, .trap .intDivByZero] := rfl
          have htr : execModuleObs unguardedDivUMod "wrela_entry" args m0 (k + 4) =
              .trap .intDivByZero m0
                (((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { mulDiv := 1 })
                [.divRem64 false false 10#64 0#64, .trap .intDivByZero] := by
            unfold execModuleObs
            rw [hfindU]; dsimp only
            rw [hinitU]; dsimp only
            unfold runWasmObs
            rw [show k + 4 = (((k + 1) + 1) + 1) + 1 from rfl,
                runWasmObsAux_cont hs1, runWasmObsAux_cont hs2, runWasmObsAux_trap hs3]
            rfl
          rw [show ([.i64 0#64, .i64 10#64, .i64 0#64, .i64 0#64, .i64 0#64] : List Val) = args from rfl, htr]
          intro h; cases h
    exact hnoOk fuel hok

/-- Secret-branching IR program: reads secret word `inBuf[1]`, branches on `secret != 0`,
    and returns the EXACT SAME public state `[0#64]`, reply `0#64`, and empty effects `[]`
    on both branches — YET leaks the secret bit via its Wasm `.branch` observation trace! -/
noncomputable def leakySecretBranchIR : IRProg where
  name       := "leaky_secret_branch"
  mode       := .machine
  outWords   := 1
  maxEffects := 0
  body := seqL
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .loadWord 7 .inBuf 6         -- loads secret word `st[1]`
    , .storeWord .outBuf 5 5       -- identical public output `outBuf[0] := 0`
    , .ifThenElse 7 .nop .nop      -- SECRET-DEPENDENT BRANCH (unauthorized leak!)
    , .returnOk 5
    ]

theorem leakySecretBranchIR_wf : leakySecretBranchIR.wf := by
  refine ⟨?_, by decide, by decide⟩
  simp [leakySecretBranchIR, seqL, IRStmt.wfSlots, MAX_SLOTS]

/-- **Negative Checked Theorem #4 (`neg_wasm_unauthorized_release`)**:
    A secret-dependent branch violates Wasm-level `DeclassifyingNI` over `WasmObsTrace`
    under `ReleasePolicy.noRelease` EVEN WHEN public pre-state, public post-state,
    public reply, and emitted effects are ALL IDENTICAL! -/
theorem neg_wasm_unauthorized_release :
    let view : PublicView (List U64) Unit U64 Unit EffectRecord U64 Unit (Outcome U64 Unit) EffectRecord :=
      { pubState := fun st => st.getD 0 0#64
        pubIn    := fun _ => ()
        pubOut   := id
        pubEff   := id }
    let pol : ReleasePolicy (List U64) Unit U64 Unit Unit :=
      ReleasePolicy.noRelease (List U64) Unit U64 Unit Unit
    let encodeIn : Unit → U64 × U64 × U64 × U64 := fun _ => (0#64, 0#64, 0#64, 0#64)
    let decodeOut : U64 → U64 → Outcome U64 Unit := fun s r => if s == 1#64 then .ok r else .reject ()
    let c := wasmMachineContract (compileIRToWasm leakySecretBranchIR) 1
      (irWasmCostBound leakySecretBranchIR)
      (fun st => st.length = 2) (fun st => st.length = 2)
      (fun _ _ => True) (fun _ _ => True) encodeIn decodeOut
    ¬ DeclassifyingNI c (wasmObservedRun leakySecretBranchIR encodeIn decodeOut) view pol := by
  intro view pol encodeIn decodeOut c hni
  let s1 : List U64 := [0#64, 1#64]   -- public word = 0, secret word = 1
  let s2 : List U64 := [0#64, 0#64]   -- public word = 0, secret word = 0
  have hpair := hni s1 s2 () () rfl rfl trivial trivial rfl rfl
  let inp1 := IRInput.ofMachine s1 0#64 0#64 0#64 0#64
  let inp2 := IRInput.ofMachine s2 0#64 0#64 0#64 0#64
  have hev1 : evalIRProgObs leakySecretBranchIR inp1 =
      some ({ status := 1#64, reply := 0#64, outWords := [0#64], effects := [] },
            { events := [.memLoad .inBuf 1, .memStore .outBuf 0, .branch true],
              cost := { alu := 2, mem := 2, branch := 2 } }) := by
    decide
  have hev2 : evalIRProgObs leakySecretBranchIR inp2 =
      some ({ status := 1#64, reply := 0#64, outWords := [0#64], effects := [] },
            { events := [.memLoad .inBuf 1, .memStore .outBuf 0, .branch false],
              cost := { alu := 2, mem := 2, branch := 2 } }) := by
    decide
  obtain ⟨f1, m1, c1, w1, hfb1, hrun1, hrs1, hrr1, hre1, hout1, heff1, heffBnd1, _, _, _, hrep1⟩ :=
    compileIRToWasm_simulates_replay leakySecretBranchIR leakySecretBranchIR_wf inp1 (by decide) hev1 1
  obtain ⟨f2, m2, c2, w2, hfb2, hrun2, hrs2, hrr2, hre2, hout2, heff2, heffBnd2, _, _, _, hrep2⟩ :=
    compileIRToWasm_simulates_replay leakySecretBranchIR leakySecretBranchIR_wf inp2 (by decide) hev2 1
  have hx1 := hrun1 (progWasmFuelBound leakySecretBranchIR) hfb1
  have hx2 := hrun2 (progWasmFuelBound leakySecretBranchIR) hfb2
  have hwr1 : wasmObservedRun leakySecretBranchIR encodeIn decodeOut s1 () =
      some ([0#64], .ok 0#64, [], w1) := by
    rw [wasmObservedRun_eq_of_exec leakySecretBranchIR encodeIn decodeOut s1 () hx1, hout1]
    simp [decodeOut, hrs1, hrr1, hre1, readWasmEffects]
  have hwr2 : wasmObservedRun leakySecretBranchIR encodeIn decodeOut s2 () =
      some ([0#64], .ok 0#64, [], w2) := by
    rw [wasmObservedRun_eq_of_exec leakySecretBranchIR encodeIn decodeOut s2 () hx2, hout2]
    simp [decodeOut, hrs2, hrr2, hre2, readWasmEffects]
  have heffEq : pol.EffectiveEq s1 () (.ok 0#64) s2 () (.ok 0#64) :=
    ReleasePolicy.effectiveEq_of_unauth pol (fun h => h) (fun h => h)
  have hwObsEq : w1 = w2 := (hpair.2 _ _ _ _ _ _ _ _ hwr1 hwr2).2.2 heffEq |>.2.2.2
  have hw1Val : w1 = [.memLoad (WASM_IN_BASE + 8) 8, .memStore WASM_OUT_BASE 8, .branch true,
      .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
      .memStore (WASM_RET_BASE + 16) 8, .ret,
      .halt { alu := 24, mem := 5, branch := 2 }] := by
    have hcomp : replayWasmObsOfProg leakySecretBranchIR [.memLoad .inBuf 1, .memStore .outBuf 0, .branch true] =
        some ({ alu := 24, mem := 5, branch := 2 },
              [.memLoad (WASM_IN_BASE + 8) 8, .memStore WASM_OUT_BASE 8, .branch true,
               .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
               .memStore (WASM_RET_BASE + 16) 8, .ret,
               .halt { alu := 24, mem := 5, branch := 2 }]) := by decide
    exact (Prod.mk.inj (Option.some.inj (hrep1.symm.trans hcomp))).2
  have hw2Val : w2 = [.memLoad (WASM_IN_BASE + 8) 8, .memStore WASM_OUT_BASE 8, .branch false,
      .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
      .memStore (WASM_RET_BASE + 16) 8, .ret,
      .halt { alu := 24, mem := 5, branch := 2 }] := by
    have hcomp : replayWasmObsOfProg leakySecretBranchIR [.memLoad .inBuf 1, .memStore .outBuf 0, .branch false] =
        some ({ alu := 24, mem := 5, branch := 2 },
              [.memLoad (WASM_IN_BASE + 8) 8, .memStore WASM_OUT_BASE 8, .branch false,
               .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
               .memStore (WASM_RET_BASE + 16) 8, .ret,
               .halt { alu := 24, mem := 5, branch := 2 }]) := by decide
    exact (Prod.mk.inj (Option.some.inj (hrep2.symm.trans hcomp))).2
  rw [hw1Val, hw2Val] at hwObsEq
  cases hwObsEq

/-! ============================================================================
    10. Canonical Private-ABI (`standardPrivateLayout` + `handle_frame`) Bridge
    ============================================================================ -/

open WrelaTargets.Isa.WasmTarget

/-- Canonical `standardPrivateLayout` region base addresses (`36` pages = `0x240000` bytes).
    Note: `WASM_IN_BASE..WASM_RET_BASE` live strictly inside `scratchRegion [0x212000, 0x240000)`,
    disjoint from ALL public regions AND from `secretRegion [0x20E000, 0x212000)`. -/
def CANON_STATE_BASE  : Nat := 0x001000
def CANON_INPUT_BASE  : Nat := 0x002000
def CANON_OUTPUT_BASE : Nat := 0x104000
def CANON_EFFECT_BASE : Nat := 0x206000
def CANON_SECRET_BASE : Nat := 0x20E000
def CANON_SECRET_LEN  : Nat := 0x004000

/-- Canonical `handle_frame : (i32, i32) -> i32` function type. -/
def handleFrameType : FuncType where
  params  := [.i32, .i32]
  results := [.i32]

/-! ### 10A. Store-Address Memory Preservation & Caller-Frame Lifting -/

private theorem execStore32_mem_getD {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callerFrames : List CallFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : execStore32 mem cost cf lf restLabels callerFrames restInstrs ma w = .cont st' ev)
    (addr : Nat) (hno : ∀ ea width, .memStore ea width ∈ ev → addr < ea ∨ ea + width ≤ addr) :
    st'.mem.bytes.getD addr 0 = mem.bytes.getD addr 0 := by
  unfold execStore32 at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    cases r1 with
    | nil => unfold stepWithTrap at hs; cases hs
    | cons v2 r2 =>
      cases v2 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
      rename_i val a
      dsimp only at hs
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => rw [hst] at hs; unfold stepWithTrap at hs; cases hs
      | ok mem' =>
        simp only [hst, updateTopLabel, StepOutcome.cont.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact storeBytesNat_getD_outside hst (hno _ _ List.mem_cons_self)

private theorem execStore32_ne_halt {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callerFrames : List CallFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {ev : List WasmObsEvent}
    (hs : execStore32 mem cost cf lf restLabels callerFrames restInstrs ma w = .halt vals memF costF ev) : False := by
  unfold execStore32 at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    cases r1 with
    | nil => unfold stepWithTrap at hs; cases hs
    | cons v2 r2 =>
      cases v2 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
      rename_i val a
      dsimp only at hs
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => rw [hst] at hs; unfold stepWithTrap at hs; cases hs
      | ok mem' => rw [hst] at hs; unfold updateTopLabel at hs; cases hs

private theorem execStore32_cont_one_frame {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : execStore32 mem cost cf lf restLabels [] restInstrs ma w = .cont st' ev) :
    ∃ cf', st'.frames = [cf'] := by
  unfold execStore32 at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    cases r1 with
    | nil => unfold stepWithTrap at hs; cases hs
    | cons v2 r2 =>
      cases v2 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
      rename_i val a
      dsimp only at hs
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => rw [hst] at hs; unfold stepWithTrap at hs; cases hs
      | ok mem' => simp only [hst, updateTopLabel, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩

private theorem execStore64_mem_getD {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callerFrames : List CallFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : execStore64 mem cost cf lf restLabels callerFrames restInstrs ma w = .cont st' ev)
    (addr : Nat) (hno : ∀ ea width, .memStore ea width ∈ ev → addr < ea ∨ ea + width ≤ addr) :
    st'.mem.bytes.getD addr 0 = mem.bytes.getD addr 0 := by
  unfold execStore64 at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    cases r1 with
    | nil => unfold stepWithTrap at hs; cases hs
    | cons v2 r2 =>
      cases v2 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
      rename_i val a
      dsimp only at hs
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => rw [hst] at hs; unfold stepWithTrap at hs; cases hs
      | ok mem' =>
        simp only [hst, updateTopLabel, StepOutcome.cont.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact storeBytesNat_getD_outside hst (hno _ _ List.mem_cons_self)

private theorem execStore64_ne_halt {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callerFrames : List CallFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {ev : List WasmObsEvent}
    (hs : execStore64 mem cost cf lf restLabels callerFrames restInstrs ma w = .halt vals memF costF ev) : False := by
  unfold execStore64 at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    cases r1 with
    | nil => unfold stepWithTrap at hs; cases hs
    | cons v2 r2 =>
      cases v2 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
      rename_i val a
      dsimp only at hs
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => rw [hst] at hs; unfold stepWithTrap at hs; cases hs
      | ok mem' => rw [hst] at hs; unfold updateTopLabel at hs; cases hs

private theorem execStore64_cont_one_frame {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : execStore64 mem cost cf lf restLabels [] restInstrs ma w = .cont st' ev) :
    ∃ cf', st'.frames = [cf'] := by
  unfold execStore64 at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    cases r1 with
    | nil => unfold stepWithTrap at hs; cases hs
    | cons v2 r2 =>
      cases v2 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
      rename_i val a
      dsimp only at hs
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => rw [hst] at hs; unfold stepWithTrap at hs; cases hs
      | ok mem' => simp only [hst, updateTopLabel, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩

private theorem execLoad_mem_eq {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callerFrames : List CallFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {conv : Nat → Val} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : execLoad mem cost cf lf restLabels callerFrames restInstrs ma w conv = .cont st' ev) :
    st'.mem = mem := by
  unfold execLoad at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    rename_i a
    dsimp only at hs
    cases hld : mem.loadBytesNat (a.toNat + ma.offset) w with
    | error tk => rw [hld] at hs; unfold stepWithTrap at hs; cases hs
    | ok raw => simp only [hld, updateTopLabel, StepOutcome.cont.injEq] at hs; exact hs.1 ▸ rfl

private theorem execLoad_ne_halt {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {callerFrames : List CallFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {conv : Nat → Val} {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {ev : List WasmObsEvent}
    (hs : execLoad mem cost cf lf restLabels callerFrames restInstrs ma w conv = .halt vals memF costF ev) : False := by
  unfold execLoad at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    rename_i a
    dsimp only at hs
    cases hld : mem.loadBytesNat (a.toNat + ma.offset) w with
    | error tk => rw [hld] at hs; unfold stepWithTrap at hs; cases hs
    | ok raw => rw [hld] at hs; unfold updateTopLabel at hs; cases hs

private theorem execLoad_cont_one_frame {mem : WasmMem} {cost : WasmCostVec} {cf : CallFrame}
    {lf : LabelFrame} {restLabels : List LabelFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {conv : Nat → Val} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : execLoad mem cost cf lf restLabels [] restInstrs ma w conv = .cont st' ev) :
    ∃ cf', st'.frames = [cf'] := by
  unfold execLoad at hs
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs
    cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
    rename_i a
    dsimp only at hs
    cases hld : mem.loadBytesNat (a.toNat + ma.offset) w with
    | error tk => rw [hld] at hs; unfold stepWithTrap at hs; cases hs
    | ok raw => simp only [hld, updateTopLabel, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩

private theorem finishCallFrame_mem_cont {mem : WasmMem} {cost : WasmCostVec}
    {carry : List Val} {callerFrames : List CallFrame} {preObs ev : List WasmObsEvent}
    {st' : ExecState}
    (hs : finishCallFrame mem cost carry callerFrames preObs = .cont st' ev) :
    st'.mem = mem := by
  unfold finishCallFrame at hs
  cases callerFrames with
  | nil => cases hs
  | cons c cs =>
    cases hcl : c.labels with
    | nil => simp [hcl] at hs
    | cons cl cls => simp [hcl] at hs; rw [← hs.1]

private theorem finishCallFrame_mem_halt {mem : WasmMem} {cost : WasmCostVec}
    {carry : List Val} {callerFrames : List CallFrame} {preObs ev : List WasmObsEvent}
    {vals : List Val} {memF : WasmMem} {costF : WasmCostVec}
    (hs : finishCallFrame mem cost carry callerFrames preObs = .halt vals memF costF ev) :
    memF = mem := by
  unfold finishCallFrame at hs
  cases callerFrames with
  | nil => cases hs; rfl
  | cons c cs =>
    cases hcl : c.labels with
    | nil => simp [hcl] at hs
    | cons cl cls => simp [hcl] at hs

private theorem execBranch_mem_cont {l : Nat} {curVals : List Val} {labels : List LabelFrame}
    {cf : CallFrame} {callerFrames : List CallFrame} {mem : WasmMem} {cost : WasmCostVec}
    {preObs ev : List WasmObsEvent} {st' : ExecState}
    (hs : execBranch l curVals labels cf callerFrames mem cost preObs = .cont st' ev) :
    st'.mem = mem := by
  unfold execBranch at hs
  cases hget : labels[l]? with
  | none => simp [hget] at hs
  | some target =>
    simp only [hget] at hs
    by_cases hlt : curVals.length < target.arity
    · simp [hlt] at hs
    · simp only [hlt, ↓reduceIte] at hs
      cases hk : target.kind with
      | loop _ => simp only [hk, StepOutcome.cont.injEq] at hs; rw [← hs.1]
      | block | if_ =>
        simp only [hk] at hs
        cases hdrop : labels.drop (l + 1) with
        | nil => simp only [hdrop] at hs; exact finishCallFrame_mem_cont hs
        | cons _ _ => simp only [hdrop, StepOutcome.cont.injEq] at hs; rw [← hs.1]
      | func => simp only [hk] at hs; exact finishCallFrame_mem_cont hs

private theorem execBranch_mem_halt {l : Nat} {curVals : List Val} {labels : List LabelFrame}
    {cf : CallFrame} {callerFrames : List CallFrame} {mem : WasmMem} {cost : WasmCostVec}
    {preObs ev : List WasmObsEvent} {vals : List Val} {memF : WasmMem} {costF : WasmCostVec}
    (hs : execBranch l curVals labels cf callerFrames mem cost preObs = .halt vals memF costF ev) :
    memF = mem := by
  unfold execBranch at hs
  cases hget : labels[l]? with
  | none => simp [hget] at hs
  | some target =>
    simp only [hget] at hs
    by_cases hlt : curVals.length < target.arity
    · simp [hlt] at hs
    · simp only [hlt, ↓reduceIte] at hs
      cases hk : target.kind with
      | loop _ => simp [hk] at hs
      | block | if_ =>
        simp only [hk] at hs
        cases hdrop : labels.drop (l + 1) with
        | nil => simp only [hdrop] at hs; exact finishCallFrame_mem_halt hs
        | cons _ _ => simp [hdrop] at hs
      | func => simp only [hk] at hs; exact finishCallFrame_mem_halt hs

private theorem stepWasmObs_mem_unchanged_of_obs {m : WasmModule} {st st' : ExecState}
    {ev : List WasmObsEvent}
    (hs : stepWasmObs m st = .cont st' ev) (addr : Nat)
    (hno : ∀ ea w, .memStore ea w ∈ ev → addr < ea ∨ ea + w ≤ addr) :
    st'.mem.bytes.getD addr 0 = st.mem.bytes.getD addr 0 := by
  unfold stepWasmObs at hs
  cases hf : st.frames with
  | nil => simp [hf, stepWithTrap] at hs
  | cons cf callerFrames =>
    simp only [hf] at hs
    cases hl : cf.labels with
    | nil => simp [hl, stepWithTrap] at hs
    | cons lf restLabels =>
      simp only [hl] at hs
      cases hr : lf.rest with
      | nil =>
        simp only [hr] at hs
        split at hs
        · simp [stepWithTrap] at hs
        · cases restLabels with
          | nil => rw [finishCallFrame_mem_cont hs]
          | cons _ _ => cases hs; rfl
      | cons ins restInstrs =>
        simp only [hr] at hs
        cases ins with
        | i32_store ma => exact execStore32_mem_getD hs addr hno
        | i64_store ma => exact execStore64_mem_getD hs addr hno
        | i32_store8 ma => exact execStore32_mem_getD hs addr hno
        | i32_store16 ma => exact execStore32_mem_getD hs addr hno
        | i64_store8 ma => exact execStore64_mem_getD hs addr hno
        | i64_store16 ma => exact execStore64_mem_getD hs addr hno
        | i64_store32 ma => exact execStore64_mem_getD hs addr hno
        | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
        | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
          rw [execLoad_mem_eq hs]
        | br _ => rw [execBranch_mem_cont hs]
        | br_if _ =>
          dsimp only at hs
          split at hs
          · split at hs
            · rw [execBranch_mem_cont hs]
            · simp [updateTopLabel] at hs; rw [← hs.1]
          · simp [stepWithTrap] at hs
        | return_ =>
          dsimp only at hs
          split at hs
          · simp [stepWithTrap] at hs
          · rw [finishCallFrame_mem_cont hs]
        | _ =>
          all_goals
            simp only [updateTopLabel, stepWithTrap] at hs
            repeat (first | split at hs | cases hs | rfl)

private theorem stepWasmObs_halt_mem_eq {m : WasmModule} {st : ExecState}
    {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {ev : List WasmObsEvent}
    (hs : stepWasmObs m st = .halt vals memF costF ev) :
    memF = st.mem := by
  unfold stepWasmObs at hs
  cases hf : st.frames with
  | nil => simp [hf, stepWithTrap] at hs
  | cons cf callerFrames =>
    simp only [hf] at hs
    cases hl : cf.labels with
    | nil => simp [hl, stepWithTrap] at hs
    | cons lf restLabels =>
      simp only [hl] at hs
      cases hr : lf.rest with
      | nil =>
        simp only [hr] at hs
        split at hs
        · simp [stepWithTrap] at hs
        · cases restLabels with
          | nil => exact finishCallFrame_mem_halt hs
          | cons _ _ => cases hs
      | cons ins restInstrs =>
        simp only [hr] at hs
        cases ins with
        | br _ => exact execBranch_mem_halt hs
        | br_if _ =>
          dsimp only at hs
          split at hs
          · split at hs
            · exact execBranch_mem_halt hs
            · simp [updateTopLabel] at hs
          · simp [stepWithTrap] at hs
        | return_ =>
          dsimp only at hs
          split at hs
          · simp [stepWithTrap] at hs
          · exact finishCallFrame_mem_halt hs
        | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
        | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
          exact (execLoad_ne_halt hs).elim
        | i32_store _ | i32_store8 _ | i32_store16 _ =>
          exact (execStore32_ne_halt hs).elim
        | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
          exact (execStore64_ne_halt hs).elim
        | _ =>
          all_goals
            dsimp only at hs
            try simp only [updateTopLabel, stepWithTrap] at hs
            repeat (first | split at hs | cases hs)

private theorem stepsHalt_mem_unchanged_of_obs {m : WasmModule} {n : Nat} {st : ExecState}
    {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {obs : List WasmObsEvent}
    (hh : StepsHalt m n st vals memF costF obs) (addr : Nat)
    (hno : ∀ ea w, .memStore ea w ∈ obs → addr < ea ∨ ea + w ≤ addr) :
    memF.bytes.getD addr 0 = st.mem.bytes.getD addr 0 := by
  induction hh with
  | halt hs => rw [stepWasmObs_halt_mem_eq hs]
  | step hs _ ih =>
    have h1 := stepWasmObs_mem_unchanged_of_obs hs addr
      (fun ea w hm => hno ea w (List.mem_append_left _ hm))
    have h2 := ih (fun ea w hm => hno ea w (List.mem_append_right _ hm))
    exact h2.trans h1

/-- Every `.memStore ea w` emitted by `replayWasmObsOfStmt` writes at `ea ≥ WASM_OUT_BASE`,
    and NO `.call _` event is ever emitted by `replayWasmObsOfStmt`. -/
private theorem replayWasmObsOfStmt_obs_bounds (mode : IRMode) :
    ∀ (stmt : IRStmt) (effN : Nat) (cost : WasmCostVec) (evs : List IRObsEvent)
      (didHalt : Bool) (effN' : Nat) (cost' : WasmCostVec) (wEvts : List WasmObsEvent)
      (rest : List IRObsEvent),
      replayWasmObsOfStmt mode stmt effN cost evs = some (didHalt, effN', cost', wEvts, rest) →
      (∀ ea w, .memStore ea w ∈ wEvts → WASM_OUT_BASE ≤ ea) ∧
      (∀ fidx, .call fidx ∉ wEvts) := by
  intro stmt
  induction stmt with
  | nop =>
    intro _ _ _ _ _ _ _ _ h
    simp only [replayWasmObsOfStmt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl, _⟩ := h
    exact ⟨fun _ _ hm => (by cases hm), fun _ hm => (by cases hm)⟩
  | seq s1 s2 ih1 ih2 =>
    intro effN cost evs didHalt effN' cost' wEvts rest h
    unfold replayWasmObsOfStmt at h
    cases h1 : replayWasmObsOfStmt mode s1 effN cost evs with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨hflag, e1, c1, w1, r1⟩
      have b1 := ih1 effN cost evs hflag e1 c1 w1 r1 h1
      cases hflag with
      | true =>
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, _, rfl, _⟩ := h; exact b1
      | false =>
        simp only [h1] at h
        cases h2 : replayWasmObsOfStmt mode s2 e1 c1 r1 with
        | none => simp [h2] at h
        | some r2 =>
          rcases r2 with ⟨h2f, e2, c2, w2, r2⟩
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl, _⟩ := h
          have b2 := ih2 e1 c1 r1 h2f e2 c2 w2 r2 h2
          exact ⟨fun ea w hm => (List.mem_append.mp hm).elim (b1.1 ea w) (b2.1 ea w),
                 fun f hm => (List.mem_append.mp hm).elim (b1.2 f) (b2.2 f)⟩
  | assignConst _ _ | assignMov _ _ | select _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ h
    simp only [replayWasmObsOfStmt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl, _⟩ := h
    exact ⟨fun _ _ hm => (by cases hm), fun _ hm => (by cases hm)⟩
  | assignBinOp _ op _ _ =>
    intro _ _ evs _ _ _ _ _ h
    cases op with
    | divu =>
      unfold replayWasmObsOfStmt at h
      cases evs with
      | nil => cases h
      | cons hd tl =>
        cases hd with
        | divRem isRem _ _ =>
          cases isRem with
          | true => cases h
          | false =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl, _⟩ := h
            exact ⟨fun _ _ hm => (by simp at hm), fun _ hm => (by simp at hm)⟩
        | _ => cases h
    | remu =>
      unfold replayWasmObsOfStmt at h
      cases evs with
      | nil => cases h
      | cons hd tl =>
        cases hd with
        | divRem isRem _ _ =>
          cases isRem with
          | false => cases h
          | true =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl, _⟩ := h
            exact ⟨fun _ _ hm => (by simp at hm), fun _ hm => (by simp at hm)⟩
        | _ => cases h
    | _ =>
      all_goals
        unfold replayWasmObsOfStmt at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl, _⟩ := h
        exact ⟨fun _ _ hm => (by cases hm), fun _ hm => (by cases hm)⟩
  | loadWord _ _ _ =>
    intro _ _ _ _ _ _ _ _ h; unfold replayWasmObsOfStmt at h
    split at h <;> cases h
    exact ⟨fun _ _ hm => (by simp at hm), fun _ hm => (by simp at hm)⟩
  | storeWord _ _ _ =>
    intro _ _ _ _ _ _ _ _ h; unfold replayWasmObsOfStmt at h
    split at h <;> cases h
    refine ⟨fun ea w hm => ?_, fun _ hm => (by simp at hm)⟩
    simp only [List.mem_singleton, WasmObsEvent.memStore.injEq] at hm
    obtain ⟨rfl, _⟩ := hm
    unfold wasmWriteBufBase
    split <;> (simp only [WASM_OUT_BASE, WASM_SCRATCH_BASE]; omega)
  | emitEffect _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ h; unfold replayWasmObsOfStmt at h
    split at h <;> cases h
    refine ⟨fun ea w hm => ?_, fun _ hm => (by simp at hm)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h2 | h3 | h4
    · cases h1; unfold WASM_OUT_BASE WASM_EFFECT_BASE; omega
    · cases h2; unfold WASM_OUT_BASE WASM_EFFECT_BASE; omega
    · cases h3; unfold WASM_OUT_BASE WASM_EFFECT_BASE; omega
    · cases h4; unfold WASM_OUT_BASE WASM_EFFECT_BASE; omega
  | ifThenElse _ t e iht ihe =>
    intro effN cost evs didHalt effN' cost' wEvts rest h
    unfold replayWasmObsOfStmt at h
    cases evs with
    | nil => cases h
    | cons hd tl =>
      cases hd with
      | branch b =>
        cases b with
        | true =>
          cases ht : replayWasmObsOfStmt mode t effN (cost.add { alu := 3, branch := 1 }) tl with
          | none => simp [ht] at h
          | some rt =>
            rcases rt with ⟨hf, e1, c1, w1, r1⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl, _⟩ := h
            have bt := iht _ _ _ _ _ _ _ _ ht
            exact ⟨fun ea w hm => by simp at hm; exact bt.1 ea w hm,
                   fun f hm => by simp at hm; exact bt.2 f hm⟩
        | false =>
          cases he : replayWasmObsOfStmt mode e effN (cost.add { alu := 3, branch := 1 }) tl with
          | none => simp [he] at h
          | some re =>
            rcases re with ⟨hf, e1, c1, w1, r1⟩
            simp only [he, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl, _⟩ := h
            have be := ihe _ _ _ _ _ _ _ _ he
            exact ⟨fun ea w hm => by simp at hm; exact be.1 ea w hm,
                   fun f hm => by simp at hm; exact be.2 f hm⟩
      | _ => cases h
  | whileLoop bound _ body ihb =>
    intro effN cost evs didHalt effN' cost' wEvts rest h
    have hgo : ∀ f eN c ev dh eN' c' (we : List WasmObsEvent) r,
        replayWasmObsOfStmt.replayWhile (replayWasmObsOfStmt mode body) f eN c ev = some (dh, eN', c', we, r) →
        (∀ ea w, WasmObsEvent.memStore ea w ∈ we → WASM_OUT_BASE ≤ ea) ∧
        (∀ fidx, WasmObsEvent.call fidx ∉ we) := by
      intro f; induction f with
      | zero =>
        intro eN c ev dh eN' c' we r hw
        unfold replayWasmObsOfStmt.replayWhile at hw
        cases ev with
        | nil => cases hw
        | cons hd tl =>
          cases hd with
          | branch b =>
            cases b with
            | true => cases hw
            | false =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨_, _, _, rfl, _⟩ := hw
              exact ⟨fun _ _ hm => by simp at hm, fun _ hm => by simp at hm⟩
          | _ => cases hw
      | succ f ihf =>
        intro eN c ev dh eN' c' we r hw
        unfold replayWasmObsOfStmt.replayWhile at hw
        cases ev with
        | nil => cases hw
        | cons hd tl =>
          cases hd with
          | branch b =>
            cases b with
            | false =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨_, _, _, rfl, _⟩ := hw
              exact ⟨fun _ _ hm => by simp at hm, fun _ hm => by simp at hm⟩
            | true =>
              cases hb : replayWasmObsOfStmt mode body eN (c.add { alu := 3, branch := 1 }) tl with
              | none => simp [hb] at hw
              | some rb =>
                rcases rb with ⟨hbf, e1, c1, w1, r1⟩
                have bb := ihb _ _ _ _ _ _ _ _ hb
                cases hbf with
                | true =>
                  simp only [hb, Option.some.injEq, Prod.mk.injEq] at hw
                  obtain ⟨_, _, _, rfl, _⟩ := hw
                  exact ⟨fun ea w hm => by simp at hm; exact bb.1 ea w hm,
                         fun fidx hm => by simp at hm; exact bb.2 fidx hm⟩
                | false =>
                  simp only [hb] at hw
                  cases hrec : replayWasmObsOfStmt.replayWhile (replayWasmObsOfStmt mode body) f e1 (c1.add { branch := 1 }) r1 with
                  | none => simp [hrec] at hw
                  | some rr =>
                    rcases rr with ⟨hrf, e2, c2, w2, r2⟩
                    simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hw
                    obtain ⟨_, _, _, rfl, _⟩ := hw
                    have br := ihf _ _ _ _ _ _ _ _ hrec
                    refine ⟨fun ea w hm => ?_, fun fidx hm => ?_⟩
                    · simp only [List.mem_append, List.mem_singleton] at hm
                      rcases hm with ((h0 | h1) | h2) | h3
                      · cases h0
                      · exact bb.1 ea w h1
                      · cases h2
                      · exact br.1 ea w h3
                    · simp only [List.mem_append, List.mem_singleton] at hm
                      rcases hm with ((h0 | h1) | h2) | h3
                      · cases h0
                      · exact bb.2 fidx h1
                      · cases h2
                      · exact br.2 fidx h3
          | _ => cases hw
    unfold replayWasmObsOfStmt at h
    exact hgo bound effN (cost.add { branch := 1 }) evs didHalt effN' cost' wEvts rest h
  | returnOk _ | returnReject _ =>
    intro _ _ _ _ _ _ _ _ h
    unfold replayWasmObsOfStmt at h
    cases h
    refine ⟨fun ea w hm => ?_, fun _ hm => by simp at hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h2 | h3 | h4 | h5
    · cases h1; unfold WASM_OUT_BASE WASM_RET_BASE; omega
    · cases h2; unfold WASM_OUT_BASE WASM_RET_BASE; omega
    · cases h3; unfold WASM_OUT_BASE WASM_RET_BASE; omega
    · cases h4
    · cases h5

private theorem updateTopLabel_cont_lift {cf cf' : CallFrame} {restLabels : List LabelFrame}
    {lf' : LabelFrame} {mem mem' : WasmMem} {cost cost' : WasmCostVec} {obs ev : List WasmObsEvent}
    (hs : updateTopLabel cf restLabels lf' [] mem cost obs =
      .cont { mem := mem', cost := cost', frames := [cf'] } ev)
    (callerFrames : List CallFrame) :
    updateTopLabel cf restLabels lf' callerFrames mem cost obs =
      .cont { mem := mem', cost := cost', frames := cf' :: callerFrames } ev := by
  unfold updateTopLabel at hs ⊢
  simp only [StepOutcome.cont.injEq, ExecState.mk.injEq, List.cons.injEq, and_true] at hs ⊢
  exact hs

private theorem execLoad_cont_lift {mem mem' : WasmMem} {cost cost' : WasmCostVec}
    {cf cf' : CallFrame} {lf : LabelFrame} {restLabels : List LabelFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {conv : Nat → Val} {ev : List WasmObsEvent}
    (hs : execLoad mem cost cf lf restLabels [] restInstrs ma w conv =
      .cont { mem := mem', cost := cost', frames := [cf'] } ev)
    (callerFrames : List CallFrame) :
    execLoad mem cost cf lf restLabels callerFrames restInstrs ma w conv =
      .cont { mem := mem', cost := cost', frames := cf' :: callerFrames } ev := by
  unfold execLoad at hs ⊢
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs ⊢
    cases v1 <;> first | simp [stepWithTrap] at hs | skip
    rename_i a
    cases hld : mem.loadBytesNat (a.toNat + ma.offset) w with
    | error tk => simp [hld] at hs
    | ok raw =>
      simp only [hld] at hs ⊢
      exact updateTopLabel_cont_lift hs callerFrames

private theorem execStore32_cont_lift {mem mem' : WasmMem} {cost cost' : WasmCostVec}
    {cf cf' : CallFrame} {lf : LabelFrame} {restLabels : List LabelFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {ev : List WasmObsEvent}
    (hs : execStore32 mem cost cf lf restLabels [] restInstrs ma w =
      .cont { mem := mem', cost := cost', frames := [cf'] } ev)
    (callerFrames : List CallFrame) :
    execStore32 mem cost cf lf restLabels callerFrames restInstrs ma w =
      .cont { mem := mem', cost := cost', frames := cf' :: callerFrames } ev := by
  unfold execStore32 at hs ⊢
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs ⊢
    cases v1 <;> first | simp [stepWithTrap] at hs | skip
    cases r1 with
    | nil => simp at hs
    | cons v2 r2 =>
      cases v2 <;> first | simp at hs | skip
      rename_i val a
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => simp [hst] at hs
      | ok m' =>
        simp only [hst] at hs ⊢
        exact updateTopLabel_cont_lift hs callerFrames

private theorem execStore64_cont_lift {mem mem' : WasmMem} {cost cost' : WasmCostVec}
    {cf cf' : CallFrame} {lf : LabelFrame} {restLabels : List LabelFrame} {restInstrs : List Instr}
    {ma : MemArg} {w : Nat} {ev : List WasmObsEvent}
    (hs : execStore64 mem cost cf lf restLabels [] restInstrs ma w =
      .cont { mem := mem', cost := cost', frames := [cf'] } ev)
    (callerFrames : List CallFrame) :
    execStore64 mem cost cf lf restLabels callerFrames restInstrs ma w =
      .cont { mem := mem', cost := cost', frames := cf' :: callerFrames } ev := by
  unfold execStore64 at hs ⊢
  cases hvals : lf.vals with
  | nil => simp [hvals, stepWithTrap] at hs
  | cons v1 r1 =>
    simp only [hvals] at hs ⊢
    cases v1 <;> first | simp [stepWithTrap] at hs | skip
    cases r1 with
    | nil => simp at hs
    | cons v2 r2 =>
      cases v2 <;> first | simp at hs | skip
      rename_i val a
      cases hst : mem.storeBytesNat (a.toNat + ma.offset) w val.toNat with
      | error tk => simp [hst] at hs
      | ok m' =>
        simp only [hst] at hs ⊢
        exact updateTopLabel_cont_lift hs callerFrames

private theorem execBranch_cont_lift {l : Nat} {curVals : List Val} {labels : List LabelFrame}
    {cf cf' : CallFrame} {mem mem' : WasmMem} {cost cost' : WasmCostVec}
    {preObs ev : List WasmObsEvent}
    (hs : execBranch l curVals labels cf [] mem cost preObs =
      .cont { mem := mem', cost := cost', frames := [cf'] } ev)
    (callerFrames : List CallFrame) :
    execBranch l curVals labels cf callerFrames mem cost preObs =
      .cont { mem := mem', cost := cost', frames := cf' :: callerFrames } ev := by
  unfold execBranch at hs ⊢
  cases hget : labels[l]? with
  | none => simp [hget] at hs
  | some target =>
    simp only [hget] at hs ⊢
    by_cases hlt : curVals.length < target.arity
    · simp [hlt] at hs
    · simp only [hlt, ↓reduceIte] at hs ⊢
      cases hk : target.kind with
      | loop body =>
        simp only [hk, StepOutcome.cont.injEq, ExecState.mk.injEq, List.cons.injEq, and_true] at hs ⊢
        exact hs
      | block | if_ =>
        simp only [hk] at hs ⊢
        cases hdrop : labels.drop (l + 1) with
        | nil => simp [hdrop, finishCallFrame] at hs
        | cons parent rest =>
          simp only [hdrop, StepOutcome.cont.injEq, ExecState.mk.injEq, List.cons.injEq, and_true] at hs ⊢
          exact hs
      | func => simp [hk, finishCallFrame] at hs

private theorem execBranch_halt_lift {l : Nat} {curVals : List Val} {labels : List LabelFrame}
    {cf : CallFrame} {mem memF : WasmMem} {cost costF : WasmCostVec}
    {vals : List Val} {preObs ev : List WasmObsEvent}
    (hs : execBranch l curVals labels cf [] mem cost preObs = .halt vals memF costF ev)
    (caller : CallFrame) (cl : LabelFrame) (restCl : List LabelFrame)
    (hcl : caller.labels = cl :: restCl) (outer : List CallFrame) :
    ∃ ev', execBranch l curVals labels cf (caller :: outer) mem cost preObs =
      .cont { mem := memF, cost := costF,
              frames := { caller with labels := { cl with vals := vals.reverse ++ cl.vals } :: restCl } :: outer } ev' := by
  unfold execBranch at hs ⊢
  cases hget : labels[l]? with
  | none => simp [hget] at hs
  | some target =>
    simp only [hget] at hs ⊢
    by_cases hlt : curVals.length < target.arity
    · simp [hlt] at hs
    · simp only [hlt, ↓reduceIte] at hs ⊢
      cases hk : target.kind with
      | loop body => simp [hk] at hs
      | block | if_ =>
        simp only [hk] at hs ⊢
        cases hdrop : labels.drop (l + 1) with
        | nil =>
          simp only [hdrop, finishCallFrame, StepOutcome.halt.injEq] at hs ⊢
          obtain ⟨rfl, rfl, rfl, _⟩ := hs
          exact ⟨preObs ++ [.br l, .ret], by simp [hcl, List.reverse_reverse]⟩
        | cons parent rest => simp [hdrop] at hs
      | func =>
        simp only [hk, finishCallFrame, StepOutcome.halt.injEq] at hs ⊢
        obtain ⟨rfl, rfl, rfl, _⟩ := hs
        exact ⟨preObs ++ [.br l, .ret], by simp [hcl, List.reverse_reverse]⟩

/-- Lifting a single non-`.call` `cont` step from a 1-frame stack `[cf]` onto `cf :: callerFrames`. -/
private theorem stepWasmObs_cont_lift_caller {m : WasmModule} {mem mem' : WasmMem}
    {cost cost' : WasmCostVec} {cf cf' : CallFrame} {ev : List WasmObsEvent}
    (hs : stepWasmObs m { mem := mem, cost := cost, frames := [cf] } =
      .cont { mem := mem', cost := cost', frames := [cf'] } ev)
    (callerFrames : List CallFrame) :
    stepWasmObs m { mem := mem, cost := cost, frames := cf :: callerFrames } =
      .cont { mem := mem', cost := cost', frames := cf' :: callerFrames } ev := by
  unfold stepWasmObs at hs ⊢
  cases hl : cf.labels with
  | nil => simp [hl, stepWithTrap] at hs
  | cons lf restLabels =>
    simp only [hl] at hs ⊢
    cases hr : lf.rest with
    | nil =>
      simp only [hr] at hs ⊢
      by_cases hlt : lf.vals.length < lf.resultArity
      · simp [hlt, stepWithTrap] at hs
      · simp only [hlt, ↓reduceIte] at hs ⊢
        cases restLabels with
        | nil => simp [finishCallFrame] at hs
        | cons parent moreLabels =>
          simp only [StepOutcome.cont.injEq, ExecState.mk.injEq, List.cons.injEq, and_true] at hs ⊢
          exact hs
    | cons ins restInstrs =>
      simp only [hr] at hs ⊢
      cases ins with
      | unreachable =>
        unfold stepWithTrap at hs; cases hs
      | call fidx =>
        dsimp only at hs
        by_cases hd : ([cf] : List CallFrame).length ≥ MAX_CALL_DEPTH
        · simp only [hd, ↓reduceIte] at hs; unfold stepWithTrap at hs; cases hs
        · simp only [hd, ↓reduceIte] at hs
          cases ht : funcTypeOf? m fidx with
          | none => rw [ht] at hs; unfold stepWithTrap at hs; cases hs
          | some fty =>
            simp only [ht] at hs
            cases hc : m.codes[fidx]? with
            | none => rw [hc] at hs; unfold stepWithTrap at hs; cases hs
            | some fb =>
              simp only [hc] at hs
              by_cases hargs : lf.vals.length < fty.params.length
              · simp only [hargs, ↓reduceIte] at hs; unfold stepWithTrap at hs; cases hs
              · simp [hargs] at hs
      | br l => exact execBranch_cont_lift hs callerFrames
      | br_if l =>
        dsimp only at hs ⊢
        cases hv : lf.vals with
        | nil => simp [hv, stepWithTrap] at hs
        | cons v1 vs =>
          simp only [hv] at hs ⊢
          cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
          rename_i c
          by_cases hc : c = 0#32
          · subst hc
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            exact updateTopLabel_cont_lift hs callerFrames
          · have hne : (c != 0#32) = true := bne_iff_ne.mpr hc
            simp only [hne, ↓reduceIte] at hs ⊢
            exact execBranch_cont_lift hs callerFrames
      | return_ =>
        dsimp only at hs
        by_cases hlt : lf.vals.length < cf.resultArity
        · simp [hlt, stepWithTrap] at hs
        · simp [hlt, finishCallFrame] at hs
      | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
      | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
        exact execLoad_cont_lift hs callerFrames
      | i32_store _ | i32_store8 _ | i32_store16 _ =>
        exact execStore32_cont_lift hs callerFrames
      | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
        exact execStore64_cont_lift hs callerFrames
      | _ =>
        all_goals
          dsimp only at hs ⊢
          try simp only [updateTopLabel, stepWithTrap] at hs ⊢
          repeat (first
            | rfl
            | (cases hs; rfl)
            | (split at hs <;> simp_all [StepOutcome.cont.injEq, ExecState.mk.injEq]))

/-- Lifting a 1-frame `halt` step `[cf]` to a return into `caller :: outer`. -/
private theorem stepWasmObs_halt_lift_caller {m : WasmModule} {mem memF : WasmMem}
    {cost costF : WasmCostVec} {cf : CallFrame} {vals : List Val} {ev : List WasmObsEvent}
    (hs : stepWasmObs m { mem := mem, cost := cost, frames := [cf] } = .halt vals memF costF ev)
    (caller : CallFrame) (cl : LabelFrame) (restCl : List LabelFrame)
    (hcl : caller.labels = cl :: restCl) (outer : List CallFrame) :
    ∃ ev',
      stepWasmObs m { mem := mem, cost := cost, frames := cf :: caller :: outer } =
        .cont { mem := memF, cost := costF,
                frames := { caller with labels := { cl with vals := vals.reverse ++ cl.vals } :: restCl } :: outer } ev' := by
  have hfin : ∀ (carry : List Val) (c' : WasmCostVec) (pre : List WasmObsEvent),
      finishCallFrame mem c' carry [] pre = .halt vals memF costF ev →
      ∃ ev', finishCallFrame mem c' carry (caller :: outer) pre =
        .cont { mem := memF, cost := costF,
                frames := { caller with labels := { cl with vals := vals.reverse ++ cl.vals } :: restCl } :: outer } ev' := by
    intro carry c' pre hf
    simp only [finishCallFrame, StepOutcome.halt.injEq] at hf
    obtain ⟨rfl, rfl, rfl, _⟩ := hf
    refine ⟨pre ++ [.ret], ?_⟩
    simp [finishCallFrame, hcl]
  unfold stepWasmObs at hs ⊢
  cases hl : cf.labels with
  | nil => simp [hl, stepWithTrap] at hs
  | cons lf restLabels =>
    simp only [hl] at hs ⊢
    cases hr : lf.rest with
    | nil =>
      simp only [hr] at hs ⊢
      by_cases hlt : lf.vals.length < lf.resultArity
      · simp [hlt, stepWithTrap] at hs
      · simp only [hlt, ↓reduceIte] at hs ⊢
        cases restLabels with
        | nil => exact hfin _ _ _ hs
        | cons _ _ => cases hs
    | cons ins restInstrs =>
      simp only [hr] at hs ⊢
      cases ins with
      | br l => exact execBranch_halt_lift hs caller cl restCl hcl outer
      | br_if l =>
        dsimp only at hs ⊢
        cases hv : lf.vals with
        | nil => simp [hv, stepWithTrap] at hs
        | cons v1 vs =>
          simp only [hv] at hs ⊢
          cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
          rename_i c
          by_cases hc : c = 0#32
          · subst hc
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs
            unfold updateTopLabel at hs; cases hs
          · have hne : (c != 0#32) = true := bne_iff_ne.mpr hc
            simp only [hne, ↓reduceIte] at hs ⊢
            exact execBranch_halt_lift hs caller cl restCl hcl outer
      | return_ =>
        dsimp only at hs ⊢
        by_cases hlt : lf.vals.length < cf.resultArity
        · simp [hlt, stepWithTrap] at hs
        · simp only [hlt, ↓reduceIte] at hs ⊢
          exact hfin _ _ _ hs
      | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
      | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
        exact (execLoad_ne_halt hs).elim
      | i32_store _ | i32_store8 _ | i32_store16 _ =>
        exact (execStore32_ne_halt hs).elim
      | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
        exact (execStore64_ne_halt hs).elim
      | _ =>
        all_goals
          dsimp only at hs
          try simp only [updateTopLabel, stepWithTrap] at hs
          repeat (first | split at hs | cases hs)

/-- Helper: a non-`.call` `stepWasmObs` starting with 1 frame keeps 1 frame. -/
private theorem stepWasmObs_cont_preserves_one_frame {m : WasmModule} {mem : WasmMem}
    {cost : WasmCostVec} {cf : CallFrame} {st' : ExecState} {ev : List WasmObsEvent}
    (hs : stepWasmObs m { mem := mem, cost := cost, frames := [cf] } = .cont st' ev)
    (hnocall : ∀ fidx, .call fidx ∉ ev) :
    ∃ cf', st'.frames = [cf'] := by
  unfold stepWasmObs at hs
  cases hl : cf.labels with
  | nil => simp [hl, stepWithTrap] at hs
  | cons lf restLabels =>
    simp only [hl] at hs
    cases hr : lf.rest with
    | nil =>
      simp only [hr] at hs
      by_cases hlt : lf.vals.length < lf.resultArity
      · simp [hlt, stepWithTrap] at hs
      · simp only [hlt, ↓reduceIte] at hs
        cases restLabels with
        | nil => simp [finishCallFrame] at hs
        | cons _ _ => cases hs; exact ⟨_, rfl⟩
    | cons ins restInstrs =>
      simp only [hr] at hs
      cases ins with
      | call fidx =>
        dsimp only at hs
        by_cases hd : ([cf] : List CallFrame).length ≥ MAX_CALL_DEPTH
        · simp only [hd, ↓reduceIte, stepWithTrap] at hs; cases hs
        · simp only [hd, ↓reduceIte] at hs
          cases ht : funcTypeOf? m fidx <;> simp [ht, stepWithTrap] at hs
          cases hc : m.codes[fidx]? <;> simp [hc] at hs
          split at hs
          · simp at hs
          · cases hs; exact absurd List.mem_cons_self (hnocall fidx)
      | br l =>
        dsimp only at hs; unfold execBranch at hs
        cases hget : ({ lf with rest := restInstrs } :: restLabels)[l]? with
        | none => simp [hget] at hs
        | some target =>
          simp only [hget] at hs
          by_cases hlt : lf.vals.length < target.arity
          · simp [hlt] at hs
          · simp only [hlt, ↓reduceIte] at hs
            cases hk : target.kind with
            | loop _ => simp only [hk, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩
            | block | if_ =>
              simp only [hk] at hs
              cases hdrop : ({ lf with rest := restInstrs } :: restLabels).drop (l + 1) with
              | nil => simp [hdrop, finishCallFrame] at hs
              | cons _ _ => simp only [hdrop, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩
            | func => simp [hk, finishCallFrame] at hs
      | br_if l =>
        dsimp only at hs
        cases hv : lf.vals with
        | nil => simp [hv, stepWithTrap] at hs
        | cons v1 vs =>
          simp only [hv] at hs
          cases v1 <;> first | (unfold stepWithTrap at hs; cases hs) | skip
          rename_i c
          by_cases hc : c = 0#32
          · subst hc
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, updateTopLabel, StepOutcome.cont.injEq] at hs
            rw [← hs.1]; exact ⟨_, rfl⟩
          · have hne : (c != 0#32) = true := bne_iff_ne.mpr hc
            simp only [hne, ↓reduceIte] at hs; unfold execBranch at hs
            cases hget : ({ lf with vals := vs, rest := restInstrs } :: restLabels)[l]? with
            | none => simp [hget] at hs
            | some target =>
              simp only [hget] at hs
              by_cases hlt : vs.length < target.arity
              · simp [hlt] at hs
              · simp only [hlt, ↓reduceIte] at hs
                cases hk : target.kind with
                | loop _ => simp only [hk, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩
                | block | if_ =>
                  simp only [hk] at hs
                  cases hdrop : ({ lf with vals := vs, rest := restInstrs } :: restLabels).drop (l + 1) with
                  | nil => simp [hdrop, finishCallFrame] at hs
                  | cons _ _ => simp only [hdrop, StepOutcome.cont.injEq] at hs; rw [← hs.1]; exact ⟨_, rfl⟩
                | func => simp [hk, finishCallFrame] at hs
      | return_ =>
        dsimp only at hs
        split at hs
        · simp [stepWithTrap] at hs
        · simp [finishCallFrame] at hs
      | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
      | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
        exact execLoad_cont_one_frame hs
      | i32_store _ | i32_store8 _ | i32_store16 _ =>
        exact execStore32_cont_one_frame hs
      | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
        exact execStore64_cont_one_frame hs
      | _ =>
        all_goals
          dsimp only at hs
          try simp only [updateTopLabel, stepWithTrap] at hs
          repeat (first | split at hs | (cases hs; exact ⟨_, rfl⟩) | simp at hs)

/-- Lift a complete 1-frame `StepsHalt` (with zero nested `.call` events) directly into a
    callee execution returning to `caller :: outer`. -/
private theorem stepsHalt_lift_caller {m : WasmModule} {n : Nat} {st : ExecState}
    {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {obs : List WasmObsEvent}
    (hh : StepsHalt m n st vals memF costF obs) :
    ∀ (cf : CallFrame), st.frames = [cf] →
    (∀ fidx, .call fidx ∉ obs) →
    ∀ (caller : CallFrame) (cl : LabelFrame) (restCl : List LabelFrame),
      caller.labels = cl :: restCl →
      ∀ (outer : List CallFrame),
      ∃ obs',
        StepsTo m n
          { mem := st.mem, cost := st.cost, frames := cf :: caller :: outer }
          { mem := memF, cost := costF,
            frames := { caller with labels := { cl with vals := vals.reverse ++ cl.vals } :: restCl } :: outer }
          obs' := by
  induction hh with
  | @halt st0 vals memF costF ev hs =>
    intro cf hfr _ caller cl restCl hcl outer
    cases st0 with
    | mk mem0 cost0 fr0 =>
      dsimp only at hfr; subst hfr
      obtain ⟨ev', hs'⟩ := stepWasmObs_halt_lift_caller hs caller cl restCl hcl outer
      exact ⟨ev' ++ [], StepsTo.step hs' (StepsTo.refl _)⟩
  | @step n0 st0 st1 vals memF costF ev1 ev2 hs _ ih =>
    intro cf hfr hnocall caller cl restCl hcl outer
    cases st0 with
    | mk mem0 cost0 fr0 =>
      dsimp only at hfr; subst hfr
      have hnc1 : ∀ fidx, .call fidx ∉ ev1 := fun f hm => hnocall f (List.mem_append_left _ hm)
      have hnc2 : ∀ fidx, .call fidx ∉ ev2 := fun f hm => hnocall f (List.mem_append_right _ hm)
      obtain ⟨cf1, hfr1⟩ := stepWasmObs_cont_preserves_one_frame hs hnc1
      cases st1 with
      | mk mem1 cost1 fr1 =>
        dsimp only at hfr1; subst hfr1
        have hs' := stepWasmObs_cont_lift_caller hs (caller :: outer)
        obtain ⟨obs2, hrest⟩ := ih cf1 rfl hnc2 caller cl restCl hcl outer
        exact ⟨ev1 ++ obs2, StepsTo.step hs' hrest⟩

/-- Generic `ir_core` execution theorem over ANY `WasmModule`, ANY initial memory `mem0`
    satisfying `WasmRel (initIRState inp) cf0 mem0`, and ANY starting `cost0`. -/
private theorem compileIRCore_stepsHalt_anyMem (m : WasmModule) (prog : IRProg) (hwf : prog.wf)
    (inp : IRInput) (mem0 : WasmMem) (cost0 : WasmCostVec)
    {res : IRResult}
    (heval : evalIRProg prog inp = some res)
    (hp : mem0.pages = WASM_PAGES) (hsz : mem0.bytes.size = WASM_MEM_BYTES)
    (hin : ∀ k, k < MAX_ARRAY_LEN → readWasmWord mem0 (WASM_IN_BASE + 8 * k) = inp.inWords.getD k 0#64)
    (hout : ∀ k, k < MAX_ARRAY_LEN → readWasmWord mem0 (WASM_OUT_BASE + 8 * k) = 0#64)
    (hscr : ∀ k, k < MAX_ARRAY_LEN → readWasmWord mem0 (WASM_SCRATCH_BASE + 8 * k) = 0#64) :
    let cf0 : CallFrame :=
      { locals := (wasmArgsOfIRInput inp ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
        resultArity := 1
        labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] }
    ∃ n memF costF obs,
      n ≤ progWasmFuelBound prog ∧
      StepsHalt m n { mem := mem0, cost := cost0, frames := [cf0] } [.i64 res.reply] memF costF obs ∧
      memF.pages = WASM_PAGES ∧
      memF.bytes.size = WASM_MEM_BYTES ∧
      readWasmRetStatus memF = res.status ∧
      readWasmRetReply memF = res.reply ∧
      readWasmRetEffCnt memF = BitVec.ofNat 64 res.effects.length ∧
      readWasmOutWords memF prog.outWords = res.outWords ∧
      readWasmEffects memF res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      costF.le (cost0.add (progWasmCostVec prog)) ∧
      (∀ addr, addr < WASM_OUT_BASE → memF.bytes.getD addr 0 = mem0.bytes.getD addr 0) ∧
      (∀ fidx, .call fidx ∉ obs) := by
  intro cf0
  -- Lift `evalIRProg` to `evalIRProgObs`
  have hobsMap : (evalIRProgObs prog inp).map Prod.fst = some res := by
    rw [eraseIRObs_prog, heval]
  cases hobs : evalIRProgObs prog inp with
  | none => simp [hobs] at hobsMap
  | some p =>
    rcases p with ⟨res', irObs⟩
    simp only [hobs, Option.map_some, Option.some.injEq] at hobsMap
    subst hobsMap
    have hrel0 : WasmRel (initIRState inp) cf0 mem0 := by
      refine ⟨by simp [cf0, wasmArgsOfIRInput, WASM_TOTAL_LOCALS], fun s hs => ?_, ?_,
        by simp [initIRState], rfl, hp, hsz, hin, hout, hscr, fun idx h => by simp [initIRState] at h⟩
      · match s with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
          simp [cf0, wasmArgsOfIRInput, initIRState]
        | n + 16 => exfalso; unfold MAX_SLOTS at hs; omega
      · simp [cf0, wasmArgsOfIRInput, initIRState, EFF_COUNT_LOCAL]
    let lf0 : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }
    have hsim := compileStmt_simulates m prog.mode prog.body hwf.1
      (initIRState inp) cf0 lf0 [] mem0 cost0 compileEpilogue hrel0 rfl
    unfold evalIRProgObs at hobs
    cases hst : evalIRStmtObs prog.mode prog.body (initIRState inp) with
    | fault => simp [hst] at hobs
    | halted ret o =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at hobs
      obtain ⟨rfl, rfl⟩ := hobs
      obtain ⟨n, cfF, memF, costF, evF, hnf, hhalt, hrelF, _, _, _, hrs, hrr, hre, _, hcost, hrep⟩ :=
        hsim.2 ret o hst
      have hr0 := hrep []
      simp only [List.append_nil, initIRState, List.length_nil] at hr0
      obtain ⟨hge, hnc⟩ := replayWasmObsOfStmt_obs_bounds prog.mode prog.body 0 cost0 o.events
        true ret.state.effects.length costF evF [] hr0
      refine ⟨n, memF, costF, evF, by unfold progWasmFuelBound; omega, hhalt,
        hrelF.mem_pages, hrelF.mem_size, hrs, hrr, hre,
        readWasmOutWords_eq_readIROutWords (fun k hk => hrelF.out_eq k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readWasmEffects_eq_irEffects hrelF.effs_eq, hrelF.eff_cnt_le, ?_, ?_, hnc⟩
      · exact WasmCostVec.le_trans hcost (by
          unfold progWasmCostVec
          cases cost0; cases compileStmtWasmCostBound prog.mode prog.body
          simp only [WasmCostVec.add, WasmCostVec.le]; omega)
      · intro addr hlt
        exact stepsHalt_mem_unchanged_of_obs hhalt addr (fun ea w hm => Or.inl (Nat.lt_of_lt_of_le hlt (hge ea w hm)))
    | cont irC o =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at hobs
      obtain ⟨rfl, rfl⟩ := hobs
      obtain ⟨n1, cf1, mem1, cost1, ev1, hnf1, hs1, hrel1, _, _, _, _, hcost1, hrep1⟩ :=
        hsim.1 irC o hst
      obtain ⟨hhepi, hrelF, _, _, hrs, hrr, hre⟩ :=
        compileEpilogue_simulates m irC cf1 { lf0 with vals := [] } mem1 cost1 hrel1 rfl rfl
      let mE1 := writeWasmWord mem1 WASM_RET_BASE 0#64
      let mE2 := writeWasmWord mE1 (WASM_RET_BASE + 8) 0#64
      let mE3 := writeWasmWord mE2 (WASM_RET_BASE + 16) (BitVec.ofNat 64 irC.effects.length)
      let costF := cost1.add { alu := 7, mem := 3 }
      let obsE : List WasmObsEvent :=
        [ .memStore WASM_RET_BASE 8, .memStore (WASM_RET_BASE + 8) 8,
          .memStore (WASM_RET_BASE + 16) 8, .ret, .halt costF ]
      have hhalt : StepsHalt m (n1 + 11)
          { mem := mem0, cost := cost0
            frames := [{ cf0 with labels := [{ lf0 with rest := compileStmt prog.mode prog.body ++ compileEpilogue }] }] }
          [.i64 0#64] mE3 costF (ev1 ++ obsE) := hs1.transHalt hhepi
      have hr1 := hrep1 []
      simp only [List.append_nil, initIRState, List.length_nil] at hr1
      obtain ⟨hge1, hnc1⟩ := replayWasmObsOfStmt_obs_bounds prog.mode prog.body 0 cost0 o.events
        false irC.effects.length cost1 ev1 [] hr1
      have hgeAll : ∀ ea w, .memStore ea w ∈ ev1 ++ obsE → WASM_OUT_BASE ≤ ea := by
        intro ea w hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hge1 ea w h1
        · simp only [obsE, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h2a | h2b | h2c | h2d | h2e
          · cases h2a; unfold WASM_OUT_BASE WASM_RET_BASE; omega
          · cases h2b; unfold WASM_OUT_BASE WASM_RET_BASE; omega
          · cases h2c; unfold WASM_OUT_BASE WASM_RET_BASE; omega
          · cases h2d
          · cases h2e
      have hncAll : ∀ fidx, .call fidx ∉ ev1 ++ obsE := by
        intro fidx hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hnc1 fidx h1
        · simp [obsE] at h2
      refine ⟨n1 + 11, mE3, costF, ev1 ++ obsE, by unfold progWasmFuelBound; omega, hhalt,
        hrelF.mem_pages, hrelF.mem_size, hrs, hrr, hre,
        readWasmOutWords_eq_readIROutWords (fun k hk => hrelF.out_eq k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readWasmEffects_eq_irEffects hrelF.effs_eq, hrelF.eff_cnt_le, ?_, ?_, hncAll⟩
      · unfold costF progWasmCostVec
        have hle := wasmCostVec_add_le_add hcost1 (WasmCostVec.le_refl { alu := 7, mem := 3 })
        exact WasmCostVec.le_trans hle (by
          cases cost0; cases compileStmtWasmCostBound prog.mode prog.body
          simp only [WasmCostVec.add, WasmCostVec.le]
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
      · intro addr hlt
        exact stepsHalt_mem_unchanged_of_obs hhalt addr
          (fun ea w hm => Or.inl (Nat.lt_of_lt_of_le hlt (hgeAll ea w hm)))

/-! ### 10B. `WasmTarget` Byte-Framing & `preparePrivateMem` Bridges -/

private theorem writeWasmWord_getD_outside (mem : WasmMem) (ea addr : Nat) (v : U64)
    (hb : ea + 8 ≤ mem.bytes.size) (hout : addr < ea ∨ ea + 8 ≤ addr) :
    (writeWasmWord mem ea v).bytes.getD addr 0 = mem.bytes.getD addr 0 := by
  have hst := storeBytesNat_8_ok mem ea v hb
  exact storeBytesNat_getD_outside hst hout

private theorem readBytes_writeWasmWord_exact (mem : WasmMem) (ea : Nat) (v : U64)
    (hb : ea + 8 ≤ mem.bytes.size) :
    readBytes (writeWasmWord mem ea v) ea 8 = encodeU64LE v := by
  have hst := storeBytesNat_8_ok mem ea v hb
  obtain ⟨mem', hst', _, hrb'⟩ := storeBytesNat_8_u64_readBytes mem ea v hb
  rw [hst] at hst'
  cases hst'
  exact hrb'.2.1

private theorem readBytes_eq_encodeU64LE_of_readWasmWord (mem : WasmMem) (ea : Nat)
    (hb : ea + 8 ≤ mem.bytes.size) :
    readBytes mem ea 8 = encodeU64LE (readWasmWord mem ea) := by
  unfold readWasmWord
  rw [loadBytesNat_8_eq mem ea hb]
  dsimp only
  have hlt : ∀ i, i < 8 → (mem.bytes.getD (ea + i) 0).toNat < 256 := fun i _ =>
    (mem.bytes.getD (ea + i) 0).toBitVec.isLt
  have h0 := hlt 0 (by decide); have h1 := hlt 1 (by decide)
  have h2 := hlt 2 (by decide); have h3 := hlt 3 (by decide)
  have h4 := hlt 4 (by decide); have h5 := hlt 5 (by decide)
  have h6 := hlt 6 (by decide); have h7 := hlt 7 (by decide)
  simp only [Nat.add_zero] at h0
  have hsumLt :
      ((((((((mem.bytes.getD (ea + 7) 0).toNat * 256
              + (mem.bytes.getD (ea + 6) 0).toNat) * 256
              + (mem.bytes.getD (ea + 5) 0).toNat) * 256
              + (mem.bytes.getD (ea + 4) 0).toNat) * 256
              + (mem.bytes.getD (ea + 3) 0).toNat) * 256
              + (mem.bytes.getD (ea + 2) 0).toNat) * 256
              + (mem.bytes.getD (ea + 1) 0).toNat) * 256
              + (mem.bytes.getD ea 0).toNat) < 2 ^ 64 := by omega
  change [mem.bytes.getD ea 0, mem.bytes.getD (ea + 1) 0, mem.bytes.getD (ea + 2) 0,
          mem.bytes.getD (ea + 3) 0, mem.bytes.getD (ea + 4) 0, mem.bytes.getD (ea + 5) 0,
          mem.bytes.getD (ea + 6) 0, mem.bytes.getD (ea + 7) 0] = _
  unfold encodeU64LE
  simp only [Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt]
  have hu : ∀ b : UInt8, UInt8.ofNat b.toNat = b := fun b => UInt8.ofNat_toNat
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (conv => lhs; rw [← hu (mem.bytes.getD ea 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 1) 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 2) 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 3) 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 4) 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 5) 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 6) 0)]); congr 1; omega
  · (conv => lhs; rw [← hu (mem.bytes.getD (ea + 7) 0)]); congr 1; omega

private theorem readBytes_split (mem : WasmMem) (base a b : Nat) :
    readBytes mem base (a + b) = readBytes mem base a ++ readBytes mem (base + a) b := by
  induction a generalizing base with
  | zero => simp [readBytes]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [readBytes, List.cons_append]
    congr 1
    rw [ih (base + 1), show base + 1 + k = base + (k + 1) from by omega]

private theorem readBytes_eq_encodeWordsLE (mem : WasmMem) (base : Nat) (ws : List U64)
    (hb : base + ws.length * 8 ≤ mem.bytes.size)
    (hw : ∀ k, k < ws.length → readWasmWord mem (base + 8 * k) = ws.getD k 0#64) :
    readBytes mem base (ws.length * 8) = encodeWordsLE ws := by
  induction ws generalizing base with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, encodeWordsLE, List.flatMap_cons]
    rw [show (rest.length + 1) * 8 = 8 + rest.length * 8 from by omega,
        readBytes_split mem base 8 (rest.length * 8)]
    have h0 : readBytes mem base 8 = encodeU64LE w := by
      rw [readBytes_eq_encodeU64LE_of_readWasmWord mem base (by simp at hb; omega)]
      have hw0 := hw 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at hw0
      rw [hw0]
    rw [h0]
    congr 1
    apply ih (base + 8) (by simp at hb; omega)
    intro k hk
    have hwk := hw (k + 1) (by simp; omega)
    simp only [List.getD_cons_succ] at hwk
    rw [show base + 8 + 8 * k = base + 8 * (k + 1) from by omega]
    exact hwk

private theorem list_split_at_getD {α : Type} (d : α) :
    ∀ (ws : List α) (k : Nat), k < ws.length →
      ws = ws.take k ++ ws.getD k d :: ws.drop (k + 1)
  | [], _, hk => by simp at hk
  | x :: xs, 0, _ => by simp
  | x :: xs, k + 1, hk => by
    simp only [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_split_at_getD d xs k (by simp at hk; omega))

private theorem readWasmWord_of_writeBytes_words (mem : WasmMem) (base : Nat) (ws : List U64)
    (hfit : base + ws.length * 8 ≤ mem.bytes.size) (k : Nat) (hk : k < ws.length) :
    readWasmWord (writeBytes mem base (encodeWordsLE ws)) (base + 8 * k) = ws.getD k 0#64 := by
  have hsz : (writeBytes mem base (encodeWordsLE ws)).bytes.size = mem.bytes.size :=
    writeBytes_size mem base (encodeWordsLE ws)
  have hrb := readBytes_writeBytes_exact mem base (encodeWordsLE ws) (by rw [encodeWordsLE_length]; exact hfit)
  have hslice : readBytes (writeBytes mem base (encodeWordsLE ws)) (base + 8 * k) 8 =
      encodeU64LE (ws.getD k 0#64) := by
    have hsplit : ws = ws.take k ++ ws.getD k 0#64 :: ws.drop (k + 1) := list_split_at_getD 0#64 ws k hk
    have henc : encodeWordsLE ws =
        encodeWordsLE (ws.take k) ++ encodeU64LE (ws.getD k 0#64) ++ encodeWordsLE (ws.drop (k + 1)) := by
      conv => lhs; rw [hsplit]
      simp [encodeWordsLE, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have htakeLen : (encodeWordsLE (ws.take k)).length = 8 * k := by
      rw [encodeWordsLE_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; omega
    rw [encodeWordsLE_length] at hrb
    have htot : ws.length * 8 = 8 * k + (8 + (ws.length - (k + 1)) * 8) := by omega
    rw [htot, readBytes_split, readBytes_split] at hrb
    conv at hrb => rhs; rw [henc, List.append_assoc]
    have h1 := List.append_inj_right hrb (by rw [readBytes_length, htakeLen])
    exact (List.append_inj h1 (by rw [readBytes_length, encodeU64LE_length])).1
  have hre := readBytes_eq_encodeU64LE_of_readWasmWord
    (writeBytes mem base (encodeWordsLE ws)) (base + 8 * k) (by rw [hsz]; omega)
  rw [hslice] at hre
  have hdec := congrArg (fun bs => decodeU64LE (bs ++ [])) hre
  simp only [decodeU64LE_encodeU64LE, Except.ok.injEq, Prod.mk.injEq, and_true] at hdec
  exact hdec.symm

private theorem readWasmWord_eq_of_getD (m1 m2 : WasmMem) (ea : Nat)
    (hb1 : ea + 8 ≤ m1.bytes.size) (hb2 : ea + 8 ≤ m2.bytes.size)
    (hg : ∀ i, i < 8 → m1.bytes.getD (ea + i) 0 = m2.bytes.getD (ea + i) 0) :
    readWasmWord m1 ea = readWasmWord m2 ea := by
  unfold readWasmWord
  rw [loadBytesNat_8_eq m1 ea hb1, loadBytesNat_8_eq m2 ea hb2]
  simp only [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
    hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]

private theorem readWasmWord_preparePrivateMem_state (initMem : WasmMem)
    (stWords inWords : List U64) (entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = WASM_MEM_BYTES)
    (hst : stWords.length * 8 ≤ standardPrivateLayout.stateRegion.len)
    (_hin : inWords.length * 8 ≤ standardPrivateLayout.inputRegion.len)
    (_hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (k : Nat) (hk : k < stWords.length) :
    readWasmWord
      (preparePrivateMem standardPrivateLayout initMem (encodeWordsLE stWords) (encodeWordsLE inWords) entropyBytes)
      (CANON_STATE_BASE + 8 * k) = stWords.getD k 0#64 := by
  unfold preparePrivateMem
  let m1 := writeBytes initMem standardPrivateLayout.stateRegion.base (encodeWordsLE stWords)
  let m2 := writeBytes m1 standardPrivateLayout.inputRegion.base (encodeWordsLE inWords)
  let m3 := writeBytes m2 standardPrivateLayout.entropyRegion.base entropyBytes
  have hsz1 : m1.bytes.size = WASM_MEM_BYTES := by rw [writeBytes_size, hsz]
  have hsz2 : m2.bytes.size = WASM_MEM_BYTES := by rw [writeBytes_size, hsz1]
  have hsz3 : m3.bytes.size = WASM_MEM_BYTES := by rw [writeBytes_size, hsz2]
  have hstBase : standardPrivateLayout.stateRegion.base = CANON_STATE_BASE := rfl
  have hstFit : CANON_STATE_BASE + stWords.length * 8 ≤ WASM_MEM_BYTES := by
    have : stWords.length * 8 ≤ 0x001000 := hst
    unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega
  have hget : ∀ i, i < 8 → m3.bytes.getD (CANON_STATE_BASE + 8 * k + i) 0 = m1.bytes.getD (CANON_STATE_BASE + 8 * k + i) 0 := by
    intro i hi
    have hst4k : stWords.length * 8 ≤ 0x001000 := hst
    have h32 : m3.bytes.getD (CANON_STATE_BASE + 8 * k + i) 0 = m2.bytes.getD (CANON_STATE_BASE + 8 * k + i) 0 :=
      writeBytes_getD_outside m2 standardPrivateLayout.entropyRegion.base entropyBytes _
        (Or.inl (by dsimp only [standardPrivateLayout]; unfold CANON_STATE_BASE; omega))
    have h21 : m2.bytes.getD (CANON_STATE_BASE + 8 * k + i) 0 = m1.bytes.getD (CANON_STATE_BASE + 8 * k + i) 0 :=
      writeBytes_getD_outside m1 standardPrivateLayout.inputRegion.base (encodeWordsLE inWords) _
        (Or.inl (by dsimp only [standardPrivateLayout]; unfold CANON_STATE_BASE; omega))
    exact h32.trans h21
  rw [readWasmWord_eq_of_getD m3 m1 (CANON_STATE_BASE + 8 * k) (by rw [hsz3]; omega) (by rw [hsz1]; omega) hget]
  simpa only [m1, hstBase] using readWasmWord_of_writeBytes_words initMem CANON_STATE_BASE stWords (by omega) k hk

private theorem readWasmWord_preparePrivateMem_input (initMem : WasmMem)
    (stBytes : List UInt8) (inWords : List U64) (entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = WASM_MEM_BYTES)
    (hin : inWords.length * 8 ≤ standardPrivateLayout.inputRegion.len)
    (_hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (k : Nat) (hk : k < inWords.length) :
    readWasmWord
      (preparePrivateMem standardPrivateLayout initMem stBytes (encodeWordsLE inWords) entropyBytes)
      (CANON_INPUT_BASE + 8 * k) = inWords.getD k 0#64 := by
  unfold preparePrivateMem
  let m1 := writeBytes initMem standardPrivateLayout.stateRegion.base stBytes
  let m2 := writeBytes m1 standardPrivateLayout.inputRegion.base (encodeWordsLE inWords)
  let m3 := writeBytes m2 standardPrivateLayout.entropyRegion.base entropyBytes
  have hsz1 : m1.bytes.size = WASM_MEM_BYTES := by rw [writeBytes_size, hsz]
  have hsz2 : m2.bytes.size = WASM_MEM_BYTES := by rw [writeBytes_size, hsz1]
  have hsz3 : m3.bytes.size = WASM_MEM_BYTES := by rw [writeBytes_size, hsz2]
  have hinBase : standardPrivateLayout.inputRegion.base = CANON_INPUT_BASE := rfl
  have hinFit : CANON_INPUT_BASE + inWords.length * 8 ≤ WASM_MEM_BYTES := by
    have : inWords.length * 8 ≤ 0x100000 := hin
    unfold CANON_INPUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega
  have hget : ∀ i, i < 8 → m3.bytes.getD (CANON_INPUT_BASE + 8 * k + i) 0 = m2.bytes.getD (CANON_INPUT_BASE + 8 * k + i) 0 := by
    intro i hi
    have hin1m : inWords.length * 8 ≤ 0x100000 := hin
    exact writeBytes_getD_outside m2 standardPrivateLayout.entropyRegion.base entropyBytes _
      (Or.inl (by dsimp only [standardPrivateLayout]; unfold CANON_INPUT_BASE; omega))
  rw [readWasmWord_eq_of_getD m3 m2 (CANON_INPUT_BASE + 8 * k) (by rw [hsz3]; omega) (by rw [hsz2]; omega) hget]
  simpa only [m2, hinBase] using readWasmWord_of_writeBytes_words m1 CANON_INPUT_BASE inWords (by omega) k hk

/-! ### 10C. Additional Single-Step Lemmas & Reusable Wrapper Loops -/

private theorem step_i32_add (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_add :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (a + b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_sub (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_sub :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (a - b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_shr_u (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_shr_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := .i32 (BitVec.ushiftRight a (b.toNat % 32)) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_ne (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_ne :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := boolToI32 (a != b) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_lt_u (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_lt_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat < b.toNat)) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_gt_u (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_gt_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat > b.toNat)) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_i32_ge_u (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (a b : BitVec 32) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := .i32 b :: .i32 a :: vs, rest := .i32_ge_u :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := boolToI32 (decide (a.toNat ≥ b.toNat)) :: vs, rest := cont } :: restL }] } [] := rfl

private theorem step_drop (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (v : Val) (vs : List Val) (cont : List Instr) :
    stepWasmObs m { mem, cost, frames := [{ cf with labels := { lf with vals := v :: vs, rest := .drop :: cont } :: restL }] } =
      .cont { mem, cost := cost.add { alu := 1 },
              frames := [{ cf with labels := { lf with vals := vs, rest := cont } :: restL }] } [] := rfl

/-- Zero all 1024 words (`8192` bytes) of `WASM_IN_BASE`, `WASM_OUT_BASE`, and `WASM_SCRATCH_BASE`
    strictly inside `standardPrivateLayout.scratchRegion`, using `local 2 : i32` as byte offset. -/
def zeroIrScratchLoop : List Instr :=
  [ .i32_const 0#32, .local_set 2
  , .loop .empty
      [ .local_get 2, .i32_const 8192#32, .i32_lt_u
      , .if_ .empty
          [ .local_get 2, .i64_const 0#64, .i64_store (i64MemArg WASM_IN_BASE)
          , .local_get 2, .i64_const 0#64, .i64_store (i64MemArg WASM_OUT_BASE)
          , .local_get 2, .i64_const 0#64, .i64_store (i64MemArg WASM_SCRATCH_BASE)
          , .local_get 2, .i32_const 8#32, .i32_add, .local_set 2
          , .br 1 ]
          none ] ]

/-- Copy `lenLocal` bytes (a multiple of 8, `≤ 8192`) of 64-bit words from `srcBase` to `dstBase`
    using `local 2 : i32` as byte offset. -/
def copyWordsLoop (srcBase dstBase lenLocal : Nat) : List Instr :=
  [ .i32_const 0#32, .local_set 2
  , .loop .empty
      [ .local_get 2, .local_get lenLocal, .i32_lt_u
      , .if_ .empty
          [ .local_get 2, .local_get 2, .i64_load (i64MemArg srcBase), .i64_store (i64MemArg dstBase)
          , .local_get 2, .i32_const 8#32, .i32_add, .local_set 2
          , .br 1 ]
          none ] ]

def ZERO_SCRATCH_COST : WasmCostVec :=
  { alu := 13317, mem := 3072, branch := 2050 }

def ZERO_SCRATCH_STEPS : Nat := 18441

def copyWordsCost (n : Nat) : WasmCostVec :=
  { alu := 5 + 9 * n, mem := 2 * n, branch := 2 + 2 * n }

def copyWordsSteps (n : Nat) : Nat := 9 + 13 * n

set_option maxRecDepth 2048 in
private theorem zeroIrScratchLoop_simulates (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restLabels : List LabelFrame) (cont : List Instr)
    (h2 : 2 < cf.locals.size) (hvals : lf.vals = [])
    (hp : mem.pages = WASM_PAGES) (hsz : mem.bytes.size = WASM_MEM_BYTES) :
    ∃ (cf' : CallFrame) (mem' : WasmMem) (ev : List WasmObsEvent),
      StepsTo m ZERO_SCRATCH_STEPS
        { mem := mem, cost := cost,
          frames := [{ cf with labels := { lf with rest := zeroIrScratchLoop ++ cont } :: restLabels }] }
        { mem := mem', cost := cost.add ZERO_SCRATCH_COST,
          frames := [{ cf' with labels := { lf with vals := [], rest := cont } :: restLabels }] }
        ev ∧
      cf'.locals.size = cf.locals.size ∧
      cf'.resultArity = cf.resultArity ∧
      (∀ idx, idx ≠ 2 → cf'.locals[idx]? = cf.locals[idx]?) ∧
      mem'.pages = WASM_PAGES ∧
      mem'.bytes.size = WASM_MEM_BYTES ∧
      (∀ k, k < MAX_ARRAY_LEN → readWasmWord mem' (WASM_IN_BASE + 8 * k) = 0#64) ∧
      (∀ k, k < MAX_ARRAY_LEN → readWasmWord mem' (WASM_OUT_BASE + 8 * k) = 0#64) ∧
      (∀ k, k < MAX_ARRAY_LEN → readWasmWord mem' (WASM_SCRATCH_BASE + 8 * k) = 0#64) ∧
      (∀ addr, addr < WASM_IN_BASE → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
  let loopBody : List Instr :=
    [ .local_get 2, .i32_const 8192#32, .i32_lt_u
    , .if_ .empty
        [ .local_get 2, .i64_const 0#64, .i64_store (i64MemArg WASM_IN_BASE)
        , .local_get 2, .i64_const 0#64, .i64_store (i64MemArg WASM_OUT_BASE)
        , .local_get 2, .i64_const 0#64, .i64_store (i64MemArg WASM_SCRATCH_BASE)
        , .local_get 2, .i32_const 8#32, .i32_add, .local_set 2
        , .br 1 ]
        none ]
  let outerLf : LabelFrame := { lf with vals := [], rest := cont }
  let loopLf : LabelFrame := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := loopBody }
  have hloop : ∀ (rem : Nat), rem ≤ MAX_ARRAY_LEN →
      ∀ (cfL : CallFrame) (memL : WasmMem) (costL : WasmCostVec),
        cfL.locals.size = cf.locals.size →
        cfL.resultArity = cf.resultArity →
        cfL.locals[2]? = some (.i32 (BitVec.ofNat 32 (8 * (MAX_ARRAY_LEN - rem)))) →
        memL.pages = WASM_PAGES →
        memL.bytes.size = WASM_MEM_BYTES →
        (∀ k, k < MAX_ARRAY_LEN - rem → readWasmWord memL (WASM_IN_BASE + 8 * k) = 0#64) →
        (∀ k, k < MAX_ARRAY_LEN - rem → readWasmWord memL (WASM_OUT_BASE + 8 * k) = 0#64) →
        (∀ k, k < MAX_ARRAY_LEN - rem → readWasmWord memL (WASM_SCRATCH_BASE + 8 * k) = 0#64) →
        (∀ addr, addr < WASM_IN_BASE → memL.bytes.getD addr 0 = mem.bytes.getD addr 0) →
        ∃ (cf' : CallFrame) (mem' : WasmMem) (ev : List WasmObsEvent),
          StepsTo m (6 + 18 * rem)
            { mem := memL, cost := costL, frames := [{ cfL with labels := loopLf :: outerLf :: restLabels }] }
            { mem := mem', cost := costL.add { alu := 3 + 13 * rem, mem := 3 * rem, branch := 1 + 2 * rem },
              frames := [{ cf' with labels := outerLf :: restLabels }] }
            ev ∧
          cf'.locals.size = cf.locals.size ∧
          cf'.resultArity = cf.resultArity ∧
          (∀ idx, idx ≠ 2 → cf'.locals[idx]? = cfL.locals[idx]?) ∧
          mem'.pages = WASM_PAGES ∧
          mem'.bytes.size = WASM_MEM_BYTES ∧
          (∀ k, k < MAX_ARRAY_LEN → readWasmWord mem' (WASM_IN_BASE + 8 * k) = 0#64) ∧
          (∀ k, k < MAX_ARRAY_LEN → readWasmWord mem' (WASM_OUT_BASE + 8 * k) = 0#64) ∧
          (∀ k, k < MAX_ARRAY_LEN → readWasmWord mem' (WASM_SCRATCH_BASE + 8 * k) = 0#64) ∧
          (∀ addr, addr < WASM_IN_BASE → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
    intro rem
    induction rem with
    | zero =>
      intro _ cfL memL costL hcsz hcar hc2 hpg hmsz hzi hzo hzs hpre
      simp only [Nat.sub_zero] at hc2 hzi hzo hzs
      have h8192 : (BitVec.ofNat 32 (8 * MAX_ARRAY_LEN)).toNat = 8192 := by
        rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN; omega
      have hcmp : decide ((BitVec.ofNat 32 (8 * MAX_ARRAY_LEN)).toNat < (8192#32 : BitVec 32).toNat) = false := by
        rw [h8192]; exact decide_eq_false (by simp only [BitVec.toNat_ofNat]; omega)
      refine ⟨cfL, memL, [.branch false], ?_, hcsz, hcar, fun _ _ => rfl, hpg, hmsz, hzi, hzo, hzs, hpre⟩
      apply StepsTo.step (step_local_get hc2)
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i32_lt_u m memL _ cfL loopLf _ _ _ _ _)
      rw [hcmp]
      apply StepsTo.step (step_if_empty m memL _ cfL (.loop loopBody) 0 0 _ 0#32 _ _ _ _)
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      apply StepsTo.step step_end_empty_label
      apply StepsTo.step step_end_empty_label
      have hcEq : (((costL.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
          costL.add { alu := 3 + 13 * 0, mem := 3 * 0, branch := 1 + 2 * 0 } := by
        cases costL; simp [WasmCostVec.add]
      rw [hcEq]
      exact StepsTo.refl _
    | succ r ih =>
      intro hrLe cfL memL costL hcsz hcar hc2 hpg hmsz hzi hzo hzs hpre
      let curIdx := MAX_ARRAY_LEN - (r + 1)
      have hcurLt : curIdx < MAX_ARRAY_LEN := by dsimp only [curIdx]; unfold MAX_ARRAY_LEN at hrLe ⊢; omega
      have hcur8 : (BitVec.ofNat 32 (8 * curIdx)).toNat = 8 * curIdx := by
        rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hcurLt; omega
      have hcmp : decide ((BitVec.ofNat 32 (8 * curIdx)).toNat < (8192#32 : BitVec 32).toNat) = true := by
        rw [hcur8]; unfold MAX_ARRAY_LEN at hcurLt; exact decide_eq_true (by simp only [BitVec.toNat_ofNat]; omega)
      have hb1 : 8 * curIdx + WASM_IN_BASE + 8 ≤ memL.bytes.size := by
        rw [hmsz]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hcurLt; omega
      obtain ⟨m1, hm1⟩ : ∃ m1, m1 = writeWasmWord memL (8 * curIdx + WASM_IN_BASE) 0#64 := ⟨_, rfl⟩
      have hsz1 : m1.bytes.size = WASM_MEM_BYTES := by rw [hm1]; exact (writeWasmWord_size memL _ 0#64 hb1).trans hmsz
      have hpg1 : m1.pages = WASM_PAGES := by rw [hm1]; exact (writeWasmWord_pages memL _ 0#64 hb1).trans hpg
      have hb2 : 8 * curIdx + WASM_OUT_BASE + 8 ≤ m1.bytes.size := by
        rw [hsz1]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hcurLt; omega
      obtain ⟨m2, hm2⟩ : ∃ m2, m2 = writeWasmWord m1 (8 * curIdx + WASM_OUT_BASE) 0#64 := ⟨_, rfl⟩
      have hsz2 : m2.bytes.size = WASM_MEM_BYTES := by rw [hm2]; exact (writeWasmWord_size m1 _ 0#64 hb2).trans hsz1
      have hpg2 : m2.pages = WASM_PAGES := by rw [hm2]; exact (writeWasmWord_pages m1 _ 0#64 hb2).trans hpg1
      have hb3 : 8 * curIdx + WASM_SCRATCH_BASE + 8 ≤ m2.bytes.size := by
        rw [hsz2]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hcurLt; omega
      obtain ⟨m3, hm3⟩ : ∃ m3, m3 = writeWasmWord m2 (8 * curIdx + WASM_SCRATCH_BASE) 0#64 := ⟨_, rfl⟩
      have hsz3 : m3.bytes.size = WASM_MEM_BYTES := by rw [hm3]; exact (writeWasmWord_size m2 _ 0#64 hb3).trans hsz2
      have hpg3 : m3.pages = WASM_PAGES := by rw [hm3]; exact (writeWasmWord_pages m2 _ 0#64 hb3).trans hpg2
      have h2lt : 2 < cfL.locals.size := by omega
      let nextBv : BitVec 32 := BitVec.ofNat 32 (8 * curIdx) + 8#32
      have hnextEq : nextBv = BitVec.ofNat 32 (8 * (MAX_ARRAY_LEN - r)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [nextBv, BitVec.toNat_add, BitVec.toNat_ofNat]
        dsimp only [curIdx]; unfold MAX_ARRAY_LEN at hrLe ⊢; omega
      let cfNext : CallFrame := { cfL with locals := cfL.locals.set! 2 (.i32 nextBv) }
      have hnextSz : cfNext.locals.size = cf.locals.size := by simp [cfNext, hcsz]
      have hnext2 : cfNext.locals[2]? = some (.i32 (BitVec.ofNat 32 (8 * (MAX_ARRAY_LEN - r)))) := by
        simp only [cfNext]; rw [array_getElem?_set! cfL.locals 2 2 _ h2lt]; simp [hnextEq]
      have hnextOther : ∀ idx, idx ≠ 2 → cfNext.locals[idx]? = cfL.locals[idx]? := by
        intro idx hne; simp only [cfNext]; rw [array_getElem?_set! cfL.locals 2 idx _ h2lt]; simp [hne]
      have hzi' : ∀ k, k < MAX_ARRAY_LEN - r → readWasmWord m3 (WASM_IN_BASE + 8 * k) = 0#64 := by
        intro k hk
        have hdisj3 : readWasmWord m3 (WASM_IN_BASE + 8 * k) = readWasmWord m2 (WASM_IN_BASE + 8 * k) := by
          rw [hm3]
          exact readWasmWord_write_disjoint m2 _ _ 0#64 hb3
            (by rw [hsz2]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
            (Or.inl (by unfold WASM_IN_BASE WASM_SCRATCH_BASE; unfold MAX_ARRAY_LEN at hk; omega))
        have hdisj2 : readWasmWord m2 (WASM_IN_BASE + 8 * k) = readWasmWord m1 (WASM_IN_BASE + 8 * k) := by
          rw [hm2]
          exact readWasmWord_write_disjoint m1 _ _ 0#64 hb2
            (by rw [hsz1]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
            (Or.inl (by unfold WASM_IN_BASE WASM_OUT_BASE; unfold MAX_ARRAY_LEN at hk; omega))
        rw [hdisj3, hdisj2, hm1]
        by_cases hkeq : k = curIdx
        · subst hkeq
          rw [show WASM_IN_BASE + 8 * curIdx = 8 * curIdx + WASM_IN_BASE from Nat.add_comm _ _]
          exact readWasmWord_write_same memL _ 0#64 hb1
        · rw [readWasmWord_write_disjoint memL _ _ 0#64 hb1
                (by rw [hmsz]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
                (by omega)]
          exact hzi k (by dsimp only [curIdx] at hkeq ⊢; omega)
      have hzo' : ∀ k, k < MAX_ARRAY_LEN - r → readWasmWord m3 (WASM_OUT_BASE + 8 * k) = 0#64 := by
        intro k hk
        have hdisj3 : readWasmWord m3 (WASM_OUT_BASE + 8 * k) = readWasmWord m2 (WASM_OUT_BASE + 8 * k) := by
          rw [hm3]
          exact readWasmWord_write_disjoint m2 _ _ 0#64 hb3
            (by rw [hsz2]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
            (Or.inl (by unfold WASM_OUT_BASE WASM_SCRATCH_BASE; unfold MAX_ARRAY_LEN at hk; omega))
        rw [hdisj3, hm2]
        by_cases hkeq : k = curIdx
        · subst hkeq
          rw [show WASM_OUT_BASE + 8 * curIdx = 8 * curIdx + WASM_OUT_BASE from Nat.add_comm _ _]
          exact readWasmWord_write_same m1 _ 0#64 hb2
        · rw [readWasmWord_write_disjoint m1 _ _ 0#64 hb2
                (by rw [hsz1]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
                (by omega),
              hm1,
              readWasmWord_write_disjoint memL _ _ 0#64 hb1
                (by rw [hmsz]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
                (Or.inr (by unfold WASM_IN_BASE WASM_OUT_BASE; unfold MAX_ARRAY_LEN at hcurLt; omega))]
          exact hzo k (by dsimp only [curIdx] at hkeq ⊢; omega)
      have hzs' : ∀ k, k < MAX_ARRAY_LEN - r → readWasmWord m3 (WASM_SCRATCH_BASE + 8 * k) = 0#64 := by
        intro k hk
        rw [hm3]
        by_cases hkeq : k = curIdx
        · subst hkeq
          rw [show WASM_SCRATCH_BASE + 8 * curIdx = 8 * curIdx + WASM_SCRATCH_BASE from Nat.add_comm _ _]
          exact readWasmWord_write_same m2 _ 0#64 hb3
        · rw [readWasmWord_write_disjoint m2 _ _ 0#64 hb3
                (by rw [hsz2]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
                (by omega),
              hm2,
              readWasmWord_write_disjoint m1 _ _ 0#64 hb2
                (by rw [hsz1]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
                (Or.inr (by unfold WASM_OUT_BASE WASM_SCRATCH_BASE; unfold MAX_ARRAY_LEN at hcurLt; omega)),
              hm1,
              readWasmWord_write_disjoint memL _ _ 0#64 hb1
                (by rw [hmsz]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; unfold MAX_ARRAY_LEN at hk; omega)
                (Or.inr (by unfold WASM_IN_BASE WASM_SCRATCH_BASE; unfold MAX_ARRAY_LEN at hcurLt; omega))]
          exact hzs k (by dsimp only [curIdx] at hkeq ⊢; omega)
      have hpre' : ∀ addr, addr < WASM_IN_BASE → m3.bytes.getD addr 0 = mem.bytes.getD addr 0 := by
        intro addr hlt
        rw [hm3, writeWasmWord_getD_outside m2 _ addr 0#64 hb3 (Or.inl (by unfold WASM_IN_BASE at hlt; unfold WASM_SCRATCH_BASE; omega)),
            hm2, writeWasmWord_getD_outside m1 _ addr 0#64 hb2 (Or.inl (by unfold WASM_IN_BASE at hlt; unfold WASM_OUT_BASE; omega)),
            hm1, writeWasmWord_getD_outside memL _ addr 0#64 hb1 (Or.inl (by omega)),
            hpre addr hlt]
      let costMid : WasmCostVec := costL.add { alu := 13, mem := 3, branch := 2 }
      obtain ⟨cf', mem', ev2, hrest, hfsz, hfar, hfoth, hfpg, hfmsz, hfzi, hfzo, hfzs, hfpre⟩ :=
        ih (by omega) cfNext m3 costMid hnextSz hcar hnext2 hpg3 hsz3 hzi' hzo' hzs' hpre'
      have hiter : ∃ ev1, StepsTo m 18
          { mem := memL, cost := costL, frames := [{ cfL with labels := loopLf :: outerLf :: restLabels }] }
          { mem := m3, cost := costMid, frames := [{ cfNext with labels := loopLf :: outerLf :: restLabels }] }
          ev1 := by
        constructor
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step step_i32_const
        apply StepsTo.step (step_i32_lt_u m memL _ cfL loopLf _ _ _ _ _)
        rw [hcmp]
        apply StepsTo.step (step_if_empty m memL _ cfL (.loop loopBody) 0 0 _ 1#32 _ _ _ _)
        simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte]
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_i64_store (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (by dsimp only [curIdx] at hcur8; simp only [i64MemArg, hcur8]; exact hb1))
        dsimp only [curIdx] at hcur8; simp only [i64MemArg, hcur8]; rw [← hm1]
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_i64_store (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (by simp only [hcur8]; exact hb2))
        simp only [hcur8]; rw [← hm2]
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step step_i64_const
        apply StepsTo.step (step_i64_store (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (by simp only [hcur8]; exact hb3))
        simp only [hcur8]; rw [← hm3]
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step step_i32_const
        apply StepsTo.step (step_i32_add m m3 _ cfL { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] } _ _ _ _ _)
        apply StepsTo.step (step_local_set h2lt)
        apply StepsTo.step (step_br1_loop
          (cf := cfNext)
          (ifLf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (loopLf := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := [] })
          (loopBody := loopBody) rfl rfl)
        have hcM :
            (((((((((((((((((costL.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
            costMid := by
          dsimp only [costMid]; cases costL; simp [WasmCostVec.add]
        rw [hcM]
        exact StepsTo.refl _
      obtain ⟨ev1, hiter⟩ := hiter
      have hcFin : costMid.add { alu := 3 + 13 * r, mem := 3 * r, branch := 1 + 2 * r } =
          costL.add { alu := 3 + 13 * (r + 1), mem := 3 * (r + 1), branch := 1 + 2 * (r + 1) } := by
        dsimp only [costMid]; cases costL; simp [WasmCostVec.add]; omega
      rw [hcFin] at hrest
      refine ⟨cf', mem', ev1 ++ ev2, ?_, hfsz, hfar, fun idx hne => (hfoth idx hne).trans (hnextOther idx hne),
        hfpg, hfmsz, hfzi, hfzo, hfzs, hfpre⟩
      rw [show 6 + 18 * (r + 1) = 18 + (6 + 18 * r) from by omega]
      exact hiter.trans hrest
  -- Prefix: `i32.const 0; local.set 2; loop ...`
  let cf0 : CallFrame := { cf with locals := cf.locals.set! 2 (.i32 0#32) }
  have hcf0Sz : cf0.locals.size = cf.locals.size := array_size_set! _ _ _
  have hcf0_2 : cf0.locals[2]? = some (.i32 (BitVec.ofNat 32 (8 * (MAX_ARRAY_LEN - MAX_ARRAY_LEN)))) := by
    rw [Nat.sub_self, Nat.mul_zero]
    simp only [cf0]; rw [array_getElem?_set! cf.locals 2 2 _ h2]; simp
  have hcf0Oth : ∀ idx, idx ≠ 2 → cf0.locals[idx]? = cf.locals[idx]? := by
    intro idx hne; simp only [cf0]; rw [array_getElem?_set! cf.locals 2 idx _ h2]; simp [hne]
  let cost0 : WasmCostVec := ((cost.add { alu := 1 }).add { alu := 1 }).add { branch := 1 }
  obtain ⟨cf', mem', ev, hlp, hfsz, hfar, hfoth, hfpg, hfmsz, hfzi, hfzo, hfzs, hfpre⟩ :=
    hloop MAX_ARRAY_LEN (Nat.le_refl _) cf0 mem cost0 hcf0Sz rfl hcf0_2 hp hsz
      (fun k hk => by omega) (fun k hk => by omega) (fun k hk => by omega) (fun _ _ => rfl)
  have hpreSteps : StepsTo m 3
      { mem := mem, cost := cost,
        frames := [{ cf with labels := { lf with rest := zeroIrScratchLoop ++ cont } :: restLabels }] }
      { mem := mem, cost := cost0,
        frames := [{ cf0 with labels := loopLf :: outerLf :: restLabels }] }
      [] := by
    have hlf : lf = { lf with vals := [] } := by cases lf; simp at hvals; subst hvals; rfl
    dsimp only [zeroIrScratchLoop]
    simp only [List.cons_append, List.nil_append]
    rw [hlf]
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_local_set h2)
    apply StepsTo.step (step_loop_empty m mem _ cf0 { lf with vals := [] } restLabels loopBody cont)
    exact StepsTo.refl _
  have hcTot : cost0.add { alu := 3 + 13 * MAX_ARRAY_LEN, mem := 3 * MAX_ARRAY_LEN, branch := 1 + 2 * MAX_ARRAY_LEN } =
      cost.add ZERO_SCRATCH_COST := by
    dsimp only [cost0]; unfold ZERO_SCRATCH_COST MAX_ARRAY_LEN
    cases cost; simp [WasmCostVec.add]
  rw [hcTot] at hlp
  refine ⟨cf', mem', [] ++ ev, ?_, hfsz, hfar, fun idx hne => (hfoth idx hne).trans (hcf0Oth idx hne),
    hfpg, hfmsz, hfzi, hfzo, hfzs, hfpre⟩
  rw [show ZERO_SCRATCH_STEPS = 3 + (6 + 18 * MAX_ARRAY_LEN) from by unfold ZERO_SCRATCH_STEPS MAX_ARRAY_LEN; omega]
  exact hpreSteps.trans hlp

private theorem copyWordsLoop_simulates (m : WasmModule) (srcBase dstBase lenLocal : Nat)
    (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) (hlenNe2 : lenLocal ≠ 2)
    (hsrcFit : srcBase + 8 * n ≤ WASM_MEM_BYTES)
    (hdstFit : dstBase + 8 * n ≤ WASM_MEM_BYTES)
    (hdisjSD : srcBase + 8 * n ≤ dstBase ∨ dstBase + 8 * n ≤ srcBase)
    (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restLabels : List LabelFrame) (cont : List Instr)
    (h2 : 2 < cf.locals.size) (hlenLoc : cf.locals[lenLocal]? = some (.i32 (BitVec.ofNat 32 (8 * n))))
    (hvals : lf.vals = []) (hp : mem.pages = WASM_PAGES) (hsz : mem.bytes.size = WASM_MEM_BYTES) :
    ∃ (cf' : CallFrame) (mem' : WasmMem) (ev : List WasmObsEvent),
      StepsTo m (copyWordsSteps n)
        { mem := mem, cost := cost,
          frames := [{ cf with labels := { lf with rest := copyWordsLoop srcBase dstBase lenLocal ++ cont } :: restLabels }] }
        { mem := mem', cost := cost.add (copyWordsCost n),
          frames := [{ cf' with labels := { lf with vals := [], rest := cont } :: restLabels }] }
        ev ∧
      cf'.locals.size = cf.locals.size ∧
      cf'.resultArity = cf.resultArity ∧
      (∀ idx, idx ≠ 2 → cf'.locals[idx]? = cf.locals[idx]?) ∧
      mem'.pages = WASM_PAGES ∧
      mem'.bytes.size = WASM_MEM_BYTES ∧
      (∀ k, k < n → readWasmWord mem' (dstBase + 8 * k) = readWasmWord mem (srcBase + 8 * k)) ∧
      (∀ addr, (addr < dstBase ∨ dstBase + 8 * n ≤ addr) → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
  let loopBody : List Instr :=
    [ .local_get 2, .local_get lenLocal, .i32_lt_u
    , .if_ .empty
        [ .local_get 2, .local_get 2, .i64_load (i64MemArg srcBase), .i64_store (i64MemArg dstBase)
        , .local_get 2, .i32_const 8#32, .i32_add, .local_set 2
        , .br 1 ]
        none ]
  let outerLf : LabelFrame := { lf with vals := [], rest := cont }
  let loopLf : LabelFrame := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := loopBody }
  have h8n : (BitVec.ofNat 32 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hn; omega
  have hloop : ∀ (rem : Nat), rem ≤ n →
      ∀ (cfL : CallFrame) (memL : WasmMem) (costL : WasmCostVec),
        cfL.locals.size = cf.locals.size →
        cfL.resultArity = cf.resultArity →
        cfL.locals[2]? = some (.i32 (BitVec.ofNat 32 (8 * (n - rem)))) →
        cfL.locals[lenLocal]? = some (.i32 (BitVec.ofNat 32 (8 * n))) →
        memL.pages = WASM_PAGES →
        memL.bytes.size = WASM_MEM_BYTES →
        (∀ k, k < n - rem → readWasmWord memL (dstBase + 8 * k) = readWasmWord mem (srcBase + 8 * k)) →
        (∀ addr, (addr < dstBase ∨ dstBase + 8 * n ≤ addr) → memL.bytes.getD addr 0 = mem.bytes.getD addr 0) →
        ∃ (cf' : CallFrame) (mem' : WasmMem) (ev : List WasmObsEvent),
          StepsTo m (6 + 13 * rem)
            { mem := memL, cost := costL, frames := [{ cfL with labels := loopLf :: outerLf :: restLabels }] }
            { mem := mem', cost := costL.add { alu := 3 + 9 * rem, mem := 2 * rem, branch := 1 + 2 * rem },
              frames := [{ cf' with labels := outerLf :: restLabels }] }
            ev ∧
          cf'.locals.size = cf.locals.size ∧
          cf'.resultArity = cf.resultArity ∧
          (∀ idx, idx ≠ 2 → cf'.locals[idx]? = cfL.locals[idx]?) ∧
          mem'.pages = WASM_PAGES ∧
          mem'.bytes.size = WASM_MEM_BYTES ∧
          (∀ k, k < n → readWasmWord mem' (dstBase + 8 * k) = readWasmWord mem (srcBase + 8 * k)) ∧
          (∀ addr, (addr < dstBase ∨ dstBase + 8 * n ≤ addr) → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
    intro rem
    induction rem with
    | zero =>
      intro _ cfL memL costL hcsz hcar hc2 hcl hpg hmsz hcp hout
      simp only [Nat.sub_zero] at hc2 hcp
      have hcmp : decide ((BitVec.ofNat 32 (8 * n)).toNat < (BitVec.ofNat 32 (8 * n)).toNat) = false := by
        exact decide_eq_false (Nat.lt_irrefl _)
      refine ⟨cfL, memL, [.branch false], ?_, hcsz, hcar, fun _ _ => rfl, hpg, hmsz, hcp, hout⟩
      apply StepsTo.step (step_local_get hc2)
      apply StepsTo.step (step_local_get hcl)
      apply StepsTo.step (step_i32_lt_u m memL _ cfL loopLf _ _ _ _ _)
      rw [hcmp]
      apply StepsTo.step (step_if_empty m memL _ cfL (.loop loopBody) 0 0 _ 0#32 _ _ _ _)
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      apply StepsTo.step step_end_empty_label
      apply StepsTo.step step_end_empty_label
      have hcEq : (((costL.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
          costL.add { alu := 3 + 9 * 0, mem := 2 * 0, branch := 1 + 2 * 0 } := by
        cases costL; simp [WasmCostVec.add]
      rw [hcEq]
      exact StepsTo.refl _
    | succ r ih =>
      intro hrLe cfL memL costL hcsz hcar hc2 hcl hpg hmsz hcp hout
      let curIdx := n - (r + 1)
      have hcurLt : curIdx < n := by dsimp only [curIdx]; omega
      have hcur8 : (BitVec.ofNat 32 (8 * curIdx)).toNat = 8 * curIdx := by
        rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hn; omega
      have hcmp : decide ((BitVec.ofNat 32 (8 * curIdx)).toNat < (BitVec.ofNat 32 (8 * n)).toNat) = true := by
        rw [hcur8, h8n]; exact decide_eq_true (by omega)
      have hbSrc : 8 * curIdx + srcBase + 8 ≤ memL.bytes.size := by rw [hmsz]; omega
      have hbDst : 8 * curIdx + dstBase + 8 ≤ memL.bytes.size := by rw [hmsz]; omega
      have hsrcWord : readWasmWord memL (8 * curIdx + srcBase) = readWasmWord mem (srcBase + 8 * curIdx) := by
        rw [show 8 * curIdx + srcBase = srcBase + 8 * curIdx from Nat.add_comm _ _]
        apply readWasmWord_eq_of_getD memL mem (srcBase + 8 * curIdx) (by rw [hmsz]; omega) (by rw [hsz]; omega)
        intro i hi
        exact hout (srcBase + 8 * curIdx + i) (by rcases hdisjSD with h | h <;> omega)
      let vCur := readWasmWord memL (8 * curIdx + srcBase)
      obtain ⟨m1, hm1⟩ : ∃ m1, m1 = writeWasmWord memL (8 * curIdx + dstBase) vCur := ⟨_, rfl⟩
      have hsz1 : m1.bytes.size = WASM_MEM_BYTES := by rw [hm1]; exact (writeWasmWord_size memL _ vCur hbDst).trans hmsz
      have hpg1 : m1.pages = WASM_PAGES := by rw [hm1]; exact (writeWasmWord_pages memL _ vCur hbDst).trans hpg
      have h2lt : 2 < cfL.locals.size := by omega
      let nextBv : BitVec 32 := BitVec.ofNat 32 (8 * curIdx) + 8#32
      have hnextEq : nextBv = BitVec.ofNat 32 (8 * (n - r)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [nextBv, BitVec.toNat_add, BitVec.toNat_ofNat]
        dsimp only [curIdx]; unfold MAX_ARRAY_LEN at hn; omega
      let cfNext : CallFrame := { cfL with locals := cfL.locals.set! 2 (.i32 nextBv) }
      have hnextSz : cfNext.locals.size = cf.locals.size := by simp [cfNext, hcsz]
      have hnext2 : cfNext.locals[2]? = some (.i32 (BitVec.ofNat 32 (8 * (n - r)))) := by
        simp only [cfNext]; rw [array_getElem?_set! cfL.locals 2 2 _ h2lt]; simp [hnextEq]
      have hnextOther : ∀ idx, idx ≠ 2 → cfNext.locals[idx]? = cfL.locals[idx]? := by
        intro idx hne; simp only [cfNext]; rw [array_getElem?_set! cfL.locals 2 idx _ h2lt]; simp [hne]
      have hnextLen : cfNext.locals[lenLocal]? = some (.i32 (BitVec.ofNat 32 (8 * n))) := by
        rw [hnextOther lenLocal hlenNe2, hcl]
      have hcp' : ∀ k, k < n - r → readWasmWord m1 (dstBase + 8 * k) = readWasmWord mem (srcBase + 8 * k) := by
        intro k hk
        rw [hm1]
        by_cases hkeq : k = curIdx
        · subst hkeq
          rw [show dstBase + 8 * curIdx = 8 * curIdx + dstBase from Nat.add_comm _ _]
          rw [readWasmWord_write_same memL _ vCur hbDst]
          exact hsrcWord
        · rw [readWasmWord_write_disjoint memL _ _ vCur hbDst (by rw [hmsz]; omega) (by omega)]
          exact hcp k (by dsimp only [curIdx] at hkeq ⊢; omega)
      have hout' : ∀ addr, (addr < dstBase ∨ dstBase + 8 * n ≤ addr) →
          m1.bytes.getD addr 0 = mem.bytes.getD addr 0 := by
        intro addr ha
        rw [hm1, writeWasmWord_getD_outside memL _ addr vCur hbDst (by rcases ha with h | h <;> omega)]
        exact hout addr ha
      let costMid : WasmCostVec := costL.add { alu := 9, mem := 2, branch := 2 }
      obtain ⟨cf', mem', ev2, hrest, hfsz, hfar, hfoth, hfpg, hfmsz, hfcp, hfout⟩ :=
        ih (by omega) cfNext m1 costMid hnextSz hcar hnext2 hnextLen hpg1 hsz1 hcp' hout'
      have hiter : ∃ ev1, StepsTo m 13
          { mem := memL, cost := costL, frames := [{ cfL with labels := loopLf :: outerLf :: restLabels }] }
          { mem := m1, cost := costMid, frames := [{ cfNext with labels := loopLf :: outerLf :: restLabels }] }
          ev1 := by
        constructor
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step (step_local_get hcl)
        apply StepsTo.step (step_i32_lt_u m memL _ cfL loopLf _ _ _ _ _)
        rw [hcmp]
        apply StepsTo.step (step_if_empty m memL _ cfL (.loop loopBody) 0 0 _ 1#32 _ _ _ _)
        simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte]
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step (step_i64_load (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (by dsimp only [curIdx] at hcur8; simp only [i64MemArg, hcur8]; exact hbSrc))
        dsimp only [curIdx] at hcur8; simp only [hcur8]
        apply StepsTo.step (step_i64_store (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (by simp only [i64MemArg, hcur8]; exact hbDst))
        simp only [i64MemArg, hcur8]; rw [← hm1]
        apply StepsTo.step (step_local_get hc2)
        apply StepsTo.step step_i32_const
        apply StepsTo.step (step_i32_add m m1 _ cfL { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] } _ _ _ _ _)
        apply StepsTo.step (step_local_set h2lt)
        apply StepsTo.step (step_br1_loop
          (cf := cfNext)
          (ifLf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
          (loopLf := { kind := .loop loopBody, arity := 0, resultArity := 0, vals := [], rest := [] })
          (loopBody := loopBody) rfl rfl)
        have hcM :
            ((((((((((((costL.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
            costMid := by
          dsimp only [costMid]; cases costL; simp [WasmCostVec.add]
        rw [hcM]
        exact StepsTo.refl _
      obtain ⟨ev1, hiter⟩ := hiter
      have hcFin : costMid.add { alu := 3 + 9 * r, mem := 2 * r, branch := 1 + 2 * r } =
          costL.add { alu := 3 + 9 * (r + 1), mem := 2 * (r + 1), branch := 1 + 2 * (r + 1) } := by
        dsimp only [costMid]; cases costL; simp [WasmCostVec.add]; omega
      rw [hcFin] at hrest
      refine ⟨cf', mem', ev1 ++ ev2, ?_, hfsz, hfar, fun idx hne => (hfoth idx hne).trans (hnextOther idx hne),
        hfpg, hfmsz, hfcp, hfout⟩
      rw [show 6 + 13 * (r + 1) = 13 + (6 + 13 * r) from by omega]
      exact hiter.trans hrest
  let cf0 : CallFrame := { cf with locals := cf.locals.set! 2 (.i32 0#32) }
  have hcf0Sz : cf0.locals.size = cf.locals.size := array_size_set! _ _ _
  have hcf0_2 : cf0.locals[2]? = some (.i32 (BitVec.ofNat 32 (8 * (n - n)))) := by
    simp only [cf0]; rw [array_getElem?_set! cf.locals 2 2 _ h2]; simp
  have hcf0Oth : ∀ idx, idx ≠ 2 → cf0.locals[idx]? = cf.locals[idx]? := by
    intro idx hne; simp only [cf0]; rw [array_getElem?_set! cf.locals 2 idx _ h2]; simp [hne]
  let cost0 : WasmCostVec := ((cost.add { alu := 1 }).add { alu := 1 }).add { branch := 1 }
  obtain ⟨cf', mem', ev, hlp, hfsz, hfar, hfoth, hfpg, hfmsz, hfcp, hfout⟩ :=
    hloop n (Nat.le_refl _) cf0 mem cost0 hcf0Sz rfl hcf0_2 (by rw [hcf0Oth lenLocal hlenNe2, hlenLoc])
      hp hsz (fun k hk => by omega) (fun _ _ => rfl)
  have hpreSteps : StepsTo m 3
      { mem := mem, cost := cost,
        frames := [{ cf with labels := { lf with rest := copyWordsLoop srcBase dstBase lenLocal ++ cont } :: restLabels }] }
      { mem := mem, cost := cost0,
        frames := [{ cf0 with labels := loopLf :: outerLf :: restLabels }] }
      [] := by
    have hlf : lf = { lf with vals := [] } := by cases lf; simp at hvals; subst hvals; rfl
    dsimp only [copyWordsLoop]
    simp only [List.cons_append, List.nil_append]
    rw [hlf]
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_local_set h2)
    apply StepsTo.step (step_loop_empty m mem _ cf0 { lf with vals := [] } restLabels loopBody cont)
    exact StepsTo.refl _
  have hcTot : cost0.add { alu := 3 + 9 * n, mem := 2 * n, branch := 1 + 2 * n } =
      cost.add (copyWordsCost n) := by
    dsimp only [cost0]; unfold copyWordsCost; cases cost; simp [WasmCostVec.add]; omega
  rw [hcTot] at hlp
  refine ⟨cf', mem', [] ++ ev, ?_, hfsz, hfar, fun idx hne => (hfoth idx hne).trans (hcf0Oth idx hne),
    hfpg, hfmsz, hfcp, hfout⟩
  rw [show copyWordsSteps n = 3 + (6 + 13 * n) from by unfold copyWordsSteps; omega]
  exact hpreSteps.trans hlp

/-! ### 10D. Canonical Private-ABI `handle_frame` Compilers & Generic Simulation Theorems -/

/-- Canonical `handle_frame : (i32, i32) -> i32` wrapper for pure single-`Seq<U64>[minLen..maxLen]`
    IR programs (`search_argmin`). -/
def compilePureSeqHandleFrame (minLen maxLen : Nat) : FuncBody where
  locals := [{ count := 2, ty := .i32 }]
  body :=
    [ .local_get 0, .i32_const 0#32, .i32_ne
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 3#32, .i32_shr_u, .local_tee 3
    , .i32_const (BitVec.ofNat 32 minLen), .i32_lt_u
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 3, .i32_const (BitVec.ofNat 32 maxLen), .i32_gt_u
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
    ++ zeroIrScratchLoop
    ++ copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1
    ++ [ .local_get 3, .i64_extend_i32_u
       , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 8#32 ]

/-- Canonical `handle_frame : (i32, i32) -> i32` wrapper for stateful scalar-transition
    IR programs (`funded_ledger`, `seats_bitset`, `seats_sorted_set`). -/
def compileMachineHandleFrame (stateWords numHandlers : Nat) : FuncBody where
  locals := [{ count := 2, ty := .i32 }, { count := 3, ty := .i64 }]
  body :=
    [ .local_get 0, .i32_const 1#32, .i32_lt_u
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 0, .i32_const (BitVec.ofNat 32 numHandlers), .i32_gt_u
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 24#32, .i32_gt_u
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 8#32, .i32_ge_u
    , .if_ .empty [.i32_const 0#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 4] none
    , .local_get 1, .i32_const 16#32, .i32_ge_u
    , .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
    , .local_get 1, .i32_const 24#32, .i32_ge_u
    , .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ]
    ++ zeroIrScratchLoop
    ++ [ .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
    ++ [ .i64_const (BitVec.ofNat 64 stateWords)
       , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
       , .local_get 4, .local_get 5, .local_get 6
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    ++ [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
       , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]

/-- Top-level canonical `standardPrivateLayout` Wasm compiler for pure `Seq<U64>` IR programs. -/
noncomputable def compileIRToWasmCanonPureSeq (prog : IRProg) (minLen maxLen : Nat) : WasmModule where
  types   := [wrelaEntryType, handleFrameType]
  funcs   := [0, 1]
  memory  := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }
  exports := [ { name := "memory", desc := .mem 0 }
             , { name := "handle_frame", desc := .func 1 } ]
  codes   := [compileFuncBody prog, compilePureSeqHandleFrame minLen maxLen]

/-- Top-level canonical `standardPrivateLayout` Wasm compiler for stateful transition IR programs. -/
noncomputable def compileIRToWasmCanonMachine (prog : IRProg) (stateWords numHandlers : Nat) : WasmModule where
  types   := [wrelaEntryType, handleFrameType]
  funcs   := [0, 1]
  memory  := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }
  exports := [ { name := "memory", desc := .mem 0 }
             , { name := "handle_frame", desc := .func 1 } ]
  codes   := [compileFuncBody prog, compileMachineHandleFrame stateWords numHandlers]

/-- Static 5-axis `WasmCostVec` upper bound for `compileIRToWasmCanonPureSeq prog minLen maxLen`. -/
noncomputable def canonPureSeqCostVec (prog : IRProg) (maxLen : Nat) : WasmCostVec :=
  ((({ alu := 29, mem := 3, branch := 5, call := 1 } : WasmCostVec).add
      ZERO_SCRATCH_COST).add (copyWordsCost maxLen)).add (progWasmCostVec prog)

/-- Static fuel upper bound for `compileIRToWasmCanonPureSeq prog minLen maxLen`. -/
noncomputable def canonPureSeqFuel (prog : IRProg) (maxLen : Nat) : Nat :=
  50 + ZERO_SCRATCH_STEPS + copyWordsSteps maxLen + progWasmFuelBound prog

/-- Static 5-axis `WasmCostVec` upper bound for `compileIRToWasmCanonMachine prog stateWords maxEffs`. -/
noncomputable def canonMachineCostVec (prog : IRProg) (stateWords maxEffs : Nat) : WasmCostVec :=
  ((((({ alu := 59, mem := 8, branch := 9, call := 1 } : WasmCostVec).add
      ZERO_SCRATCH_COST).add (copyWordsCost stateWords)).add
      (copyWordsCost stateWords)).add (copyWordsCost (4 * maxEffs))).add (progWasmCostVec prog)

/-- Static fuel upper bound for `compileIRToWasmCanonMachine prog stateWords maxEffs`. -/
noncomputable def canonMachineFuel (prog : IRProg) (stateWords maxEffs : Nat) : Nat :=
  100 + ZERO_SCRATCH_STEPS + copyWordsSteps stateWords + copyWordsSteps stateWords +
    copyWordsSteps (4 * maxEffs) + progWasmFuelBound prog

/-! #### 10D.1 Generic Validation & Encodability of Canonical `handle_frame` Modules -/

private theorem validateFunc_irCore_of_mem_eq (m : WasmModule) (prog : IRProg) (hwf : prog.wf)
    (ht0 : m.types[0]? = some wrelaEntryType)
    (hmemMod : m.memory = some { minPages := WASM_PAGES, maxPages := WASM_PAGES }) :
    validateFunc m 0 (compileFuncBody prog) = .ok () := by
  let f0 : CtrlFrame := { kind := .func, endTypes := [.i64], height := 0, unreachable := false }
  obtain ⟨u1, hvBody⟩ := validate_compileStmt m hmemMod prog.mode prog.body hwf.1 [] f0 [] rfl (Or.inl rfl)
  let f1 : CtrlFrame := { f0 with unreachable := u1 }
  have hmem : ∀ off, checkMemOp m (i64MemArg off) 3 = .ok () := fun _ => by
    simp [checkMemOp, hmemMod, i64MemArg]
  have hpop0 : ∀ t, ValState.popValExpect { vals := [some t], ctrls := [f1] } (some t) =
      .ok (some t, { vals := [], ctrls := [f1] }) := fun t => popValExpect_pushVal_gen [] f1 [] t (by simp [f1, f0])
  have hpop1 : ∀ t a, ValState.popValExpect { vals := [some t, a], ctrls := [f1] } (some t) =
      .ok (some t, { vals := [a], ctrls := [f1] }) := fun t a => popValExpect_pushVal_gen [a] f1 [] t (by simp [f1, f0])
  have hvEpi : validateInstrs m entryLocalTypes { vals := [], ctrls := [f1] } compileEpilogue =
      .ok { vals := [some .i64], ctrls := [f1] } := by
    simp only [compileEpilogue, validateInstrs, validateInstr, validateStore, ValState.pushVal,
      entryLocalTypes_effCount, hmem, hpop0, hpop1, bind, Except.bind, pure, Except.pure]
  have hvAll := validateInstrs_append m entryLocalTypes { vals := [], ctrls := [f0] }
    { vals := [], ctrls := [f1] } { vals := [some .i64], ctrls := [f1] }
    (compileStmt prog.mode prog.body) compileEpilogue hvBody hvEpi
  have hpopEnd : ValState.popCtrl { vals := [some .i64], ctrls := [f1] } =
      .ok (f1, { vals := [], ctrls := [] }) := by
    simp only [ValState.popCtrl, ValState.popVals, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure, f1, f0]
    rw [popValExpect_pushVal_gen [] { kind := .func, endTypes := [.i64], height := 0, unreachable := u1 } [] .i64 (by simp)]
    rfl
  unfold validateFunc
  simp only [ht0, bind, Except.bind, pure, Except.pure]
  rw [expandLocalTypes_entry]
  simp only [compileFuncBody, wrelaEntryType]
  unfold compileProgBody
  rw [show { vals := [], ctrls := [{ kind := CtrlKind.func, endTypes := [ValType.i64], height := 0, unreachable := false }] } =
        ({ vals := [], ctrls := [f0] } : ValState) from rfl, hvAll]
  dsimp only
  rw [hpopEnd]

private theorem validateFunc_pureSeqHandleFrame (m : WasmModule) (minLen maxLen : Nat)
    (htypes : m.types = [wrelaEntryType, handleFrameType])
    (hfuncs : m.funcs = [0, 1])
    (hmem : m.memory = some { minPages := WASM_PAGES, maxPages := WASM_PAGES }) :
    validateFunc m 1 (compilePureSeqHandleFrame minLen maxLen) = .ok () := by
  cases m with
  | mk ty fn mm ex cd =>
    dsimp only at htypes hfuncs hmem
    subst htypes; subst hfuncs; subst hmem
    let m' : WasmModule :=
      { types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }, exports := ex, codes := cd }
    let locs : Array ValType := #[.i32, .i32, .i32, .i32]
    let f0 : CtrlFrame := { kind := .func, endTypes := [.i32], height := 0, unreachable := false }
    let st0 : ValState := { vals := [], ctrls := [f0] }
    let st1 : ValState := { vals := [some .i32], ctrls := [f0] }
    let st2 : ValState := { vals := [some .i32, some .i32], ctrls := [f0] }
    let p1 : List Instr :=
      [ .local_get 0, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .local_get 1, .i32_const 3#32, .i32_shr_u, .local_tee 3 ]
    let p2 : List Instr :=
      [ .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .local_get 3 ]
    let p3a : List Instr :=
      [ .i32_gt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
    let p3b : List Instr := zeroIrScratchLoop
    let p3c : List Instr := copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1
    let p3d : List Instr :=
      [ .local_get 3, .i64_extend_i32_u
      , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
      , .call 0, .drop
      , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
      , .i64_store (i64MemArg CANON_OUTPUT_BASE)
      , .i32_const 8#32 ]
    have h1 : validateInstrs m' locs st0 p1 = .ok st1 := rfl
    have hc1 : validateInstrs m' locs st1 [.i32_const (BitVec.ofNat 32 minLen)] = .ok st2 := rfl
    have h2 : validateInstrs m' locs st2 p2 = .ok st1 := rfl
    have hc2 : validateInstrs m' locs st1 [.i32_const (BitVec.ofNat 32 maxLen)] = .ok st2 := rfl
    have h3a : validateInstrs m' locs st2 p3a = .ok st0 := rfl
    have h3b : validateInstrs m' locs st0 p3b = .ok st0 := rfl
    have h3c : validateInstrs m' locs st0 p3c = .ok st0 := rfl
    have h3d : validateInstrs m' locs st0 p3d = .ok st1 := rfl
    have hsplit : (compilePureSeqHandleFrame minLen maxLen).body =
        p1 ++ [.i32_const (BitVec.ofNat 32 minLen)] ++ p2 ++ [.i32_const (BitVec.ofNat 32 maxLen)] ++
        p3a ++ p3b ++ p3c ++ p3d := by
      simp [compilePureSeqHandleFrame, p1, p2, p3a, p3b, p3c, p3d, List.append_assoc]
    have hvM : validateInstrs m' locs st0 (compilePureSeqHandleFrame minLen maxLen).body = .ok st1 := by
      rw [hsplit]
      exact validateInstrs_append m' locs st0 st0 st1 _ p3d
        (validateInstrs_append m' locs st0 st0 st0 _ p3c
          (validateInstrs_append m' locs st0 st0 st0 _ p3b
            (validateInstrs_append m' locs st0 st2 st0 _ p3a
              (validateInstrs_append m' locs st0 st1 st2 _ _
                (validateInstrs_append m' locs st0 st2 st1 _ p2
                  (validateInstrs_append m' locs st0 st1 st2 p1 _ h1 hc1) h2) hc2) h3a) h3b) h3c) h3d
    unfold validateFunc
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, bind, Except.bind, pure, Except.pure]
    rw [show (compilePureSeqHandleFrame minLen maxLen).locals = [{ count := 2, ty := .i32 }] from rfl]
    rw [show expandLocalTypes handleFrameType.params [{ count := 2, ty := .i32 }] = .ok locs from rfl]
    dsimp only
    rw [show ({ types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
                memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                exports := ex, codes := cd } : WasmModule) = m' from rfl,
        show ({ vals := [], ctrls := [{ kind := .func, endTypes := handleFrameType.results, height := 0, unreachable := false }] } : ValState) = st0 from rfl,
        hvM]
    rfl

private theorem validateFunc_machineHandleFrame (m : WasmModule) (stateWords numHandlers : Nat)
    (htypes : m.types = [wrelaEntryType, handleFrameType])
    (hfuncs : m.funcs = [0, 1])
    (hmem : m.memory = some { minPages := WASM_PAGES, maxPages := WASM_PAGES }) :
    validateFunc m 1 (compileMachineHandleFrame stateWords numHandlers) = .ok () := by
  cases m with
  | mk ty fn mm ex cd =>
    dsimp only at htypes hfuncs hmem
    subst htypes; subst hfuncs; subst hmem
    let m' : WasmModule :=
      { types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES }, exports := ex, codes := cd }
    let locs : Array ValType := #[.i32, .i32, .i32, .i32, .i64, .i64, .i64]
    let f0 : CtrlFrame := { kind := .func, endTypes := [.i32], height := 0, unreachable := false }
    let st0 : ValState := { vals := [], ctrls := [f0] }
    let stI32 : ValState := { vals := [some .i32], ctrls := [f0] }
    let stI32_2 : ValState := { vals := [some .i32, some .i32], ctrls := [f0] }
    let stI64 : ValState := { vals := [some .i64], ctrls := [f0] }
    let p1 : List Instr :=
      [ .local_get 0, .i32_const 1#32, .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 0 ]
    let p2a : List Instr :=
      [ .i32_gt_u
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .local_get 1, .i32_const 24#32, .i32_gt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
    let p2b : List Instr :=
      [ .local_get 1, .i32_const 8#32, .i32_ge_u
      , .if_ .empty [.i32_const 0#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 4] none
      , .local_get 1, .i32_const 16#32, .i32_ge_u
      , .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
      , .local_get 1, .i32_const 24#32, .i32_ge_u
      , .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ]
    let p2c : List Instr := zeroIrScratchLoop
    let p3 : List Instr :=
      [.local_set 3] ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
    let p4 : List Instr :=
      [ .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
      , .local_get 4, .local_get 5, .local_get 6
      , .call 0, .drop
      , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none ]
    let p5a : List Instr := [.local_set 3] ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    let p5b : List Instr :=
      [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
      , .i64_store (i64MemArg CANON_OUTPUT_BASE)
      , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
      , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    let p5c : List Instr := copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    let p5d : List Instr := [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
    have h1 : validateInstrs m' locs st0 p1 = .ok stI32 := rfl
    have hc1 : validateInstrs m' locs stI32 [.i32_const (BitVec.ofNat 32 numHandlers)] = .ok stI32_2 := rfl
    have h2a : validateInstrs m' locs stI32_2 p2a = .ok st0 := rfl
    have h2b : validateInstrs m' locs st0 p2b = .ok st0 := rfl
    have h2c : validateInstrs m' locs st0 p2c = .ok st0 := rfl
    have hc2 : validateInstrs m' locs st0 [.i32_const (BitVec.ofNat 32 (stateWords * 8))] = .ok stI32 := rfl
    have h3 : validateInstrs m' locs stI32 p3 = .ok st0 := rfl
    have hc3 : validateInstrs m' locs st0 [.i64_const (BitVec.ofNat 64 stateWords)] = .ok stI64 := rfl
    have h4 : validateInstrs m' locs stI64 p4 = .ok st0 := rfl
    have hc4 : validateInstrs m' locs st0 [.i32_const (BitVec.ofNat 32 (stateWords * 8))] = .ok stI32 := rfl
    have h5a : validateInstrs m' locs stI32 p5a = .ok st0 := rfl
    have h5b : validateInstrs m' locs st0 p5b = .ok st0 := rfl
    have h5c : validateInstrs m' locs st0 p5c = .ok st0 := rfl
    have h5d : validateInstrs m' locs st0 p5d = .ok stI32 := rfl
    have hsplit : (compileMachineHandleFrame stateWords numHandlers).body =
        p1 ++ [.i32_const (BitVec.ofNat 32 numHandlers)] ++ p2a ++ p2b ++ p2c ++
        [.i32_const (BitVec.ofNat 32 (stateWords * 8))] ++ p3 ++
        [.i64_const (BitVec.ofNat 64 stateWords)] ++ p4 ++
        [.i32_const (BitVec.ofNat 32 (stateWords * 8))] ++ p5a ++ p5b ++ p5c ++ p5d := by
      simp [compileMachineHandleFrame, p1, p2a, p2b, p2c, p3, p4, p5a, p5b, p5c, p5d, List.append_assoc]
    have hvM : validateInstrs m' locs st0 (compileMachineHandleFrame stateWords numHandlers).body = .ok stI32 := by
      rw [hsplit]
      exact validateInstrs_append m' locs st0 st0 stI32 _ p5d
        (validateInstrs_append m' locs st0 st0 st0 _ p5c
          (validateInstrs_append m' locs st0 st0 st0 _ p5b
            (validateInstrs_append m' locs st0 stI32 st0 _ p5a
              (validateInstrs_append m' locs st0 st0 stI32 _ _
                (validateInstrs_append m' locs st0 stI64 st0 _ p4
                  (validateInstrs_append m' locs st0 st0 stI64 _ _
                    (validateInstrs_append m' locs st0 stI32 st0 _ p3
                      (validateInstrs_append m' locs st0 st0 stI32 _ _
                        (validateInstrs_append m' locs st0 st0 st0 _ p2c
                          (validateInstrs_append m' locs st0 st0 st0 _ p2b
                            (validateInstrs_append m' locs st0 stI32_2 st0 _ p2a
                              (validateInstrs_append m' locs st0 stI32 stI32_2 p1 _ h1 hc1) h2a) h2b) h2c) hc2) h3) hc3) h4) hc4) h5a) h5b) h5c) h5d
    unfold validateFunc
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, bind, Except.bind, pure, Except.pure]
    rw [show (compileMachineHandleFrame stateWords numHandlers).locals =
          [{ count := 2, ty := .i32 }, { count := 3, ty := .i64 }] from rfl]
    rw [show expandLocalTypes handleFrameType.params
          [{ count := 2, ty := .i32 }, { count := 3, ty := .i64 }] = .ok locs from rfl]
    dsimp only
    rw [show ({ types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
                memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                exports := ex, codes := cd } : WasmModule) = m' from rfl,
        show ({ vals := [], ctrls := [{ kind := .func, endTypes := handleFrameType.results, height := 0, unreachable := false }] } : ValState) = st0 from rfl,
        hvM]
    rfl

private theorem zeroIrScratchLoop_encodable : InstrsEncodable zeroIrScratchLoop := by
  simp [zeroIrScratchLoop, InstrsEncodable, Instr.Encodable, i64MemArg,
    WASM_IN_BASE, WASM_OUT_BASE, WASM_SCRATCH_BASE]

private theorem copyWordsLoop_encodable (srcBase dstBase lenLocal : Nat)
    (hs : srcBase < 2 ^ 32) (hd : dstBase < 2 ^ 32) (hl : lenLocal < 2 ^ 32) :
    InstrsEncodable (copyWordsLoop srcBase dstBase lenLocal) := by
  simp [copyWordsLoop, InstrsEncodable, Instr.Encodable, i64MemArg, hs, hd, hl]

private theorem zeroIrScratchLoop_encodeLen : (encodeInstrs zeroIrScratchLoop).length < 256 := by
  simp only [zeroIrScratchLoop, encodeInstrs, encodeInstr, encodeBlockType,
    List.length_append, List.length_cons, List.length_nil]
  have := encodeI32Leb_len_le 0#32; have := encodeI32Leb_len_le 8#32; have := encodeI32Leb_len_le 8192#32
  have := encodeI64Leb_len_le 0#64
  have := encodeU32Leb_len_le_5 1; have := encodeU32Leb_len_le_5 2
  have := encodeMemArg_len_le (i64MemArg WASM_IN_BASE)
  have := encodeMemArg_len_le (i64MemArg WASM_OUT_BASE)
  have := encodeMemArg_len_le (i64MemArg WASM_SCRATCH_BASE)
  omega

private theorem copyWordsLoop_encodeLen (srcBase dstBase lenLocal : Nat) :
    (encodeInstrs (copyWordsLoop srcBase dstBase lenLocal)).length < 128 := by
  simp only [copyWordsLoop, encodeInstrs, encodeInstr, encodeBlockType,
    List.length_append, List.length_cons, List.length_nil]
  have := encodeI32Leb_len_le 0#32; have := encodeI32Leb_len_le 8#32
  have := encodeU32Leb_len_le_5 1; have := encodeU32Leb_len_le_5 2; have := encodeU32Leb_len_le_5 lenLocal
  have := encodeMemArg_len_le (i64MemArg srcBase)
  have := encodeMemArg_len_le (i64MemArg dstBase)
  omega

private theorem pureSeqHandleFrame_encodable (minLen maxLen : Nat) :
    (compilePureSeqHandleFrame minLen maxLen).Encodable ∧
    (encodeFuncBodyPayload (compilePureSeqHandleFrame minLen maxLen)).length < 1024 := by
  have h1 : (compilePureSeqHandleFrame minLen maxLen).locals.length < 2 ^ 32 := by
    simp [compilePureSeqHandleFrame]
  have h2 : ∀ d ∈ (compilePureSeqHandleFrame minLen maxLen).locals, d.count < 2 ^ 32 := by
    intro d hd; simp [compilePureSeqHandleFrame] at hd; subst hd; decide
  have h3 : InstrsEncodable (compilePureSeqHandleFrame minLen maxLen).body := by
    unfold compilePureSeqHandleFrame
    refine instrsEncodable_append (instrsEncodable_append (instrsEncodable_append ?_ zeroIrScratchLoop_encodable)
      (copyWordsLoop_encodable CANON_INPUT_BASE WASM_IN_BASE 1 (by decide) (by decide) (by decide))) ?_
    · simp [InstrsEncodable, Instr.Encodable]
    · simp [InstrsEncodable, Instr.Encodable, i64MemArg, WASM_RET_BASE, CANON_OUTPUT_BASE]
  have hlen : (encodeFuncBodyPayload (compilePureSeqHandleFrame minLen maxLen)).length < 1024 := by
    let p1 : List Instr :=
      [ .local_get 0, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .local_get 1, .i32_const 3#32, .i32_shr_u, .local_tee 3 ]
    let p2 : List Instr :=
      [ .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .local_get 3 ]
    let p3a : List Instr :=
      [ .i32_gt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
    let p3d : List Instr :=
      [ .local_get 3, .i64_extend_i32_u
      , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
      , .call 0, .drop
      , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
      , .i64_store (i64MemArg CANON_OUTPUT_BASE)
      , .i32_const 8#32 ]
    have hsplit : (compilePureSeqHandleFrame minLen maxLen).body =
        p1 ++ [.i32_const (BitVec.ofNat 32 minLen)] ++ p2 ++ [.i32_const (BitVec.ofNat 32 maxLen)] ++
        p3a ++ zeroIrScratchLoop ++ copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1 ++ p3d := by
      simp [compilePureSeqHandleFrame, p1, p2, p3a, p3d, List.append_assoc]
    have hlocsLen : (encodeVec encodeLocalDecl [{ count := 2, ty := ValType.i32 }]).length < 16 := by decide
    have hp1 : (encodeInstrs p1).length < 128 := by decide
    have hp2 : (encodeInstrs p2).length < 64 := by decide
    have hp3a : (encodeInstrs p3a).length < 64 := by decide
    have hp3d : (encodeInstrs p3d).length < 128 := by
      simp only [p3d, encodeInstrs, encodeInstr, encodeBlockType, List.length_append, List.length_cons, List.length_nil]
      have := encodeU32Leb_len_le_5 0; have := encodeU32Leb_len_le_5 3
      have := encodeI32Leb_len_le 0#32; have := encodeI32Leb_len_le 8#32; have := encodeI32Leb_len_le 0xFFFFFFFF#32
      have := encodeI64Leb_len_le 0#64
      have := encodeMemArg_len_le (i64MemArg WASM_RET_BASE)
      have := encodeMemArg_len_le (i64MemArg (WASM_RET_BASE + 8))
      have := encodeMemArg_len_le (i64MemArg CANON_OUTPUT_BASE)
      omega
    have hz := zeroIrScratchLoop_encodeLen
    have hcp := copyWordsLoop_encodeLen CANON_INPUT_BASE WASM_IN_BASE 1
    have hc1 := encodeI32Leb_len_le (BitVec.ofNat 32 minLen)
    have hc2 := encodeI32Leb_len_le (BitVec.ofNat 32 maxLen)
    unfold encodeFuncBodyPayload
    rw [hsplit]
    simp only [compilePureSeqHandleFrame, List.length_append, List.length_cons, List.length_nil,
      encodeInstrs_append_len, encodeInstrs, encodeInstr]
    omega
  exact ⟨⟨h1, h2, h3, by omega⟩, hlen⟩

private theorem machineHandleFrame_encodable (stateWords numHandlers : Nat) :
    (compileMachineHandleFrame stateWords numHandlers).Encodable ∧
    (encodeFuncBodyPayload (compileMachineHandleFrame stateWords numHandlers)).length < 1536 := by
  have h1 : (compileMachineHandleFrame stateWords numHandlers).locals.length < 2 ^ 32 := by
    simp [compileMachineHandleFrame]
  have h2 : ∀ d ∈ (compileMachineHandleFrame stateWords numHandlers).locals, d.count < 2 ^ 32 := by
    intro d hd; simp [compileMachineHandleFrame] at hd; rcases hd with rfl | rfl <;> decide
  have h3 : InstrsEncodable (compileMachineHandleFrame stateWords numHandlers).body := by
    unfold compileMachineHandleFrame
    refine instrsEncodable_append (instrsEncodable_append (instrsEncodable_append (instrsEncodable_append
      (instrsEncodable_append (instrsEncodable_append (instrsEncodable_append (instrsEncodable_append
        ?_ zeroIrScratchLoop_encodable) ?_)
        (copyWordsLoop_encodable CANON_STATE_BASE WASM_IN_BASE 3 (by decide) (by decide) (by decide))) ?_)
        (copyWordsLoop_encodable WASM_OUT_BASE CANON_STATE_BASE 3 (by decide) (by decide) (by decide))) ?_)
        (copyWordsLoop_encodable WASM_EFFECT_BASE CANON_EFFECT_BASE 3 (by decide) (by decide) (by decide))) ?_
    · simp [InstrsEncodable, Instr.Encodable, i64MemArg, CANON_INPUT_BASE]
    · simp [InstrsEncodable, Instr.Encodable]
    · simp [InstrsEncodable, Instr.Encodable, i64MemArg, WASM_RET_BASE]
    · simp [InstrsEncodable, Instr.Encodable, i64MemArg, WASM_RET_BASE, CANON_OUTPUT_BASE]
    · simp [InstrsEncodable, Instr.Encodable]
  have hlen : (encodeFuncBodyPayload (compileMachineHandleFrame stateWords numHandlers)).length < 1536 := by
    let p1 : List Instr :=
      [ .local_get 0, .i32_const 1#32, .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 0 ]
    let p2a : List Instr :=
      [ .i32_gt_u
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .local_get 1, .i32_const 24#32, .i32_gt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
    let p2b : List Instr :=
      [ .local_get 1, .i32_const 8#32, .i32_ge_u
      , .if_ .empty [.i32_const 0#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 4] none
      , .local_get 1, .i32_const 16#32, .i32_ge_u
      , .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
      , .local_get 1, .i32_const 24#32, .i32_ge_u
      , .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ]
    let p4 : List Instr :=
      [ .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
      , .local_get 4, .local_get 5, .local_get 6
      , .call 0, .drop
      , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none ]
    let p5b : List Instr :=
      [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
      , .i64_store (i64MemArg CANON_OUTPUT_BASE)
      , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
      , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    let p5d : List Instr := [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
    have hsplit : (compileMachineHandleFrame stateWords numHandlers).body =
        p1 ++ [.i32_const (BitVec.ofNat 32 numHandlers)] ++ p2a ++ p2b ++ zeroIrScratchLoop ++
        [.i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3] ++
        copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3 ++
        [.i64_const (BitVec.ofNat 64 stateWords)] ++ p4 ++
        [.i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3] ++
        copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3 ++ p5b ++
        copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3 ++ p5d := by
      simp [compileMachineHandleFrame, p1, p2a, p2b, p4, p5b, p5d, List.append_assoc]
    have hlocsLen : (encodeVec encodeLocalDecl [{ count := 2, ty := ValType.i32 }, { count := 3, ty := ValType.i64 }]).length < 16 := by decide
    have hp1 : (encodeInstrs p1).length < 64 := by decide
    have hp2a : (encodeInstrs p2a).length < 128 := by decide
    have hp2b : (encodeInstrs p2b).length < 128 := by
      simp only [p2b, encodeInstrs, encodeInstr, encodeBlockType, List.length_append, List.length_cons, List.length_nil]
      have := encodeU32Leb_len_le_5 1; have := encodeU32Leb_len_le_5 4; have := encodeU32Leb_len_le_5 5; have := encodeU32Leb_len_le_5 6
      have := encodeI32Leb_len_le 0#32; have := encodeI32Leb_len_le 8#32; have := encodeI32Leb_len_le 16#32; have := encodeI32Leb_len_le 24#32
      have := encodeMemArg_len_le (i64MemArg CANON_INPUT_BASE)
      omega
    have hp4 : (encodeInstrs p4).length < 128 := by
      simp only [p4, encodeInstrs, encodeInstr, encodeBlockType, List.length_append, List.length_cons, List.length_nil]
      have := encodeU32Leb_len_le_5 0; have := encodeU32Leb_len_le_5 4; have := encodeU32Leb_len_le_5 5; have := encodeU32Leb_len_le_5 6
      have := encodeI32Leb_len_le 0#32; have := encodeI32Leb_len_le 1#32; have := encodeI32Leb_len_le 0xFFFFFFFF#32
      have := encodeMemArg_len_le (i64MemArg WASM_RET_BASE)
      omega
    have hp5b : (encodeInstrs p5b).length < 128 := by
      simp only [p5b, encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil]
      have := encodeU32Leb_len_le_5 3
      have := encodeI32Leb_len_le 0#32; have := encodeI32Leb_len_le 5#32
      have := encodeMemArg_len_le (i64MemArg (WASM_RET_BASE + 8))
      have := encodeMemArg_len_le (i64MemArg (WASM_RET_BASE + 16))
      have := encodeMemArg_len_le (i64MemArg CANON_OUTPUT_BASE)
      omega
    have hp5d : (encodeInstrs p5d).length < 64 := by decide
    have hz := zeroIrScratchLoop_encodeLen
    have hcp1 := copyWordsLoop_encodeLen CANON_STATE_BASE WASM_IN_BASE 3
    have hcp2 := copyWordsLoop_encodeLen WASM_OUT_BASE CANON_STATE_BASE 3
    have hcp3 := copyWordsLoop_encodeLen WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    have hc1 := encodeI32Leb_len_le (BitVec.ofNat 32 numHandlers)
    have hc2 := encodeI32Leb_len_le (BitVec.ofNat 32 (stateWords * 8))
    have hc3 := encodeI64Leb_len_le (BitVec.ofNat 64 stateWords)
    have hl3 := encodeU32Leb_len_le_5 3
    unfold encodeFuncBodyPayload
    rw [hsplit]
    simp only [compileMachineHandleFrame, List.length_append, List.length_cons, List.length_nil,
      encodeInstrs_append_len, encodeInstrs, encodeInstr]
    omega
  exact ⟨⟨h1, h2, h3, by omega⟩, hlen⟩

/-- Generic `validatePrivateApp` theorem for `compileIRToWasmCanonPureSeq`. -/
theorem compileIRToWasmCanonPureSeq_validatePrivateApp (prog : IRProg) (hwf : prog.wf)
    (minLen maxLen : Nat)
    (hpayLen : (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 2048)
    (c : WasmAppContract) (expD : List UInt8)
    (hprof : c.profile = .wasm_int_private)
    (hlay : c.layout = standardPrivateLayout)
    (hentry : c.entryName = "handle_frame")
    (hsig : c.entrySig = .i32PairToI32)
    (hdig : c.expectedDigest = some expD) :
    validatePrivateApp c (encodeModule (compileIRToWasmCanonPureSeq prog minLen maxLen)) (some expD) =
      .ok ⟨compileIRToWasmCanonPureSeq prog minLen maxLen⟩ := by
  let m := compileIRToWasmCanonPureSeq prog minLen maxLen
  have hfb0Enc : (compileFuncBody prog).Encodable := by
    refine ⟨by simp [compileFuncBody], ?_, ?_, by omega⟩
    · intro d hd; simp [compileFuncBody] at hd; rcases hd with rfl | rfl <;> decide
    · exact instrsEncodable_append (compileStmt_encodable prog.mode hwf.1) compileEpilogue_encodable
  obtain ⟨hfb1Enc, hfb1Len⟩ := pureSeqHandleFrame_encodable minLen maxLen
  have hcodeVecLen : (encodeVec encodeFuncBody m.codes).length < 2 ^ 32 := by
    simp only [m, compileIRToWasmCanonPureSeq, encodeVec, encodeFuncBody,
      List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    have h0 := encodeU32Leb_len_le_5 (0 + 1 + 1)
    have h1 := encodeU32Leb_len_le_5 (encodeFuncBodyPayload (compileFuncBody prog)).length
    have h2 := encodeU32Leb_len_le_5 (encodeFuncBodyPayload (compilePureSeqHandleFrame minLen maxLen)).length
    omega
  have hexpSecLen : (encodeVec encodeExport m.exports).length < 2 ^ 32 := by
    simp only [m, compileIRToWasmCanonPureSeq, encodeVec, encodeExport, encodeName,
      List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, string_utf8_len_eq]
    have hm : "memory".utf8ByteSize = 6 := by decide
    have hh : "handle_frame".utf8ByteSize = 12 := by decide
    rw [hm, hh]
    have := encodeU32Leb_len_le_5 (0 + 1 + 1); have := encodeU32Leb_len_le_5 6
    have := encodeU32Leb_len_le_5 0; have := encodeU32Leb_len_le_5 12; have := encodeU32Leb_len_le_5 1
    omega
  have hmEnc : m.Encodable := by
    refine ⟨by simp [m, compileIRToWasmCanonPureSeq], ?_,
      by simp [m, compileIRToWasmCanonPureSeq, wrelaEntryType, handleFrameType, encodeVec, encodeFuncType, encodeU32Leb, encodeU32LebGo, encodeValType],
      by simp [m, compileIRToWasmCanonPureSeq], ?_,
      by simp [m, compileIRToWasmCanonPureSeq, encodeVec, encodeU32Leb, encodeU32LebGo],
      ?_, by simp [m, compileIRToWasmCanonPureSeq], ?_, hexpSecLen,
      by simp [m, compileIRToWasmCanonPureSeq], ?_, hcodeVecLen⟩
    · intro ft hft; simp [m, compileIRToWasmCanonPureSeq] at hft; rcases hft with rfl | rfl <;> decide
    · intro f hf; simp [m, compileIRToWasmCanonPureSeq] at hf; rcases hf with rfl | rfl <;> decide
    · intro lim hlim; simp [m, compileIRToWasmCanonPureSeq] at hlim; subst hlim; decide
    · intro e he
      simp [m, compileIRToWasmCanonPureSeq] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [string_utf8_len_eq]; decide, by decide, string_utf8_roundtrip "memory"⟩
      · exact ⟨by rw [string_utf8_len_eq]; decide, by decide, string_utf8_roundtrip "handle_frame"⟩
    · intro fb hfb; simp [m, compileIRToWasmCanonPureSeq] at hfb; rcases hfb with rfl | rfl
      · exact hfb0Enc
      · exact hfb1Enc
  have hdec : decodeModule (encodeModule m) = .ok m := decodeModule_encodeModule m hmEnc
  have hv0 : validateFunc m 0 (compileFuncBody prog) = .ok () :=
    validateFunc_irCore_of_mem_eq m prog hwf rfl rfl
  have hv1 : validateFunc m 1 (compilePureSeqHandleFrame minLen maxLen) = .ok () :=
    validateFunc_pureSeqHandleFrame m minLen maxLen rfl rfl rfl
  have hval : validateModule m = .ok ⟨m⟩ := by
    unfold validateModule
    simp only [m, compileIRToWasmCanonPureSeq, MAX_WASM_PAGES, checkUniqueExports, validateExport,
      validateFuncList, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, List.forIn_cons, List.forIn_nil, List.contains_nil, List.contains_cons, beq_iff_eq,
      show ¬ (2 ≤ (0 : Nat)) by decide, show ¬ (2 ≤ (1 : Nat)) by decide,
      show ¬ (WASM_PAGES > WASM_PAGES) by decide, show ¬ (WASM_PAGES > 1024) by decide,
      show ¬ ("handle_frame" = "memory") by decide, Bool.or_false,
      show ((0 : Nat) == 0 && (some { minPages := WASM_PAGES, maxPages := WASM_PAGES } : Option MemLimits).isSome) = true by decide,
      show (1 : Nat) < 2 by decide, bind, Except.bind, pure, Except.pure]
    rw [show validateFunc
          { types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
            memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
            exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
            codes := [compileFuncBody prog, compilePureSeqHandleFrame minLen maxLen] }
          0 (compileFuncBody prog) = .ok () from hv0,
        show validateFunc
          { types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
            memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
            exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
            codes := [compileFuncBody prog, compilePureSeqHandleFrame minLen maxLen] }
          1 (compilePureSeqHandleFrame minLen maxLen) = .ok () from hv1]
  have hallow : checkAllowedAppExports "handle_frame"
      [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }] = Except.ok () := rfl
  unfold validatePrivateApp validatePrivateAppBody
  rw [hprof, hlay, hentry, hsig, hdig]
  dsimp only
  rw [show standardPrivateLayout.checkValid = true from by decide]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  change (match decodeModule (encodeModule m) with
          | Except.error e => Except.error (.decodeFailed e)
          | Except.ok m0 =>
            match validateModule m0 with
            | Except.error e => Except.error (.validateFailed e)
            | Except.ok vm =>
              match m0.memory with
              | none => Except.error .missingMemory
              | some lim =>
                if lim.minPages ≠ standardPrivateLayout.pages ∨ lim.maxPages ≠ standardPrivateLayout.pages then
                  Except.error (.memoryPagesMismatch standardPrivateLayout.pages lim.minPages lim.maxPages)
                else
                  match checkAllowedAppExports "handle_frame" m0.exports with
                  | Except.error e => Except.error e
                  | Except.ok () =>
                    match m0.exports.find? (fun e => e.name == "memory") with
                    | some { desc := .mem 0, .. } =>
                      match findExportedFunc m0 "handle_frame" with
                      | none => Except.error (.missingEntryExport "handle_frame")
                      | some fidx =>
                        match funcTypeOf? m0 fidx with
                        | none => Except.error (.missingEntryExport "handle_frame")
                        | some actualTy =>
                          if actualTy ≠ WasmEntrySig.i32PairToI32.toFuncType then
                            Except.error (.wrongEntrySignature WasmEntrySig.i32PairToI32.toFuncType actualTy)
                          else Except.ok vm
                    | _ => Except.error .missingMemoryExport) = Except.ok ⟨m⟩
  rw [hdec]; dsimp only; rw [hval]; dsimp only
  simp only [m, compileIRToWasmCanonPureSeq, hallow,
    show standardPrivateLayout.pages = WASM_PAGES from by decide,
    findExportedFunc, funcTypeOf?, WasmEntrySig.toFuncType, handleFrameType, List.find?,
    beq_self_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  rfl

/-- Generic `validatePrivateApp` theorem for `compileIRToWasmCanonMachine`. -/
theorem compileIRToWasmCanonMachine_validatePrivateApp (prog : IRProg) (hwf : prog.wf)
    (stateWords numHandlers : Nat)
    (hpayLen : (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 2048)
    (c : WasmAppContract) (expD : List UInt8)
    (hprof : c.profile = .wasm_int_private)
    (hlay : c.layout = standardPrivateLayout)
    (hentry : c.entryName = "handle_frame")
    (hsig : c.entrySig = .i32PairToI32)
    (hdig : c.expectedDigest = some expD) :
    validatePrivateApp c (encodeModule (compileIRToWasmCanonMachine prog stateWords numHandlers)) (some expD) =
      .ok ⟨compileIRToWasmCanonMachine prog stateWords numHandlers⟩ := by
  let m := compileIRToWasmCanonMachine prog stateWords numHandlers
  have hfb0Enc : (compileFuncBody prog).Encodable := by
    refine ⟨by simp [compileFuncBody], ?_, ?_, by omega⟩
    · intro d hd; simp [compileFuncBody] at hd; rcases hd with rfl | rfl <;> decide
    · exact instrsEncodable_append (compileStmt_encodable prog.mode hwf.1) compileEpilogue_encodable
  obtain ⟨hfb1Enc, hfb1Len⟩ := machineHandleFrame_encodable stateWords numHandlers
  have hcodeVecLen : (encodeVec encodeFuncBody m.codes).length < 2 ^ 32 := by
    simp only [m, compileIRToWasmCanonMachine, encodeVec, encodeFuncBody,
      List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    have h0 := encodeU32Leb_len_le_5 (0 + 1 + 1)
    have h1 := encodeU32Leb_len_le_5 (encodeFuncBodyPayload (compileFuncBody prog)).length
    have h2 := encodeU32Leb_len_le_5 (encodeFuncBodyPayload (compileMachineHandleFrame stateWords numHandlers)).length
    omega
  have hexpSecLen : (encodeVec encodeExport m.exports).length < 2 ^ 32 := by
    simp only [m, compileIRToWasmCanonMachine, encodeVec, encodeExport, encodeName,
      List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, string_utf8_len_eq]
    have hm : "memory".utf8ByteSize = 6 := by decide
    have hh : "handle_frame".utf8ByteSize = 12 := by decide
    rw [hm, hh]
    have := encodeU32Leb_len_le_5 (0 + 1 + 1); have := encodeU32Leb_len_le_5 6
    have := encodeU32Leb_len_le_5 0; have := encodeU32Leb_len_le_5 12; have := encodeU32Leb_len_le_5 1
    omega
  have hmEnc : m.Encodable := by
    refine ⟨by simp [m, compileIRToWasmCanonMachine], ?_,
      by simp [m, compileIRToWasmCanonMachine, wrelaEntryType, handleFrameType, encodeVec, encodeFuncType, encodeU32Leb, encodeU32LebGo, encodeValType],
      by simp [m, compileIRToWasmCanonMachine], ?_,
      by simp [m, compileIRToWasmCanonMachine, encodeVec, encodeU32Leb, encodeU32LebGo],
      ?_, by simp [m, compileIRToWasmCanonMachine], ?_, hexpSecLen,
      by simp [m, compileIRToWasmCanonMachine], ?_, hcodeVecLen⟩
    · intro ft hft; simp [m, compileIRToWasmCanonMachine] at hft; rcases hft with rfl | rfl <;> decide
    · intro f hf; simp [m, compileIRToWasmCanonMachine] at hf; rcases hf with rfl | rfl <;> decide
    · intro lim hlim; simp [m, compileIRToWasmCanonMachine] at hlim; subst hlim; decide
    · intro e he
      simp [m, compileIRToWasmCanonMachine] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [string_utf8_len_eq]; decide, by decide, string_utf8_roundtrip "memory"⟩
      · exact ⟨by rw [string_utf8_len_eq]; decide, by decide, string_utf8_roundtrip "handle_frame"⟩
    · intro fb hfb; simp [m, compileIRToWasmCanonMachine] at hfb; rcases hfb with rfl | rfl
      · exact hfb0Enc
      · exact hfb1Enc
  have hdec : decodeModule (encodeModule m) = .ok m := decodeModule_encodeModule m hmEnc
  have hv0 : validateFunc m 0 (compileFuncBody prog) = .ok () :=
    validateFunc_irCore_of_mem_eq m prog hwf rfl rfl
  have hv1 : validateFunc m 1 (compileMachineHandleFrame stateWords numHandlers) = .ok () :=
    validateFunc_machineHandleFrame m stateWords numHandlers rfl rfl rfl
  have hval : validateModule m = .ok ⟨m⟩ := by
    unfold validateModule
    simp only [m, compileIRToWasmCanonMachine, MAX_WASM_PAGES, checkUniqueExports, validateExport,
      validateFuncList, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, List.forIn_cons, List.forIn_nil, List.contains_nil, List.contains_cons, beq_iff_eq,
      show ¬ (2 ≤ (0 : Nat)) by decide, show ¬ (2 ≤ (1 : Nat)) by decide,
      show ¬ (WASM_PAGES > WASM_PAGES) by decide, show ¬ (WASM_PAGES > 1024) by decide,
      show ¬ ("handle_frame" = "memory") by decide, Bool.or_false,
      show ((0 : Nat) == 0 && (some { minPages := WASM_PAGES, maxPages := WASM_PAGES } : Option MemLimits).isSome) = true by decide,
      show (1 : Nat) < 2 by decide, bind, Except.bind, pure, Except.pure]
    rw [show validateFunc
          { types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
            memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
            exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
            codes := [compileFuncBody prog, compileMachineHandleFrame stateWords numHandlers] }
          0 (compileFuncBody prog) = .ok () from hv0,
        show validateFunc
          { types := [wrelaEntryType, handleFrameType], funcs := [0, 1],
            memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
            exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
            codes := [compileFuncBody prog, compileMachineHandleFrame stateWords numHandlers] }
          1 (compileMachineHandleFrame stateWords numHandlers) = .ok () from hv1]
  have hallow : checkAllowedAppExports "handle_frame"
      [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }] = Except.ok () := rfl
  unfold validatePrivateApp validatePrivateAppBody
  rw [hprof, hlay, hentry, hsig, hdig]
  dsimp only
  rw [show standardPrivateLayout.checkValid = true from by decide]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  change (match decodeModule (encodeModule m) with
          | Except.error e => Except.error (.decodeFailed e)
          | Except.ok m0 =>
            match validateModule m0 with
            | Except.error e => Except.error (.validateFailed e)
            | Except.ok vm =>
              match m0.memory with
              | none => Except.error .missingMemory
              | some lim =>
                if lim.minPages ≠ standardPrivateLayout.pages ∨ lim.maxPages ≠ standardPrivateLayout.pages then
                  Except.error (.memoryPagesMismatch standardPrivateLayout.pages lim.minPages lim.maxPages)
                else
                  match checkAllowedAppExports "handle_frame" m0.exports with
                  | Except.error e => Except.error e
                  | Except.ok () =>
                    match m0.exports.find? (fun e => e.name == "memory") with
                    | some { desc := .mem 0, .. } =>
                      match findExportedFunc m0 "handle_frame" with
                      | none => Except.error (.missingEntryExport "handle_frame")
                      | some fidx =>
                        match funcTypeOf? m0 fidx with
                        | none => Except.error (.missingEntryExport "handle_frame")
                        | some actualTy =>
                          if actualTy ≠ WasmEntrySig.i32PairToI32.toFuncType then
                            Except.error (.wrongEntrySignature WasmEntrySig.i32PairToI32.toFuncType actualTy)
                          else Except.ok vm
                    | _ => Except.error .missingMemoryExport) = Except.ok ⟨m⟩
  rw [hdec]; dsimp only; rw [hval]; dsimp only
  simp only [m, compileIRToWasmCanonMachine, hallow,
    show standardPrivateLayout.pages = WASM_PAGES from by decide,
    findExportedFunc, funcTypeOf?, WasmEntrySig.toFuncType, handleFrameType, List.find?,
    beq_self_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  rfl

/-! #### 10D.2 Single-Step `.call 0` & `StepsHalt` -> `execModule` Bridges -/

private theorem step_call_irCore (m : WasmModule) (prog : IRProg) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame)
    (a0 a1 a2 a3 a4 : U64) (vs : List Val) (cont : List Instr)
    (hft0 : funcTypeOf? m 0 = some wrelaEntryType)
    (hcd0 : m.codes[0]? = some (compileFuncBody prog)) :
    stepWasmObs m
      { mem, cost,
        frames := [{ cf with labels := { lf with vals := .i64 a4 :: .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: vs,
                                                 rest := .call 0 :: cont } :: restL }] } =
      .cont
        { mem, cost := cost.add { call := 1 },
          frames :=
            [{ locals := ([Val.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] ++
                          List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
               resultArity := 1
               labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] },
             { cf with labels := { lf with vals := vs, rest := cont } :: restL }] }
        [.call 0] := by
  have hge : ¬ (vs.length + 1 + 1 + 1 + 1 + 1 < 5) := by omega
  simp [stepWasmObs, hft0, hcd0, wrelaEntryType, compileFuncBody, MAX_CALL_DEPTH, Val.default, hge]

private theorem stepsHalt_to_runWasmObsAux {m : WasmModule} {n : Nat} {st : ExecState}
    {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {obs : List WasmObsEvent}
    (hh : StepsHalt m n st vals memF costF obs) (fuel : Nat) (hf : n ≤ fuel) (revObs : List WasmObsEvent) :
    ∃ tr, runWasmObsAux m fuel st revObs = .ok vals memF costF tr := by
  induction hh generalizing fuel revObs with
  | @halt st0 vals0 mem0 cost0 ev0 hs =>
    cases fuel with
    | zero => omega
    | succ f' => exact ⟨revObs.reverse ++ ev0, by unfold runWasmObsAux; simp [hs]⟩
  | @step n0 st0 st1 vals0 mem0 cost0 e1 e2 hs _ ih =>
    cases fuel with
    | zero => omega
    | succ f' =>
      obtain ⟨tr, htr⟩ := ih f' (by omega) (e1.reverse ++ revObs)
      exact ⟨tr, by unfold runWasmObsAux; simp [hs, htr]⟩

private theorem execModule_of_stepsHalt {m : WasmModule} {exportName : String} {fidx : Nat}
    {args : List Val} {initMem : WasmMem} {st0 : ExecState} {n fuel : Nat}
    {vals : List Val} {memF : WasmMem} {costF : WasmCostVec} {obs : List WasmObsEvent}
    (hexp : findExportedFunc m exportName = some fidx)
    (hinit : initExecState m fidx args initMem = some st0)
    (hh : StepsHalt m n st0 vals memF costF obs) (hf : n ≤ fuel) :
    execModule m exportName args initMem fuel = .ok vals memF costF := by
  obtain ⟨tr, htr⟩ := stepsHalt_to_runWasmObsAux hh fuel hf []
  unfold execModule execModuleObs runWasmObs
  rw [hexp]; dsimp only
  rw [hinit]; dsimp only
  rw [htr]
  rfl

private theorem readBytes_eq_of_getD (m1 m2 : WasmMem) (base len : Nat)
    (hget : ∀ i, i < len → m1.bytes.getD (base + i) 0 = m2.bytes.getD (base + i) 0) :
    readBytes m1 base len = readBytes m2 base len := by
  induction len generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]
    congr 1
    · simpa using hget 0 (by omega)
    · exact ih (base + 1) (fun i hi => by
        have := hget (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)

/-- Encode a list of `EffectRecord`s into flat canonical 32-byte little-endian records
    (`[tag, arg0, arg1, arg2]` per record). -/
def encodeEffectsLE (effs : List EffectRecord) : List UInt8 :=
  encodeWordsLE (effs.flatMap fun e => [e.tag, e.arg0, e.arg1, e.arg2])

theorem encodeEffectsLE_length (effs : List EffectRecord) :
    (encodeEffectsLE effs).length = effs.length * 32 := by
  unfold encodeEffectsLE
  rw [encodeWordsLE_length]
  have hlen : (effs.flatMap fun e => [e.tag, e.arg0, e.arg1, e.arg2]).length = effs.length * 4 := by
    induction effs with
    | nil => simp
    | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen]; omega

private theorem readWasmOutWords_length (mem : WasmMem) (n : Nat) :
    (readWasmOutWords mem n).length = n := by
  simp [readWasmOutWords]

private theorem readWasmOutWords_getD (mem : WasmMem) (n k : Nat) (hk : k < n) (d : U64) :
    (readWasmOutWords mem n).getD k d = readWasmWord mem (WASM_OUT_BASE + 8 * k) := by
  unfold readWasmOutWords
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]

private theorem readWasmEffects_getD (mem : WasmMem) (n k : Nat) (hk : k < n) (d : EffectRecord) :
    (readWasmEffects mem n).getD k d = readWasmEffectAt mem k := by
  unfold readWasmEffects
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]

private theorem readWasmWord_effects_flat (mem : WasmMem) (effs : List EffectRecord)
    (heffs : readWasmEffects mem effs.length = effs) (k : Nat) (hk : k < 4 * effs.length) :
    readWasmWord mem (WASM_EFFECT_BASE + 8 * k) =
      (effs.flatMap fun e => [e.tag, e.arg0, e.arg1, e.arg2]).getD k 0#64 := by
  have hidx : k / 4 < effs.length := by omega
  have hrec : readWasmEffectAt mem (k / 4) = effs.getD (k / 4) { tag := 0#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 } := by
    have hget := congrArg (fun l => l.getD (k / 4) { tag := 0#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 }) heffs
    rw [readWasmEffects_getD mem effs.length (k / 4) hidx] at hget
    exact hget
  have hflat : ∀ (es : List EffectRecord) (idx : Nat), idx < 4 * es.length →
      (es.flatMap fun e => [e.tag, e.arg0, e.arg1, e.arg2]).getD idx 0#64 =
        let e := es.getD (idx / 4) { tag := 0#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 }
        match idx % 4 with
        | 0 => e.tag | 1 => e.arg0 | 2 => e.arg1 | _ => e.arg2 := by
    intro es
    induction es with
    | nil => intro _ hi; simp at hi
    | cons e rest ih =>
      intro idx hi
      match idx with
      | 0 => simp [List.flatMap_cons]
      | 1 => simp [List.flatMap_cons]
      | 2 => simp [List.flatMap_cons]
      | 3 => simp [List.flatMap_cons]
      | idx' + 4 =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
        have hdiv : (idx' + 4) / 4 = idx' / 4 + 1 := by omega
        have hmod : (idx' + 4) % 4 = idx' % 4 := by omega
        rw [hdiv, hmod, List.getD_cons_succ]
        exact ih idx' (by simp at hi; omega)
  rw [hflat effs k hk]
  dsimp only
  rw [← hrec]
  unfold readWasmEffectAt
  have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · rw [h0]; congr 1; omega
  · rw [h1]; congr 1; omega
  · rw [h2]; congr 1; omega
  · rw [h3]; congr 1; omega

/-! #### 10D.3 Generic Canonical Simulation & Two-Run Secret-NI Theorems -/

/-- **Generic Canonical Pure-`Seq<U64>` Simulation Theorem**:
    For ANY well-formed pure IR program `prog`, `compileIRToWasmCanonPureSeq prog minLen maxLen`
    executes `"handle_frame"(0, 8 * xs.length)` under `standardPrivateLayout`, produces exact
    return `8#32`, writes `encodeU64LE res.reply` at `outputRegion`, satisfies `canonPureSeqCostVec`,
    and unconditionally preserves `secretRegion`! -/
theorem compileIRToWasmCanonPureSeq_simulates (prog : IRProg) (hwf : prog.wf)
    (minLen maxLen : Nat) (hmax : maxLen ≤ MAX_ARRAY_LEN)
    (xs : List U64) (hlo : minLen ≤ xs.length) (hhi : xs.length ≤ maxLen)
    (entropyBytes : List UInt8) (hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (initMem : WasmMem) (hpg : initMem.pages = WASM_PAGES) (hsz : initMem.bytes.size = WASM_MEM_BYTES)
    {res : IRResult} (heval : evalIRProg prog (IRInput.ofPureArray xs) = some res)
    (hstat : res.status = 1#64) :
    let m := compileIRToWasmCanonPureSeq prog minLen maxLen
    let inputBytes := encodeWordsLE xs
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem cost,
      execModule m "handle_frame" [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
        m0 (canonPureSeqFuel prog maxLen) = .ok [.i32 8#32] finalMem cost ∧
      finalMem.pages = WASM_PAGES ∧
      finalMem.bytes.size = WASM_MEM_BYTES ∧
      cost.le (canonPureSeqCostVec prog maxLen) ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base 8 = encodeU64LE res.reply ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro m inputBytes m0
  have hlenIn : xs.length ≤ MAX_ARRAY_LEN := Nat.le_trans hhi hmax
  have hinBytesLen : inputBytes.length = xs.length * 8 := encodeWordsLE_length xs
  have hinFit : inputBytes.length ≤ standardPrivateLayout.inputRegion.len := by
    rw [hinBytesLen]; unfold MAX_ARRAY_LEN at hlenIn; simp [standardPrivateLayout]; omega
  have hm0Pg : m0.pages = WASM_PAGES := by rw [preparePrivateMem_pages, hpg]
  have hm0Sz : m0.bytes.size = WASM_MEM_BYTES := by rw [preparePrivateMem_size, hsz]
  have h8len : (BitVec.ofNat 32 inputBytes.length).toNat = 8 * xs.length := by
    rw [hinBytesLen, BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hlenIn; omega
  have h8lenEq : BitVec.ofNat 32 inputBytes.length = BitVec.ofNat 32 (8 * xs.length) := by
    apply BitVec.eq_of_toNat_eq; rw [h8len, BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hlenIn; omega
  have hand0 : (BitVec.ofNat 32 (8 * xs.length) &&& 7#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hlt : 8 * xs.length < 2 ^ 32 := by unfold MAX_ARRAY_LEN at hlenIn; omega
    rw [Nat.mod_eq_of_lt hlt, show (7 : Nat) % 2 ^ 32 = 7 from by decide]
    have h7 : 8 * xs.length &&& 7 = (8 * xs.length) % 8 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (8 * xs.length) 3
    rw [h7]; omega
  have hshr : BitVec.ushiftRight (BitVec.ofNat 32 (8 * xs.length)) ((3#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 xs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [show (3#32 : BitVec 32).toNat % 32 = 3 from by decide]
    change ((BitVec.ofNat 32 (8 * xs.length)) >>> 3).toNat = (BitVec.ofNat 32 xs.length).toNat
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold MAX_ARRAY_LEN at hlenIn
    rw [Nat.mod_eq_of_lt (show 8 * xs.length < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 32 by omega),
        Nat.shiftRight_eq_div_pow]
    omega
  have hlenToNat : (BitVec.ofNat 32 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hlenIn; omega
  have hminToNat : (BitVec.ofNat 32 minLen).toNat = minLen := by
    rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hmax; omega
  have hmaxToNat : (BitVec.ofNat 32 maxLen).toNat = maxLen := by
    rw [BitVec.toNat_ofNat]; unfold MAX_ARRAY_LEN at hmax; omega
  let cf0 : CallFrame :=
    { locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 (8 * xs.length)), .i32 0#32, .i32 0#32]
      resultArity := 1
      labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := (compilePureSeqHandleFrame minLen maxLen).body }] }
  let lfFunc : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [] }
  let cf1 : CallFrame := { cf0 with locals := cf0.locals.set! 3 (.i32 (BitVec.ofNat 32 xs.length)) }
  have hcf1Sz : cf1.locals.size = 4 := by simp [cf1, cf0]
  have hcf1_1 : cf1.locals[1]? = some (.i32 (BitVec.ofNat 32 (8 * xs.length))) := by
    simp only [cf1, cf0]; rw [array_getElem?_set! _ 3 1 _ (by simp)]; simp
  have hcf1_3 : cf1.locals[3]? = some (.i32 (BitVec.ofNat 32 xs.length)) := by
    simp only [cf1, cf0]; rw [array_getElem?_set! _ 3 3 _ (by simp)]; simp
  let contAfterPre : List Instr :=
    zeroIrScratchLoop
    ++ copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1
    ++ [ .local_get 3, .i64_extend_i32_u
       , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 8#32 ]
  let costPre : WasmCostVec := { alu := 17, branch := 4 }
  have hpre : ∃ evPre, StepsTo m 25
      { mem := m0, cost := WasmCostVec.zero, frames := [cf0] }
      { mem := m0, cost := costPre, frames := [{ cf1 with labels := [{ lfFunc with rest := contAfterPre }] }] }
      evPre := by
    constructor
    have hbody : (compilePureSeqHandleFrame minLen maxLen).body =
        [ .local_get 0, .i32_const 0#32, .i32_ne
        , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
        , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
        , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
        , .local_get 1, .i32_const 3#32, .i32_shr_u, .local_tee 3
        , .i32_const (BitVec.ofNat 32 minLen), .i32_lt_u
        , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
        , .local_get 3, .i32_const (BitVec.ofNat 32 maxLen), .i32_gt_u
        , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ] ++ contAfterPre := by
      simp [compilePureSeqHandleFrame, contAfterPre, List.append_assoc]
    change StepsTo m 25 ({ mem := m0, cost := WasmCostVec.zero, frames := [{ cf0 with labels := [{ lfFunc with rest := (compilePureSeqHandleFrame minLen maxLen).body }] }] }) _ _
    rw [hbody]
    simp only [List.cons_append, List.nil_append]
    -- Check 1: mode != 0 (false)
    apply StepsTo.step (step_local_get (show cf0.locals[0]? = some (.i32 0#32) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_ne m m0 _ cf0 lfFunc [] 0#32 0#32 [] _)
    simp only [bne_self_eq_false, boolToI32]
    apply StepsTo.step (step_if_empty m m0 _ cf0 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    -- Check 2: (inLen & 7) != 0 (false)
    apply StepsTo.step (step_local_get (show cf0.locals[1]? = some (.i32 (BitVec.ofNat 32 (8 * xs.length))) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_and m m0 _ cf0 lfFunc [] _ 7#32 [] _)
    rw [hand0]
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_ne m m0 _ cf0 lfFunc [] 0#32 0#32 [] _)
    simp only [bne_self_eq_false, boolToI32]
    apply StepsTo.step (step_if_empty m m0 _ cf0 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    -- Check 3: (inLen >>> 3) < minLen (false), tee into local 3
    apply StepsTo.step (step_local_get (show cf0.locals[1]? = some (.i32 (BitVec.ofNat 32 (8 * xs.length))) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_shr_u m m0 _ cf0 lfFunc [] _ 3#32 [] _)
    rw [hshr]
    apply StepsTo.step (step_local_tee (cf := cf0) (lf := lfFunc) (show 3 < cf0.locals.size from by simp [cf0]))
    apply StepsTo.step (step_i32_const (cf := cf1))
    apply StepsTo.step (step_i32_lt_u m m0 _ cf1 lfFunc [] _ _ [] _)
    rw [show decide ((BitVec.ofNat 32 xs.length).toNat < (BitVec.ofNat 32 minLen).toNat) = false from by
      rw [hlenToNat, hminToNat]; exact decide_eq_false (by omega)]
    apply StepsTo.step (step_if_empty m m0 _ cf1 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    -- Check 4: local 3 > maxLen (false)
    apply StepsTo.step (step_local_get hcf1_3)
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_gt_u m m0 _ cf1 lfFunc [] _ _ [] _)
    rw [show decide ((BitVec.ofNat 32 xs.length).toNat > (BitVec.ofNat 32 maxLen).toNat) = false from by
      rw [hlenToNat, hmaxToNat]; exact decide_eq_false (by omega)]
    apply StepsTo.step (step_if_empty m m0 _ cf1 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    have hcEq :
        (((((((((((((((((((((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }) =
        costPre := by decide
    rw [hcEq]
    exact StepsTo.refl _
  obtain ⟨evPre, hpre⟩ := hpre
  -- Step 2: zeroIrScratchLoop
  let contAfterZero : List Instr :=
    copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1
    ++ [ .local_get 3, .i64_extend_i32_u
       , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 8#32 ]
  obtain ⟨cf2, m1, evZ, hzero, hcf2Sz, hcf2Ar, hcf2Oth, hm1Pg, hm1Sz, hm1In, hm1Out, hm1Scr, hm1Pre⟩ :=
    zeroIrScratchLoop_simulates m m0 costPre cf1 lfFunc [] contAfterZero (by omega) rfl hm0Pg hm0Sz
  have hcf2_1 : cf2.locals[1]? = some (.i32 (BitVec.ofNat 32 (8 * xs.length))) :=
    (hcf2Oth 1 (by decide)).trans hcf1_1
  have hcf2_3 : cf2.locals[3]? = some (.i32 (BitVec.ofNat 32 xs.length)) :=
    (hcf2Oth 3 (by decide)).trans hcf1_3
  -- Step 3: copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1
  let contAfterCopy : List Instr :=
    [ .local_get 3, .i64_extend_i32_u
    , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
    , .call 0, .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
    , .i64_store (i64MemArg CANON_OUTPUT_BASE)
    , .i32_const 8#32 ]
  obtain ⟨cf3, m2, evC, hcopy, hcf3Sz, hcf3Ar, hcf3Oth, hm2Pg, hm2Sz, hm2Cp, hm2Out⟩ :=
    copyWordsLoop_simulates m CANON_INPUT_BASE WASM_IN_BASE 1 xs.length hlenIn (by decide)
      (by unfold CANON_INPUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
      (by unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
      (Or.inl (by unfold CANON_INPUT_BASE WASM_IN_BASE MAX_ARRAY_LEN at *; omega))
      m1 (costPre.add ZERO_SCRATCH_COST) cf2 lfFunc [] contAfterCopy (by omega) hcf2_1 rfl hm1Pg hm1Sz
  have hcf3_3 : cf3.locals[3]? = some (.i32 (BitVec.ofNat 32 xs.length)) :=
    (hcf3Oth 3 (by decide)).trans hcf2_3
  -- Establish WasmRel input/output/scratch memory invariants on m2
  have hm2InAll : ∀ k, k < MAX_ARRAY_LEN →
      readWasmWord m2 (WASM_IN_BASE + 8 * k) = (IRInput.ofPureArray xs).inWords.getD k 0#64 := by
    intro k hk
    simp only [IRInput.ofPureArray]
    by_cases hkx : k < xs.length
    · rw [hm2Cp k hkx]
      have heq1 : readWasmWord m1 (CANON_INPUT_BASE + 8 * k) = readWasmWord m0 (CANON_INPUT_BASE + 8 * k) :=
        readWasmWord_eq_of_getD m1 m0 (CANON_INPUT_BASE + 8 * k)
          (by rw [hm1Sz]; unfold CANON_INPUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm0Sz]; unfold CANON_INPUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm1Pre _ (by unfold CANON_INPUT_BASE WASM_IN_BASE MAX_ARRAY_LEN at *; omega))
      rw [heq1]
      exact readWasmWord_preparePrivateMem_input initMem [] xs entropyBytes hsz
        (by rw [← hinBytesLen]; exact hinFit) hent k hkx
    · have hget0 : xs.getD k 0#64 = 0#64 := by
        simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hkx]
      rw [hget0]
      have heq1 : readWasmWord m2 (WASM_IN_BASE + 8 * k) = readWasmWord m1 (WASM_IN_BASE + 8 * k) :=
        readWasmWord_eq_of_getD m2 m1 (WASM_IN_BASE + 8 * k)
          (by rw [hm2Sz]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm1Sz]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm2Out _ (Or.inr (by omega)))
      rw [heq1, hm1In k hk]
  have hm2OutAll : ∀ k, k < MAX_ARRAY_LEN → readWasmWord m2 (WASM_OUT_BASE + 8 * k) = 0#64 := by
    intro k hk
    rw [readWasmWord_eq_of_getD m2 m1 (WASM_OUT_BASE + 8 * k)
          (by rw [hm2Sz]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm1Sz]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm2Out _ (Or.inr (by unfold WASM_IN_BASE WASM_OUT_BASE MAX_ARRAY_LEN at *; omega))),
        hm1Out k hk]
  have hm2ScrAll : ∀ k, k < MAX_ARRAY_LEN → readWasmWord m2 (WASM_SCRATCH_BASE + 8 * k) = 0#64 := by
    intro k hk
    rw [readWasmWord_eq_of_getD m2 m1 (WASM_SCRATCH_BASE + 8 * k)
          (by rw [hm2Sz]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm1Sz]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm2Out _ (Or.inr (by unfold WASM_IN_BASE WASM_SCRATCH_BASE MAX_ARRAY_LEN at *; omega))),
        hm1Scr k hk]
  -- Step 4: push args & call func 0 (`ir_core`)
  let costBeforeCall : WasmCostVec := ((costPre.add ZERO_SCRATCH_COST).add (copyWordsCost xs.length)).add { alu := 6, call := 1 }
  have hlen64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 xs.length) = BitVec.ofNat 64 xs.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    unfold MAX_ARRAY_LEN at hlenIn
    rw [Nat.mod_eq_of_lt (show xs.length < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
  obtain ⟨nCore, m3, cost3, obsCore, hnCore, hhCore, hm3Pg, hm3Sz, hm3St, hm3Rep, _, _, _, _, hcost3, hm3Pre, hncCore⟩ :=
    compileIRCore_stepsHalt_anyMem m prog hwf (IRInput.ofPureArray xs) m2 costBeforeCall heval
      hm2Pg hm2Sz hm2InAll hm2OutAll hm2ScrAll
  let contAfterCall : List Instr :=
    [ .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
    , .i64_store (i64MemArg CANON_OUTPUT_BASE)
    , .i32_const 8#32 ]
  obtain ⟨obsLifted, hcoreLifted⟩ := stepsHalt_lift_caller hhCore _ rfl hncCore
    { cf3 with labels := [{ lfFunc with rest := contAfterCall }] }
    { lfFunc with rest := contAfterCall } [] rfl []
  have hcallPre : ∃ evCall, StepsTo m 7
      { mem := m2, cost := (costPre.add ZERO_SCRATCH_COST).add (copyWordsCost xs.length),
        frames := [{ cf3 with labels := [{ lfFunc with rest := contAfterCopy }] }] }
      { mem := m2, cost := costBeforeCall,
        frames :=
          [{ locals := (wasmArgsOfIRInput (IRInput.ofPureArray xs) ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
             resultArity := 1
             labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] },
           { cf3 with labels := [{ lfFunc with rest := contAfterCall }] }] }
      evCall := by
    constructor
    dsimp only [contAfterCopy]
    apply StepsTo.step (step_local_get hcf3_3)
    apply StepsTo.step (step_i64_extend_i32_u m m2 _ cf3 lfFunc [] _ [] _)
    rw [hlen64]
    apply StepsTo.step step_i64_const
    apply StepsTo.step step_i64_const
    apply StepsTo.step step_i64_const
    apply StepsTo.step step_i64_const
    apply StepsTo.step (step_call_irCore m prog m2 _ cf3 lfFunc [] _ _ _ _ _ [] contAfterCall rfl rfl)
    have hcEq :
        ((((((((costPre.add ZERO_SCRATCH_COST).add (copyWordsCost xs.length)).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { call := 1 } =
        costBeforeCall := by
      dsimp only [costBeforeCall]
      cases ((costPre.add ZERO_SCRATCH_COST).add (copyWordsCost xs.length))
      simp [WasmCostVec.add]
    rw [hcEq]
    exact StepsTo.refl _
  obtain ⟨evCall, hcallPre⟩ := hcallPre
  -- Step 5: Epilogue (drop, check status = 1 ≠ 0, load reply, store CANON_OUTPUT_BASE, return 8#32)
  have hbRet0 : (0#32 : BitVec 32).toNat + (i64MemArg WASM_RET_BASE).offset + 8 ≤ m3.bytes.size := by
    rw [hm3Sz]; simp [i64MemArg, WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
  have hbRet8 : (0#32 : BitVec 32).toNat + (i64MemArg (WASM_RET_BASE + 8)).offset + 8 ≤ m3.bytes.size := by
    rw [hm3Sz]; simp [i64MemArg, WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
  have hbOut0 : (0#32 : BitVec 32).toNat + (i64MemArg CANON_OUTPUT_BASE).offset + 8 ≤ m3.bytes.size := by
    rw [hm3Sz]; simp [i64MemArg, CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
  have hstRead : readWasmWord m3 ((0#32 : BitVec 32).toNat + (i64MemArg WASM_RET_BASE).offset) = 1#64 := by
    simpa [i64MemArg, readWasmRetStatus, hstat] using hm3St
  have hrepRead : readWasmWord m3 ((0#32 : BitVec 32).toNat + (i64MemArg (WASM_RET_BASE + 8)).offset) = res.reply := by
    simpa [i64MemArg, readWasmRetReply] using hm3Rep
  obtain ⟨mFinal, hmFinal⟩ : ∃ mf, mf = writeWasmWord m3 CANON_OUTPUT_BASE res.reply := ⟨_, rfl⟩
  let costFinal : WasmCostVec := cost3.add { alu := 6, mem := 3, branch := 1 }
  have hepi : ∃ evEpi, StepsHalt m 12
      { mem := m3, cost := cost3,
        frames := [{ cf3 with labels := [{ lfFunc with vals := [.i64 res.reply], rest := contAfterCall }] }] }
      [.i32 8#32] mFinal costFinal evEpi := by
    constructor
    dsimp only [contAfterCall]
    apply StepsHalt.step (step_drop m m3 _ cf3 lfFunc [] (.i64 res.reply) [] _)
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step (step_i64_load hbRet0)
    rw [hstRead]
    apply StepsHalt.step (step_i64_eqz m m3 _ cf3 lfFunc [] 1#64 [] _)
    simp only [show ((1#64 : BitVec 64) == 0#64) = false by decide, boolToI32]
    apply StepsHalt.step (step_if_empty m m3 _ cf3 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsHalt.step step_end_empty_label
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step step_i32_const
    apply StepsHalt.step (step_i64_load (lf := lfFunc) hbRet8)
    rw [hrepRead]
    apply StepsHalt.step (step_i64_store (lf := lfFunc) hbOut0)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, i64MemArg]; rw [← hmFinal]
    apply StepsHalt.step step_i32_const
    have hcF :
        ((((((((((cost3.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { mem := 1 }).add { alu := 1 }) =
        costFinal := by
      dsimp only [costFinal]; cases cost3; simp [WasmCostVec.add]
    rw [hcF]
    exact StepsHalt.halt (step_end_func_top m mFinal costFinal cf3 lfFunc (.i32 8#32) rfl)
  obtain ⟨evEpi, hepi⟩ := hepi
  -- Compose all 5 phases into a single `StepsHalt`
  have hzero' : StepsTo m ZERO_SCRATCH_STEPS
      { mem := m0, cost := costPre, frames := [{ cf1 with labels := [{ lfFunc with rest := contAfterPre }] }] }
      { mem := m1, cost := costPre.add ZERO_SCRATCH_COST, frames := [{ cf2 with labels := [{ lfFunc with rest := contAfterZero }] }] }
      evZ := by
    simpa only [contAfterPre, contAfterZero, List.append_assoc] using hzero
  have hcopy' : StepsTo m (copyWordsSteps xs.length)
      { mem := m1, cost := costPre.add ZERO_SCRATCH_COST, frames := [{ cf2 with labels := [{ lfFunc with rest := contAfterZero }] }] }
      { mem := m2, cost := (costPre.add ZERO_SCRATCH_COST).add (copyWordsCost xs.length), frames := [{ cf3 with labels := [{ lfFunc with rest := contAfterCopy }] }] }
      evC := hcopy
  have hcore' : StepsTo m nCore
      { mem := m2, cost := costBeforeCall,
        frames :=
          [{ locals := (wasmArgsOfIRInput (IRInput.ofPureArray xs) ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
             resultArity := 1
             labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] },
           { cf3 with labels := [{ lfFunc with rest := contAfterCall }] }] }
      { mem := m3, cost := cost3,
        frames := [{ cf3 with labels := [{ lfFunc with vals := [.i64 res.reply], rest := contAfterCall }] }] }
      obsLifted := by
    simpa [List.reverse_singleton] using hcoreLifted
  have htotal : StepsHalt m (25 + ZERO_SCRATCH_STEPS + copyWordsSteps xs.length + 7 + nCore + 12)
      { mem := m0, cost := WasmCostVec.zero, frames := [cf0] }
      [.i32 8#32] mFinal costFinal _ :=
    ((((hpre.trans hzero').trans hcopy').trans hcallPre).trans hcore').transHalt hepi
  have hfuelLe : 25 + ZERO_SCRATCH_STEPS + copyWordsSteps xs.length + 7 + nCore + 12 ≤ canonPureSeqFuel prog maxLen := by
    unfold canonPureSeqFuel copyWordsSteps at *; omega
  have hexec : execModule m "handle_frame" [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
      m0 (canonPureSeqFuel prog maxLen) = .ok [.i32 8#32] mFinal costFinal := by
    rw [h8lenEq]
    exact execModule_of_stepsHalt (fidx := 1) (by simp [m, compileIRToWasmCanonPureSeq, findExportedFunc])
      (by simp [m, compileIRToWasmCanonPureSeq, initExecState, funcTypeOf?, handleFrameType,
                compilePureSeqHandleFrame, Val.typeOf, Val.default, cf0]; rfl)
      htotal hfuelLe
  have hOutFit : CANON_OUTPUT_BASE + 8 ≤ m3.bytes.size := by
    rw [hm3Sz]; simp [CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
  refine ⟨mFinal, costFinal, hexec,
    by rw [hmFinal]; exact (writeWasmWord_pages m3 _ res.reply hOutFit).trans hm3Pg,
    by rw [hmFinal]; exact (writeWasmWord_size m3 _ res.reply hOutFit).trans hm3Sz, ?_, ?_, ?_⟩
  · -- Cost bound
    have hcb : costFinal.le (canonPureSeqCostVec prog maxLen) := by
      have h1 := hcost3
      dsimp only [costFinal, costBeforeCall, costPre] at h1 ⊢
      unfold canonPureSeqCostVec
      unfold ZERO_SCRATCH_COST copyWordsCost at h1 ⊢
      cases cost3
      simp only [WasmCostVec.add, WasmCostVec.le] at h1 ⊢
      omega
    exact hcb
  · -- Output region = encodeU64LE res.reply
    change readBytes mFinal CANON_OUTPUT_BASE 8 = encodeU64LE res.reply
    rw [readBytes_eq_encodeU64LE_of_readWasmWord mFinal CANON_OUTPUT_BASE (by rw [hmFinal, writeWasmWord_size m3 _ res.reply hOutFit]; exact hOutFit)]
    rw [hmFinal, readWasmWord_write_same m3 CANON_OUTPUT_BASE res.reply hOutFit]
  · -- Secret region unconditionally preserved!
    have hsecM0 : readBytes mFinal standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_getD
      intro i hi
      have haddrBnd : standardPrivateLayout.secretRegion.base + i < WASM_IN_BASE ∧
          CANON_OUTPUT_BASE + 8 ≤ standardPrivateLayout.secretRegion.base + i := by
        simp only [standardPrivateLayout] at hi ⊢
        unfold WASM_IN_BASE CANON_OUTPUT_BASE; omega
      have g4 : mFinal.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 =
          m3.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 := by
        rw [hmFinal]
        exact writeWasmWord_getD_outside m3 CANON_OUTPUT_BASE _ res.reply hOutFit (Or.inr haddrBnd.2)
      have g3 : m3.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 =
          m2.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 :=
        hm3Pre _ (by unfold WASM_IN_BASE WASM_OUT_BASE at *; omega)
      have g2 : m2.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 =
          m1.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 :=
        hm2Out _ (Or.inl haddrBnd.1)
      have g1 : m1.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 =
          m0.bytes.getD (standardPrivateLayout.secretRegion.base + i) 0 :=
        hm1Pre _ haddrBnd.1
      rw [g4, g3, g2, g1]
    rw [hsecM0]
    exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem [] inputBytes entropyBytes
      (by simp [standardPrivateLayout]) hinFit hent

/-- **Unconditional Two-Run Secret Noninterference for Canonical Pure-`Seq<U64>` Wasm Modules**. -/
theorem compileIRToWasmCanonPureSeq_secret_ni (prog : IRProg) (hwf : prog.wf)
    (minLen maxLen : Nat) (hmax : maxLen ≤ MAX_ARRAY_LEN)
    (xs : List U64) (hlo : minLen ≤ xs.length) (hhi : xs.length ≤ maxLen)
    (entropyBytes : List UInt8) (hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (mem1 mem2 : WasmMem)
    (hp1 : mem1.pages = WASM_PAGES) (hs1 : mem1.bytes.size = WASM_MEM_BYTES)
    (hp2 : mem2.pages = WASM_PAGES) (hs2 : mem2.bytes.size = WASM_MEM_BYTES)
    {res : IRResult} (heval : evalIRProg prog (IRInput.ofPureArray xs) = some res)
    (hstat : res.status = 1#64) :
    let m := compileIRToWasmCanonPureSeq prog minLen maxLen
    let inputBytes := encodeWordsLE xs
    let m1 := preparePrivateMem standardPrivateLayout mem1 [] inputBytes entropyBytes
    let m2 := preparePrivateMem standardPrivateLayout mem2 [] inputBytes entropyBytes
    ∀ ret1 f1 c1 ret2 f2 c2,
      execModule m "handle_frame" [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
        m1 (canonPureSeqFuel prog maxLen) = .ok [.i32 ret1] f1 c1 →
      execModule m "handle_frame" [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
        m2 (canonPureSeqFuel prog maxLen) = .ok [.i32 ret2] f2 c2 →
      ret1 = ret2 ∧
      let (st1, oLen1, eLen1) := unpackFrameRet ret1
      let (st2, oLen2, eLen2) := unpackFrameRet ret2
      extractPublicReplyMem standardPrivateLayout f1 st1 0 oLen1 eLen1 =
        extractPublicReplyMem standardPrivateLayout f2 st2 0 oLen2 eLen2 := by
  intro m inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
  obtain ⟨fm1, cm1, he1, _, _, _, hout1, _⟩ :=
    compileIRToWasmCanonPureSeq_simulates prog hwf minLen maxLen hmax xs hlo hhi entropyBytes hent mem1 hp1 hs1 heval hstat
  obtain ⟨fm2, cm2, he2, _, _, _, hout2, _⟩ :=
    compileIRToWasmCanonPureSeq_simulates prog hwf minLen maxLen hmax xs hlo hhi entropyBytes hent mem2 hp2 hs2 heval hstat
  rw [h1] at he1; cases he1
  rw [h2] at he2; cases he2
  refine ⟨rfl, ?_⟩
  simp only [show unpackFrameRet 8#32 = (0#32, 8, 0) from by decide, extractPublicReplyMem, readBytes, hout1, hout2]

/-- Helper: step a single optional argument load `if (inLen >= thresh) { local.set dst (i64.load (CANON_INPUT_BASE + off)) }`. -/
private theorem step_opt_arg_load (m : WasmModule) (mem : WasmMem) (cost : WasmCostVec)
    (cf : CallFrame) (lf : LabelFrame) (restL : List LabelFrame) (cont : List Instr)
    (inLen : Nat) (h1 : cf.locals[1]? = some (.i32 (BitVec.ofNat 32 inLen)))
    (hinLt : inLen < 2 ^ 31) (hvals : lf.vals = [])
    (thresh off dst : Nat) (hdst : dst < cf.locals.size) (_hdstNe1 : dst ≠ 1)
    (hcur : cf.locals[dst]? = some (.i64 0#64))
    (hfit : off + CANON_INPUT_BASE + 8 ≤ mem.bytes.size) (hoffLt : off < 2 ^ 31)
    (hthrLt : thresh < 2 ^ 31) :
    let vOut : U64 := if thresh ≤ inLen then readWasmWord mem (off + CANON_INPUT_BASE) else 0#64
    let body : List Instr :=
      [ .local_get 1, .i32_const (BitVec.ofNat 32 thresh), .i32_ge_u
      , .if_ .empty [.i32_const (BitVec.ofNat 32 off), .i64_load (i64MemArg CANON_INPUT_BASE), .local_set dst] none ]
    ∃ (n : Nat) (cf' : CallFrame) (cost' : WasmCostVec) (ev : List WasmObsEvent),
      n ≤ 8 ∧
      StepsTo m n
        { mem := mem, cost := cost, frames := [{ cf with labels := { lf with rest := body ++ cont } :: restL }] }
        { mem := mem, cost := cost', frames := [{ cf' with labels := { lf with vals := [], rest := cont } :: restL }] }
        ev ∧
      cf'.locals.size = cf.locals.size ∧
      cf'.resultArity = cf.resultArity ∧
      cf'.locals[dst]? = some (.i64 vOut) ∧
      (∀ idx, idx ≠ dst → cf'.locals[idx]? = cf.locals[idx]?) ∧
      cost'.le (cost.add { alu := 5, mem := 1, branch := 1 }) := by
  intro vOut body
  have hlf : lf = { lf with vals := [] } := by cases lf; simp at hvals; subst hvals; rfl
  have hinN : (BitVec.ofNat 32 inLen).toNat = inLen := by rw [BitVec.toNat_ofNat]; omega
  have hthN : (BitVec.ofNat 32 thresh).toNat = thresh := by rw [BitVec.toNat_ofNat]; omega
  have hoffN : (BitVec.ofNat 32 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  by_cases hge : thresh ≤ inLen
  · let cf' : CallFrame := { cf with locals := cf.locals.set! dst (.i64 (readWasmWord mem (off + CANON_INPUT_BASE))) }
    have hst : ∃ ev, StepsTo m 8
        { mem := mem, cost := cost, frames := [{ cf with labels := { lf with rest := body ++ cont } :: restL }] }
        { mem := mem, cost := cost.add { alu := 5, mem := 1, branch := 1 },
          frames := [{ cf' with labels := { lf with vals := [], rest := cont } :: restL }] }
        ev := by
      constructor
      dsimp only [body]; simp only [List.cons_append, List.nil_append]; rw [hlf]
      apply StepsTo.step (step_local_get h1)
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i32_ge_u m mem _ cf { lf with vals := [] } restL _ _ [] _)
      rw [show decide ((BitVec.ofNat 32 inLen).toNat ≥ (BitVec.ofNat 32 thresh).toNat) = true from by
        rw [hinN, hthN]; exact decide_eq_true hge]
      apply StepsTo.step (step_if_empty m mem _ cf lf.kind lf.arity lf.resultArity restL 1#32 [] _ none _)
      simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte]
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i64_load (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] })
        (by simp only [i64MemArg, hoffN]; exact hfit))
      simp only [i64MemArg, hoffN]
      apply StepsTo.step (step_local_set (lf := { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }) hdst)
      dsimp only
      apply StepsTo.step (step_end_empty_label (cf := cf'))
      have hc : (((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }) =
          cost.add { alu := 5, mem := 1, branch := 1 } := by cases cost; simp [WasmCostVec.add]
      rw [hc]
      exact StepsTo.refl _
    obtain ⟨ev, hst⟩ := hst
    exact ⟨8, cf', cost.add { alu := 5, mem := 1, branch := 1 }, ev, by omega, hst,
      by simp [cf'], rfl,
      by simp only [cf', vOut, hge, ↓reduceIte]; rw [array_getElem?_set! cf.locals dst dst _ hdst]; simp,
      fun idx hne => by simp only [cf']; rw [array_getElem?_set! cf.locals dst idx _ hdst]; simp [hne],
      WasmCostVec.le_refl _⟩
  · have hst : ∃ ev, StepsTo m 5
        { mem := mem, cost := cost, frames := [{ cf with labels := { lf with rest := body ++ cont } :: restL }] }
        { mem := mem, cost := cost.add { alu := 3, branch := 1 },
          frames := [{ cf with labels := { lf with vals := [], rest := cont } :: restL }] }
        ev := by
      constructor
      dsimp only [body]; simp only [List.cons_append, List.nil_append]; rw [hlf]
      apply StepsTo.step (step_local_get h1)
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i32_ge_u m mem _ cf { lf with vals := [] } restL _ _ [] _)
      rw [show decide ((BitVec.ofNat 32 inLen).toNat ≥ (BitVec.ofNat 32 thresh).toNat) = false from by
        rw [hinN, hthN]; exact decide_eq_false hge]
      apply StepsTo.step (step_if_empty m mem _ cf lf.kind lf.arity lf.resultArity restL 0#32 [] _ none _)
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      apply StepsTo.step step_end_empty_label
      have hc : ((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }) =
          cost.add { alu := 3, branch := 1 } := by cases cost; simp [WasmCostVec.add]
      rw [hc]
      exact StepsTo.refl _
    obtain ⟨ev, hst⟩ := hst
    exact ⟨5, cf, cost.add { alu := 3, branch := 1 }, ev, by omega, hst,
      rfl, rfl,
      by simp only [vOut, hge, ↓reduceIte]; exact hcur,
      fun _ _ => rfl,
      by cases cost; simp [WasmCostVec.add, WasmCostVec.le]⟩

/-- **Generic Canonical Stateful-Machine Simulation Theorem**:
    For ANY well-formed stateful IR program `prog`, `compileIRToWasmCanonMachine prog stateWords numHandlers`
    executes `"handle_frame"(hIdx + 1, 8 * argWords.length)` under `standardPrivateLayout`,
    preserves `stateRegion` on rejection (`0xFFFFFFFF#32`), writes exact `postState`, `output`, and
    `effects` on acceptance (`((effLen <<< 24) ||| 8#32)`), satisfies `canonMachineCostVec`,
    and unconditionally preserves `secretRegion`! -/
theorem compileIRToWasmCanonMachine_simulates (prog : IRProg) (hwf : prog.wf)
    (stateWords numHandlers : Nat)
    (hsw : stateWords ≤ MAX_ARRAY_LEN) (hswOut : prog.outWords = stateWords)
    (hswRegion : stateWords * 8 ≤ standardPrivateLayout.stateRegion.len)
    (hnh : numHandlers < 2 ^ 31)
    (stWords : List U64) (hstLen : stWords.length = stateWords)
    (hIdx : Nat) (hhIdx : hIdx < numHandlers)
    (argWords : List U64) (hargsLe : argWords.length ≤ 3)
    (entropyBytes : List UInt8) (hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (initMem : WasmMem) (hpg : initMem.pages = WASM_PAGES) (hsz : initMem.bytes.size = WASM_MEM_BYTES)
    {res : IRResult}
    (heval : evalIRProg prog
      (IRInput.ofMachine stWords (BitVec.ofNat 64 hIdx)
        (argWords.getD 0 0#64) (argWords.getD 1 0#64) (argWords.getD 2 0#64)) = some res)
    (maxEffs : Nat) (hmaxEffs : maxEffs ≤ 3) (heffLen : res.effects.length ≤ maxEffs) :
    let m := compileIRToWasmCanonMachine prog stateWords numHandlers
    let stateBytes := encodeWordsLE stWords
    let inputBytes := encodeWordsLE argWords
    let m0 := preparePrivateMem standardPrivateLayout initMem stateBytes inputBytes entropyBytes
    let expectedRet : BitVec 32 :=
      if res.status = 0#64 then 0xFFFFFFFF#32
      else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32
    ∃ finalMem cost,
      execModule m "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
        m0 (canonMachineFuel prog stateWords maxEffs) = .ok [.i32 expectedRet] finalMem cost ∧
      finalMem.pages = WASM_PAGES ∧
      finalMem.bytes.size = WASM_MEM_BYTES ∧
      cost.le (canonMachineCostVec prog stateWords maxEffs) ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len ∧
      (res.status = 0#64 →
        readBytes finalMem standardPrivateLayout.stateRegion.base stateBytes.length = stateBytes) ∧
      (res.status ≠ 0#64 →
        unpackFrameRet expectedRet = (0#32, 8, res.effects.length * 32) ∧
        readBytes finalMem standardPrivateLayout.stateRegion.base stateBytes.length = encodeWordsLE res.outWords ∧
        readBytes finalMem standardPrivateLayout.outputRegion.base 8 = encodeU64LE res.reply ∧
        readBytes finalMem standardPrivateLayout.effectRegion.base (res.effects.length * 32) = encodeEffectsLE res.effects) := by
  intro m stateBytes inputBytes m0 expectedRet
  have hstBytesLen : stateBytes.length = stateWords * 8 := by rw [encodeWordsLE_length, hstLen]
  have hinBytesLen : inputBytes.length = argWords.length * 8 := encodeWordsLE_length argWords
  have hinFit : inputBytes.length ≤ standardPrivateLayout.inputRegion.len := by
    rw [hinBytesLen]; simp [standardPrivateLayout]; omega
  have hm0Pg : m0.pages = WASM_PAGES := by rw [preparePrivateMem_pages, hpg]
  have hm0Sz : m0.bytes.size = WASM_MEM_BYTES := by rw [preparePrivateMem_size, hsz]
  have hmodeN : (BitVec.ofNat 32 (hIdx + 1)).toNat = hIdx + 1 := by rw [BitVec.toNat_ofNat]; omega
  have hnhN : (BitVec.ofNat 32 numHandlers).toNat = numHandlers := by rw [BitVec.toNat_ofNat]; omega
  have h8args : (BitVec.ofNat 32 inputBytes.length).toNat = 8 * argWords.length := by
    rw [hinBytesLen, BitVec.toNat_ofNat]; omega
  have h8argsEq : BitVec.ofNat 32 inputBytes.length = BitVec.ofNat 32 (8 * argWords.length) := by
    apply BitVec.eq_of_toNat_eq; rw [h8args, BitVec.toNat_ofNat]; omega
  have hand0 : (BitVec.ofNat 32 (8 * argWords.length) &&& 7#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), show (7 : Nat) % 2 ^ 32 = 7 from by decide]
    have h7 : 8 * argWords.length &&& 7 = (8 * argWords.length) % 8 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (8 * argWords.length) 3
    rw [h7]; omega
  let lfFunc : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [] }
  let cf0 : CallFrame :=
    { locals := #[.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 (8 * argWords.length)),
                  .i32 0#32, .i32 0#32, .i64 0#64, .i64 0#64, .i64 0#64]
      resultArity := 1
      labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                   rest := (compileMachineHandleFrame stateWords numHandlers).body }] }
  -- Step 1a: 4 validation checks (22 steps, { alu := 14, branch := 4 })
  let contAfterChecks : List Instr :=
    [ .local_get 1, .i32_const 8#32, .i32_ge_u
    , .if_ .empty [.i32_const 0#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 4] none
    , .local_get 1, .i32_const 16#32, .i32_ge_u
    , .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
    , .local_get 1, .i32_const 24#32, .i32_ge_u
    , .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ]
    ++ zeroIrScratchLoop
    ++ [ .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
    ++ [ .i64_const (BitVec.ofNat 64 stateWords)
       , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
       , .local_get 4, .local_get 5, .local_get 6
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    ++ [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
       , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  let costChecks : WasmCostVec := { alu := 14, branch := 4 }
  have hchecks : ∃ evChk, StepsTo m 22
      { mem := m0, cost := WasmCostVec.zero, frames := [cf0] }
      { mem := m0, cost := costChecks, frames := [{ cf0 with labels := [{ lfFunc with rest := contAfterChecks }] }] }
      evChk := by
    constructor
    have hbody : (compileMachineHandleFrame stateWords numHandlers).body =
        [ .local_get 0, .i32_const 1#32, .i32_lt_u
        , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
        , .local_get 0, .i32_const (BitVec.ofNat 32 numHandlers), .i32_gt_u
        , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
        , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
        , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
        , .local_get 1, .i32_const 24#32, .i32_gt_u
        , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ] ++ contAfterChecks := by
      simp [compileMachineHandleFrame, contAfterChecks, List.append_assoc]
    change StepsTo m 22 ({ mem := m0, cost := WasmCostVec.zero, frames := [{ cf0 with labels := [{ lfFunc with rest := (compileMachineHandleFrame stateWords numHandlers).body }] }] }) _ _
    rw [hbody]; simp only [List.cons_append, List.nil_append]
    -- Check 1: mode < 1 (false)
    apply StepsTo.step (step_local_get (show cf0.locals[0]? = some (.i32 (BitVec.ofNat 32 (hIdx + 1))) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_lt_u m m0 _ cf0 lfFunc [] _ 1#32 [] _)
    rw [show decide ((BitVec.ofNat 32 (hIdx + 1)).toNat < (1#32 : BitVec 32).toNat) = false from by
      rw [hmodeN]; exact decide_eq_false (by simp only [BitVec.toNat_ofNat]; omega)]
    apply StepsTo.step (step_if_empty m m0 _ cf0 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    -- Check 2: mode > numHandlers (false)
    apply StepsTo.step (step_local_get (show cf0.locals[0]? = some (.i32 (BitVec.ofNat 32 (hIdx + 1))) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_gt_u m m0 _ cf0 lfFunc [] _ _ [] _)
    rw [show decide ((BitVec.ofNat 32 (hIdx + 1)).toNat > (BitVec.ofNat 32 numHandlers).toNat) = false from by
      rw [hmodeN, hnhN]; exact decide_eq_false (by omega)]
    apply StepsTo.step (step_if_empty m m0 _ cf0 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    -- Check 3: (inLen & 7) != 0 (false)
    apply StepsTo.step (step_local_get (show cf0.locals[1]? = some (.i32 (BitVec.ofNat 32 (8 * argWords.length))) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_and m m0 _ cf0 lfFunc [] _ 7#32 [] _)
    rw [hand0]
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_ne m m0 _ cf0 lfFunc [] 0#32 0#32 [] _)
    simp only [bne_self_eq_false, boolToI32]
    apply StepsTo.step (step_if_empty m m0 _ cf0 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    -- Check 4: inLen > 24 (false)
    apply StepsTo.step (step_local_get (show cf0.locals[1]? = some (.i32 (BitVec.ofNat 32 (8 * argWords.length))) from rfl))
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_gt_u m m0 _ cf0 lfFunc [] _ 24#32 [] _)
    rw [show decide ((BitVec.ofNat 32 (8 * argWords.length)).toNat > (24#32 : BitVec 32).toNat) = false from by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)]
    apply StepsTo.step (step_if_empty m m0 _ cf0 .func 1 1 [] 0#32 [] _ none _)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    apply StepsTo.step step_end_empty_label
    have hc :
        ((((((((((((((((((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }) =
        costChecks := by decide
    rw [hc]
    exact StepsTo.refl _
  obtain ⟨evChk, hchecks⟩ := hchecks
  -- Step 1b: 3 optional arg loads into locals 4, 5, 6
  let contAfterArgs : List Instr :=
    zeroIrScratchLoop
    ++ [ .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
    ++ [ .i64_const (BitVec.ofNat 64 stateWords)
       , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
       , .local_get 4, .local_get 5, .local_get 6
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    ++ [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
       , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  let contArg2 :=
    [ .local_get 1, .i32_const 16#32, .i32_ge_u
    , .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
    , .local_get 1, .i32_const 24#32, .i32_ge_u
    , .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ] ++ contAfterArgs
  let contArg3 :=
    [ .local_get 1, .i32_const 24#32, .i32_ge_u
    , .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ] ++ contAfterArgs
  have hcf0Sz : cf0.locals.size = 7 := rfl
  obtain ⟨na0, cfA0, costA0, evA0, hna0, hstepA0, hszA0, harA0, ha0Loc, ha0Oth, hcostA0⟩ :=
    step_opt_arg_load m m0 costChecks cf0 lfFunc [] contArg2 (8 * argWords.length) rfl (by omega) rfl
      8 0 4 (by omega) (by decide) rfl
      (by rw [hm0Sz]; simp [CANON_INPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]) (by decide) (by decide)
  obtain ⟨na1, cfA1, costA1, evA1, hna1, hstepA1, hszA1, harA1, ha1Loc, ha1Oth, hcostA1⟩ :=
    step_opt_arg_load m m0 costA0 cfA0 lfFunc [] contArg3 (8 * argWords.length)
      ((ha0Oth 1 (by decide)).trans rfl) (by omega) rfl
      16 8 5 (by omega) (by decide) ((ha0Oth 5 (by decide)).trans rfl)
      (by rw [hm0Sz]; simp [CANON_INPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]) (by decide) (by decide)
  obtain ⟨na2, cfA2, costA2, evA2, hna2, hstepA2, hszA2, harA2, ha2Loc, ha2Oth, hcostA2⟩ :=
    step_opt_arg_load m m0 costA1 cfA1 lfFunc [] contAfterArgs (8 * argWords.length)
      ((ha1Oth 1 (by decide)).trans ((ha0Oth 1 (by decide)).trans rfl)) (by omega) rfl
      24 16 6 (by omega) (by decide) ((ha1Oth 6 (by decide)).trans ((ha0Oth 6 (by decide)).trans rfl))
      (by rw [hm0Sz]; simp [CANON_INPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]) (by decide) (by decide)
  have hargEq : ∀ (k : Nat), k < 3 →
      (if (k + 1) * 8 ≤ 8 * argWords.length then readWasmWord m0 (8 * k + CANON_INPUT_BASE) else 0#64) =
      argWords.getD k 0#64 := by
    intro k hk
    by_cases hlt : k < argWords.length
    · have hge : (k + 1) * 8 ≤ 8 * argWords.length := by omega
      simp only [hge, ↓reduceIte, show 8 * k + CANON_INPUT_BASE = CANON_INPUT_BASE + 8 * k from Nat.add_comm _ _]
      exact readWasmWord_preparePrivateMem_input initMem stateBytes argWords entropyBytes hsz
        (by rw [← hinBytesLen]; exact hinFit) hent k hlt
    · have hnge : ¬ (k + 1) * 8 ≤ 8 * argWords.length := by omega
      simp only [hnge, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.getD_none]
  have hcfA2_0 : cfA2.locals[0]? = some (.i32 (BitVec.ofNat 32 (hIdx + 1))) :=
    (ha2Oth 0 (by decide)).trans ((ha1Oth 0 (by decide)).trans ((ha0Oth 0 (by decide)).trans rfl))
  have hcfA2_4 : cfA2.locals[4]? = some (.i64 (argWords.getD 0 0#64)) := by
    rw [ha2Oth 4 (by decide), ha1Oth 4 (by decide), ha0Loc]; simpa using congrArg (fun v => some (Val.i64 v)) (hargEq 0 (by decide))
  have hcfA2_5 : cfA2.locals[5]? = some (.i64 (argWords.getD 1 0#64)) := by
    rw [ha2Oth 5 (by decide), ha1Loc]; simpa using congrArg (fun v => some (Val.i64 v)) (hargEq 1 (by decide))
  have hcfA2_6 : cfA2.locals[6]? = some (.i64 (argWords.getD 2 0#64)) := by
    rw [ha2Loc]; simpa using congrArg (fun v => some (Val.i64 v)) (hargEq 2 (by decide))
  -- Step 2: zeroIrScratchLoop
  let contAfterZero : List Instr :=
    [ .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
    ++ [ .i64_const (BitVec.ofNat 64 stateWords)
       , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
       , .local_get 4, .local_get 5, .local_get 6
       , .call 0, .drop
       , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
       , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
       , .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    ++ [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
       , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  obtain ⟨cfZ, m1, evZ, hzero, hszZ, harZ, hothZ, hm1Pg, hm1Sz, hm1In, hm1Out, hm1Scr, hm1Pre⟩ :=
    zeroIrScratchLoop_simulates m m0 costA2 cfA2 lfFunc [] contAfterZero (by omega) rfl hm0Pg hm0Sz
  -- Step 3: set local 3 := stateWords * 8, copy state from CANON_STATE_BASE to WASM_IN_BASE
  let cfS0 : CallFrame := { cfZ with locals := cfZ.locals.set! 3 (.i32 (BitVec.ofNat 32 (8 * stateWords))) }
  have hcfS0Sz : cfS0.locals.size = cf0.locals.size := by simp [cfS0, hszZ, hszA2, hszA1, hszA0]
  have hcfS0_3 : cfS0.locals[3]? = some (.i32 (BitVec.ofNat 32 (8 * stateWords))) := by
    simp only [cfS0]; rw [array_getElem?_set! cfZ.locals 3 3 _ (by omega)]; simp
  have hcfS0Oth : ∀ idx, idx ≠ 3 → cfS0.locals[idx]? = cfZ.locals[idx]? := by
    intro idx hne; simp only [cfS0]; rw [array_getElem?_set! cfZ.locals 3 idx _ (by omega)]; simp [hne]
  let contAfterCopyIn : List Instr :=
    [ .i64_const (BitVec.ofNat 64 stateWords)
    , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
    , .local_get 4, .local_get 5, .local_get 6
    , .call 0, .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    ++ [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
       , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  have hsetS0 : StepsTo m 2
      { mem := m1, cost := costA2.add ZERO_SCRATCH_COST,
        frames := [{ cfZ with labels := [{ lfFunc with rest := contAfterZero }] }] }
      { mem := m1, cost := (costA2.add ZERO_SCRATCH_COST).add { alu := 2 },
        frames := [{ cfS0 with labels := [{ lfFunc with rest := copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3 ++ contAfterCopyIn }] }] }
      [] := by
    have hmulComm : stateWords * 8 = 8 * stateWords := Nat.mul_comm _ _
    dsimp only [contAfterZero, contAfterCopyIn]
    simp only [List.append_assoc, List.cons_append, List.nil_append, hmulComm]
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_local_set (by omega))
    have hc : (((costA2.add ZERO_SCRATCH_COST).add { alu := 1 }).add { alu := 1 }) =
        (costA2.add ZERO_SCRATCH_COST).add { alu := 2 } := by
      cases (costA2.add ZERO_SCRATCH_COST); simp [WasmCostVec.add]
    rw [hc]
    exact StepsTo.refl _
  obtain ⟨cfC1, m2, evC1, hcopyIn, hszC1, harC1, hothC1, hm2Pg, hm2Sz, hm2Cp, hm2Out⟩ :=
    copyWordsLoop_simulates m CANON_STATE_BASE WASM_IN_BASE 3 stateWords hsw (by decide)
      (by unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
      (by unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
      (Or.inl (by unfold CANON_STATE_BASE WASM_IN_BASE MAX_ARRAY_LEN at *; omega))
      m1 ((costA2.add ZERO_SCRATCH_COST).add { alu := 2 }) cfS0 lfFunc [] contAfterCopyIn
      (by omega) hcfS0_3 rfl hm1Pg hm1Sz
  -- Establish WasmRel memory invariants on m2
  let inpIR := IRInput.ofMachine stWords (BitVec.ofNat 64 hIdx)
    (argWords.getD 0 0#64) (argWords.getD 1 0#64) (argWords.getD 2 0#64)
  have hm2InAll : ∀ k, k < MAX_ARRAY_LEN →
      readWasmWord m2 (WASM_IN_BASE + 8 * k) = inpIR.inWords.getD k 0#64 := by
    intro k hk
    dsimp only [inpIR, IRInput.ofMachine]
    by_cases hks : k < stateWords
    · rw [hm2Cp k hks]
      have heq1 : readWasmWord m1 (CANON_STATE_BASE + 8 * k) = readWasmWord m0 (CANON_STATE_BASE + 8 * k) :=
        readWasmWord_eq_of_getD m1 m0 (CANON_STATE_BASE + 8 * k)
          (by rw [hm1Sz]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm0Sz]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm1Pre _ (by unfold CANON_STATE_BASE WASM_IN_BASE MAX_ARRAY_LEN at *; omega))
      rw [heq1]
      exact readWasmWord_preparePrivateMem_state initMem stWords argWords entropyBytes hsz
        (by rw [hstLen]; exact hswRegion) (by rw [← hinBytesLen]; exact hinFit) hent k (by omega)
    · have hget0 : stWords.getD k 0#64 = 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show stWords.length ≤ k by omega)]
      rw [hget0]
      rw [readWasmWord_eq_of_getD m2 m1 (WASM_IN_BASE + 8 * k)
            (by rw [hm2Sz]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
            (by rw [hm1Sz]; unfold WASM_IN_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
            (fun i hi => hm2Out _ (Or.inr (by omega))),
          hm1In k hk]
  have hm2OutAll : ∀ k, k < MAX_ARRAY_LEN → readWasmWord m2 (WASM_OUT_BASE + 8 * k) = 0#64 := by
    intro k hk
    rw [readWasmWord_eq_of_getD m2 m1 (WASM_OUT_BASE + 8 * k)
          (by rw [hm2Sz]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm1Sz]; unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm2Out _ (Or.inr (by unfold WASM_IN_BASE WASM_OUT_BASE MAX_ARRAY_LEN at *; omega))),
        hm1Out k hk]
  have hm2ScrAll : ∀ k, k < MAX_ARRAY_LEN → readWasmWord m2 (WASM_SCRATCH_BASE + 8 * k) = 0#64 := by
    intro k hk
    rw [readWasmWord_eq_of_getD m2 m1 (WASM_SCRATCH_BASE + 8 * k)
          (by rw [hm2Sz]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (by rw [hm1Sz]; unfold WASM_SCRATCH_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
          (fun i hi => hm2Out _ (Or.inr (by unfold WASM_IN_BASE WASM_SCRATCH_BASE MAX_ARRAY_LEN at *; omega))),
        hm1Scr k hk]
  -- Step 4: call func 0 (`ir_core`)
  have hcfC1_0 : cfC1.locals[0]? = some (.i32 (BitVec.ofNat 32 (hIdx + 1))) :=
    (hothC1 0 (by decide)).trans ((hcfS0Oth 0 (by decide)).trans ((hothZ 0 (by decide)).trans hcfA2_0))
  have hcfC1_4 : cfC1.locals[4]? = some (.i64 (argWords.getD 0 0#64)) :=
    (hothC1 4 (by decide)).trans ((hcfS0Oth 4 (by decide)).trans ((hothZ 4 (by decide)).trans hcfA2_4))
  have hcfC1_5 : cfC1.locals[5]? = some (.i64 (argWords.getD 1 0#64)) :=
    (hothC1 5 (by decide)).trans ((hcfS0Oth 5 (by decide)).trans ((hothZ 5 (by decide)).trans hcfA2_5))
  have hcfC1_6 : cfC1.locals[6]? = some (.i64 (argWords.getD 2 0#64)) :=
    (hothC1 6 (by decide)).trans ((hcfS0Oth 6 (by decide)).trans ((hothZ 6 (by decide)).trans hcfA2_6))
  have hsubExt : BitVec.zeroExtend 64 (BitVec.ofNat 32 (hIdx + 1) - 1#32) = BitVec.ofNat 64 hIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h1 : (hIdx + 1) % 2 ^ 32 = hIdx + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (1 : Nat) % 2 ^ 32 = 1 := by decide
    rw [h1, h2]
    have h3 : (2 ^ 32 - 1 + (hIdx + 1)) % 2 ^ 32 = hIdx := by
      rw [show 2 ^ 32 - 1 + (hIdx + 1) = hIdx + 2 ^ 32 from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h3, Nat.mod_eq_of_lt (by omega)]
  let costBeforeCall : WasmCostVec :=
    (((costA2.add ZERO_SCRATCH_COST).add { alu := 2 }).add (copyWordsCost stateWords)).add { alu := 8, call := 1 }
  obtain ⟨nCore, m3, cost3, obsCore, hnCore, hhCore, hm3Pg, hm3Sz, hm3St, hm3Rep, hm3EffC, hm3OutW, hm3Effs, hm3EffBnd, hcost3, hm3Pre, hncCore⟩ :=
    compileIRCore_stepsHalt_anyMem m prog hwf inpIR m2 costBeforeCall heval
      hm2Pg hm2Sz hm2InAll hm2OutAll hm2ScrAll
  let contAfterCall : List Instr :=
    [ .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .i32_const (BitVec.ofNat 32 (stateWords * 8)), .local_set 3 ]
    ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    ++ [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
       , .i64_store (i64MemArg CANON_OUTPUT_BASE)
       , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
       , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  obtain ⟨obsLifted, hcoreLifted⟩ := stepsHalt_lift_caller hhCore _ rfl hncCore
    { cfC1 with labels := [{ lfFunc with rest := contAfterCall }] }
    { lfFunc with rest := contAfterCall } [] rfl []
  have hcallPre : ∃ evCall, StepsTo m 9
      { mem := m2, cost := ((costA2.add ZERO_SCRATCH_COST).add { alu := 2 }).add (copyWordsCost stateWords),
        frames := [{ cfC1 with labels := [{ lfFunc with rest := contAfterCopyIn }] }] }
      { mem := m2, cost := costBeforeCall,
        frames :=
          [{ locals := (wasmArgsOfIRInput inpIR ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
             resultArity := 1
             labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] },
           { cfC1 with labels := [{ lfFunc with rest := contAfterCall }] }] }
      evCall := by
    constructor
    have hstEq : inpIR.inWords.length = stateWords := hstLen
    dsimp only [contAfterCopyIn, contAfterCall]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    apply StepsTo.step step_i64_const
    apply StepsTo.step (step_local_get hcfC1_0)
    apply StepsTo.step step_i32_const
    apply StepsTo.step (step_i32_sub m m2 _ cfC1 lfFunc [] _ 1#32 _ _)
    apply StepsTo.step (step_i64_extend_i32_u m m2 _ cfC1 lfFunc [] _ _ _)
    rw [hsubExt]
    apply StepsTo.step (step_local_get hcfC1_4)
    apply StepsTo.step (step_local_get hcfC1_5)
    apply StepsTo.step (step_local_get hcfC1_6)
    apply StepsTo.step (step_call_irCore m prog m2 _ cfC1 lfFunc [] _ _ _ _ _ [] contAfterCall rfl rfl)
    have hargsEq : wasmArgsOfIRInput inpIR =
        [.i64 (BitVec.ofNat 64 stateWords), .i64 (BitVec.ofNat 64 hIdx),
         .i64 (argWords.getD 0 0#64), .i64 (argWords.getD 1 0#64), .i64 (argWords.getD 2 0#64)] := by
      simp [wasmArgsOfIRInput, inpIR, IRInput.ofMachine, hstLen]
    rw [hargsEq]
    have hcEq :
        (((((((((((costA2.add ZERO_SCRATCH_COST).add { alu := 2 }).add (copyWordsCost stateWords)).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { call := 1 } =
        costBeforeCall := by
      dsimp only [costBeforeCall]
      cases (((costA2.add ZERO_SCRATCH_COST).add { alu := 2 }).add (copyWordsCost stateWords))
      simp [WasmCostVec.add]
    rw [hcEq]
    exact StepsTo.refl _
  obtain ⟨evCall, hcallPre⟩ := hcallPre
  -- Prefix composition up to return of `ir_core`
  have hprefix : ∃ evP, StepsTo m (22 + na0 + na1 + na2 + ZERO_SCRATCH_STEPS + 2 + copyWordsSteps stateWords + 9 + nCore)
      { mem := m0, cost := WasmCostVec.zero, frames := [cf0] }
      { mem := m3, cost := cost3,
        frames := [{ cfC1 with labels := [{ lfFunc with vals := [.i64 res.reply], rest := contAfterCall }] }] }
      evP := by
    have h0' : StepsTo m na0
        { mem := m0, cost := costChecks, frames := [{ cf0 with labels := [{ lfFunc with rest := contAfterChecks }] }] }
        { mem := m0, cost := costA0, frames := [{ cfA0 with labels := [{ lfFunc with rest := contArg2 }] }] }
        evA0 := by simpa only [contAfterChecks, contArg2, contAfterArgs, List.append_assoc, List.cons_append, List.nil_append] using hstepA0
    have h1' : StepsTo m na1
        { mem := m0, cost := costA0, frames := [{ cfA0 with labels := [{ lfFunc with rest := contArg2 }] }] }
        { mem := m0, cost := costA1, frames := [{ cfA1 with labels := [{ lfFunc with rest := contArg3 }] }] }
        evA1 := by simpa only [contArg2, contArg3, contAfterArgs, List.append_assoc, List.cons_append, List.nil_append] using hstepA1
    have h2' : StepsTo m na2
        { mem := m0, cost := costA1, frames := [{ cfA1 with labels := [{ lfFunc with rest := contArg3 }] }] }
        { mem := m0, cost := costA2, frames := [{ cfA2 with labels := [{ lfFunc with rest := contAfterArgs }] }] }
        evA2 := by simpa only [contArg3, contAfterArgs, List.append_assoc, List.cons_append, List.nil_append] using hstepA2
    have hZ' : StepsTo m ZERO_SCRATCH_STEPS
        { mem := m0, cost := costA2, frames := [{ cfA2 with labels := [{ lfFunc with rest := contAfterArgs }] }] }
        { mem := m1, cost := costA2.add ZERO_SCRATCH_COST, frames := [{ cfZ with labels := [{ lfFunc with rest := contAfterZero }] }] }
        evZ := by simpa only [contAfterArgs, contAfterZero, List.append_assoc] using hzero
    have hCore' : StepsTo m nCore
        { mem := m2, cost := costBeforeCall,
          frames :=
            [{ locals := (wasmArgsOfIRInput inpIR ++ List.replicate 12 (Val.i64 0#64) ++ [Val.i32 0#32]).toArray
               resultArity := 1
               labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := compileProgBody prog }] },
             { cfC1 with labels := [{ lfFunc with rest := contAfterCall }] }] }
        { mem := m3, cost := cost3,
          frames := [{ cfC1 with labels := [{ lfFunc with vals := [.i64 res.reply], rest := contAfterCall }] }] }
        obsLifted := by simpa [List.reverse_singleton] using hcoreLifted
    exact ⟨_, (((((((hchecks.trans h0').trans h1').trans h2').trans hZ').trans hsetS0).trans hcopyIn).trans hcallPre).trans hCore'⟩
  obtain ⟨evP, hprefix⟩ := hprefix
  -- Memory preservation helper before `WASM_IN_BASE` on `m3`
  have hm3PreM0 : ∀ addr, addr < WASM_IN_BASE → m3.bytes.getD addr 0 = m0.bytes.getD addr 0 := by
    intro addr hlt
    rw [hm3Pre addr (by unfold WASM_IN_BASE WASM_OUT_BASE at *; omega),
        hm2Out addr (Or.inl hlt),
        hm1Pre addr hlt]
  have hcostA2Bnd : costA2.le { alu := 29, mem := 3, branch := 7 } := by
    have h0 := hcostA0; have h1 := hcostA1; have h2 := hcostA2
    dsimp only [costChecks] at h0
    cases costA0; cases costA1; cases costA2
    simp only [WasmCostVec.add, WasmCostVec.le] at h0 h1 h2 ⊢
    omega
  have hbRet0 : (0#32 : BitVec 32).toNat + (i64MemArg WASM_RET_BASE).offset + 8 ≤ m3.bytes.size := by
    rw [hm3Sz]; simp [i64MemArg, WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
  have hstRead : readWasmWord m3 ((0#32 : BitVec 32).toNat + (i64MemArg WASM_RET_BASE).offset) = res.status := by
    simpa [i64MemArg, readWasmRetStatus] using hm3St
  -- Branch on `res.status = 0#64` (reject) vs `res.status ≠ 0#64` (accept)
  by_cases hrej : res.status = 0#64
  · -- REJECTED path: returns `0xFFFFFFFF#32` immediately without touching `stateRegion`!
    have hexpRet : expectedRet = 0xFFFFFFFF#32 := by simp [expectedRet, hrej]
    let costFinal : WasmCostVec := cost3.add { alu := 4, mem := 1, branch := 2 }
    have hrejHalt : ∃ evR, StepsHalt m 7
        { mem := m3, cost := cost3,
          frames := [{ cfC1 with labels := [{ lfFunc with vals := [.i64 res.reply], rest := contAfterCall }] }] }
        [.i32 0xFFFFFFFF#32] m3 costFinal evR := by
      constructor
      dsimp only [contAfterCall]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply StepsHalt.step (step_drop m m3 _ cfC1 lfFunc [] (.i64 res.reply) [] _)
      apply StepsHalt.step step_i32_const
      apply StepsHalt.step (step_i64_load hbRet0)
      rw [hstRead, hrej]
      apply StepsHalt.step (step_i64_eqz m m3 _ cfC1 lfFunc [] 0#64 [] _)
      simp only [beq_self_eq_true, boolToI32]
      apply StepsHalt.step (step_if_empty m m3 _ cfC1 .func 1 1 [] 1#32 [] _ none _)
      simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte]
      apply StepsHalt.step step_i32_const
      have hcR :
          (((((((cost3.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { branch := 1 }) =
          costFinal := by dsimp only [costFinal]; cases cost3; simp [WasmCostVec.add]
      apply StepsHalt.halt
      rw [← hcR]
      exact step_return_top m m3 _ cfC1
        { kind := .if_, arity := 0, resultArity := 0, vals := [], rest := [] }
        _ (.i32 0xFFFFFFFF#32) [] [] (by rw [harC1, harZ, harA2, harA1, harA0])
    obtain ⟨evR, hrejHalt⟩ := hrejHalt
    have htotal := hprefix.transHalt hrejHalt
    have hfuelLe :
        22 + na0 + na1 + na2 + ZERO_SCRATCH_STEPS + 2 + copyWordsSteps stateWords + 9 + nCore + 7 ≤
        canonMachineFuel prog stateWords maxEffs := by
      unfold canonMachineFuel copyWordsSteps at *; omega
    have hexec : execModule m "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
        m0 (canonMachineFuel prog stateWords maxEffs) = .ok [.i32 expectedRet] m3 costFinal := by
      rw [hexpRet, h8argsEq]
      exact execModule_of_stepsHalt (fidx := 1) (by simp [m, compileIRToWasmCanonMachine, findExportedFunc])
        (by simp [m, compileIRToWasmCanonMachine, initExecState, funcTypeOf?, handleFrameType,
                  compileMachineHandleFrame, Val.typeOf, Val.default, cf0]; rfl)
        htotal hfuelLe
    refine ⟨m3, costFinal, hexec, hm3Pg, hm3Sz, ?_, ?_, ?_, fun hne => absurd hrej hne⟩
    · have h1 := hcost3
      dsimp only [costFinal, costBeforeCall] at h1 ⊢
      unfold canonMachineCostVec
      unfold ZERO_SCRATCH_COST copyWordsCost at h1 ⊢
      cases costA2; cases cost3
      simp only [WasmCostVec.add, WasmCostVec.le] at hcostA2Bnd h1 ⊢
      omega
    · rw [readBytes_eq_of_getD m3 m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len
            (fun i hi => hm3PreM0 _ (by simp [standardPrivateLayout] at hi ⊢; unfold WASM_IN_BASE; omega))]
      exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
        (by rw [hstBytesLen]; exact hswRegion) hinFit hent
    · intro _
      rw [readBytes_eq_of_getD m3 m0 standardPrivateLayout.stateRegion.base stateBytes.length
            (fun i hi => hm3PreM0 _ (by rw [hstBytesLen] at hi; simp [standardPrivateLayout] at hswRegion ⊢; unfold WASM_IN_BASE; omega))]
      -- `m0` has `stateBytes` written at `stateRegion.base`
      dsimp only [m0, preparePrivateMem, stateBytes]
      have hdisjE : standardPrivateLayout.stateRegion.base + (encodeWordsLE stWords).length ≤ standardPrivateLayout.entropyRegion.base := by
        rw [encodeWordsLE_length, hstLen]; simp [standardPrivateLayout] at hswRegion ⊢; omega
      have hdisjI : standardPrivateLayout.stateRegion.base + (encodeWordsLE stWords).length ≤ standardPrivateLayout.inputRegion.base := by
        rw [encodeWordsLE_length, hstLen]; simp [standardPrivateLayout] at hswRegion ⊢; omega
      rw [readBytes_writeBytes_disjoint _ _ _ _ _ (Or.inr hdisjE),
          readBytes_writeBytes_disjoint _ _ _ _ _ (Or.inr hdisjI),
          readBytes_writeBytes_exact initMem _ (encodeWordsLE stWords) (by rw [hsz, encodeWordsLE_length, hstLen]; simp [standardPrivateLayout] at hswRegion ⊢; unfold WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)]
  · -- ACCEPTED path (`res.status ≠ 0#64`): copies `outBuf -> stateRegion`, writes `reply -> outputRegion`, copies `effects -> effectRegion`
    have hexpRet : expectedRet = (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32 := by
      simp [expectedRet, hrej]
    have hbeq0 : (res.status == 0#64) = false := beq_false_of_ne hrej
    -- Step 5a: drop, load status, check eqz (false), set local 3 := stateWords * 8
    let cfS1 : CallFrame := { cfC1 with locals := cfC1.locals.set! 3 (.i32 (BitVec.ofNat 32 (8 * stateWords))) }
    have hcfS1Sz : cfS1.locals.size = cf0.locals.size := by simp [cfS1, hszC1, hcfS0Sz]
    have hcfS1_3 : cfS1.locals[3]? = some (.i32 (BitVec.ofNat 32 (8 * stateWords))) := by
      simp only [cfS1]; rw [array_getElem?_set! cfC1.locals 3 3 _ (by omega)]; simp
    let contAfterCopyOut : List Instr :=
      [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
      , .i64_store (i64MemArg CANON_OUTPUT_BASE)
      , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
      , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
      ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
      ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
    have haccPre : ∃ evA, StepsTo m 8
        { mem := m3, cost := cost3,
          frames := [{ cfC1 with labels := [{ lfFunc with vals := [.i64 res.reply], rest := contAfterCall }] }] }
        { mem := m3, cost := cost3.add { alu := 5, mem := 1, branch := 1 },
          frames := [{ cfS1 with labels := [{ lfFunc with rest := copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3 ++ contAfterCopyOut }] }] }
        evA := by
      constructor
      have hmulComm : stateWords * 8 = 8 * stateWords := Nat.mul_comm _ _
      dsimp only [contAfterCall, contAfterCopyOut]
      simp only [List.append_assoc, List.cons_append, List.nil_append, hmulComm]
      apply StepsTo.step (step_drop m m3 _ cfC1 lfFunc [] (.i64 res.reply) [] _)
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i64_load hbRet0)
      rw [hstRead]
      apply StepsTo.step (step_i64_eqz m m3 _ cfC1 lfFunc [] res.status [] _)
      rw [hbeq0]; simp only [boolToI32]
      apply StepsTo.step (step_if_empty m m3 _ cfC1 .func 1 1 [] 0#32 [] _ none _)
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      apply StepsTo.step step_end_empty_label
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_local_set (cf := cfC1) (lf := lfFunc) (by omega))
      have hc :
          (((((((cost3.add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }) =
          cost3.add { alu := 5, mem := 1, branch := 1 } := by cases cost3; simp [WasmCostVec.add]
      rw [hc]
      exact StepsTo.refl _
    obtain ⟨evA, haccPre⟩ := haccPre
    -- Step 5b: copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
    obtain ⟨cfC2, m4, evC2, hcopyOut, hszC2, harC2, hothC2, hm4Pg, hm4Sz, hm4Cp, hm4Out⟩ :=
      copyWordsLoop_simulates m WASM_OUT_BASE CANON_STATE_BASE 3 stateWords hsw (by decide)
        (by unfold WASM_OUT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
        (by unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
        (Or.inr (by unfold CANON_STATE_BASE WASM_OUT_BASE MAX_ARRAY_LEN at *; omega))
        m3 (cost3.add { alu := 5, mem := 1, branch := 1 }) cfS1 lfFunc [] contAfterCopyOut
        (by omega) hcfS1_3 rfl hm3Pg hm3Sz
    -- Step 5c: store reply to CANON_OUTPUT_BASE, compute local 3 := effCount * 32
    have hbRet8 : (0#32 : BitVec 32).toNat + (i64MemArg (WASM_RET_BASE + 8)).offset + 8 ≤ m4.bytes.size := by
      rw [hm4Sz]; simp [i64MemArg, WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
    have hbOut0 : (0#32 : BitVec 32).toNat + (i64MemArg CANON_OUTPUT_BASE).offset + 8 ≤ m4.bytes.size := by
      rw [hm4Sz]; simp [i64MemArg, CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
    have hOutFit4 : CANON_OUTPUT_BASE + 8 ≤ m4.bytes.size := by
      rw [hm4Sz]; simp [CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
    have hrepRead4 : readWasmWord m4 ((0#32 : BitVec 32).toNat + (i64MemArg (WASM_RET_BASE + 8)).offset) = res.reply := by
      have heq : readWasmWord m4 (WASM_RET_BASE + 8) = readWasmWord m3 (WASM_RET_BASE + 8) :=
        readWasmWord_eq_of_getD m4 m3 (WASM_RET_BASE + 8)
          (by rw [hm4Sz]; simp [WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
          (by rw [hm3Sz]; simp [WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
          (fun i hi => hm4Out _ (Or.inr (by unfold CANON_STATE_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)))
      simpa [i64MemArg, readWasmRetReply] using heq.trans hm3Rep
    obtain ⟨m5, hm5⟩ : ∃ m5, m5 = writeWasmWord m4 CANON_OUTPUT_BASE res.reply := ⟨_, rfl⟩
    have hm5Pg : m5.pages = WASM_PAGES := by rw [hm5]; exact (writeWasmWord_pages m4 _ res.reply hOutFit4).trans hm4Pg
    have hm5Sz : m5.bytes.size = WASM_MEM_BYTES := by rw [hm5]; exact (writeWasmWord_size m4 _ res.reply hOutFit4).trans hm4Sz
    have hbRet16 : (0#32 : BitVec 32).toNat + (i64MemArg (WASM_RET_BASE + 16)).offset + 8 ≤ m5.bytes.size := by
      rw [hm5Sz]; simp [i64MemArg, WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE]
    have heffRead5 : readWasmWord m5 ((0#32 : BitVec 32).toNat + (i64MemArg (WASM_RET_BASE + 16)).offset) =
        BitVec.ofNat 64 res.effects.length := by
      have heq54 : readWasmWord m5 (WASM_RET_BASE + 16) = readWasmWord m4 (WASM_RET_BASE + 16) :=
        readWasmWord_eq_of_getD m5 m4 (WASM_RET_BASE + 16)
          (by rw [hm5Sz]; simp [WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
          (by rw [hm4Sz]; simp [WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
          (fun i hi => by
            rw [hm5]
            exact writeWasmWord_getD_outside m4 CANON_OUTPUT_BASE _ res.reply hOutFit4
              (Or.inr (by unfold CANON_OUTPUT_BASE WASM_RET_BASE; omega)))
      have heq43 : readWasmWord m4 (WASM_RET_BASE + 16) = readWasmWord m3 (WASM_RET_BASE + 16) :=
        readWasmWord_eq_of_getD m4 m3 (WASM_RET_BASE + 16)
          (by rw [hm4Sz]; simp [WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
          (by rw [hm3Sz]; simp [WASM_RET_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
          (fun i hi => hm4Out _ (Or.inr (by unfold CANON_STATE_BASE WASM_RET_BASE MAX_ARRAY_LEN at *; omega)))
      simpa [i64MemArg, readWasmRetEffCnt] using (heq54.trans heq43).trans hm3EffC
    have hshl5 : BitVec.shiftLeft (BitVec.ofNat 32 (BitVec.ofNat 64 res.effects.length).toNat) ((5#32 : BitVec 32).toNat % 32) =
        BitVec.ofNat 32 (8 * (4 * res.effects.length)) := by
      apply BitVec.eq_of_toNat_eq
      have hlt : res.effects.length ≤ 3 := by omega
      rw [show (5#32 : BitVec 32).toNat % 32 = 5 from by decide,
          show (BitVec.ofNat 64 res.effects.length).toNat = res.effects.length from by rw [BitVec.toNat_ofNat]; omega]
      change ((BitVec.ofNat 32 res.effects.length) <<< 5).toNat = (BitVec.ofNat 32 (8 * (4 * res.effects.length))).toNat
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show res.effects.length < 2 ^ 32 by omega),
          Nat.shiftLeft_eq]
      omega
    let cfS2 : CallFrame := { cfC2 with locals := cfC2.locals.set! 3 (.i32 (BitVec.ofNat 32 (8 * (4 * res.effects.length)))) }
    have hcfS2Sz : cfS2.locals.size = cf0.locals.size := by simp [cfS2, hszC2, hcfS1Sz]
    have hcfS2_3 : cfS2.locals[3]? = some (.i32 (BitVec.ofNat 32 (8 * (4 * res.effects.length)))) := by
      simp only [cfS2]; rw [array_getElem?_set! cfC2.locals 3 3 _ (by omega)]; simp
    let contTail : List Instr := [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
    let costAfterMid : WasmCostVec :=
      ((cost3.add { alu := 5, mem := 1, branch := 1 }).add (copyWordsCost stateWords)).add { alu := 7, mem := 3 }
    have hmid : ∃ evM, StepsTo m 10
        { mem := m4, cost := (cost3.add { alu := 5, mem := 1, branch := 1 }).add (copyWordsCost stateWords),
          frames := [{ cfC2 with labels := [{ lfFunc with rest := contAfterCopyOut }] }] }
        { mem := m5, cost := costAfterMid,
          frames := [{ cfS2 with labels := [{ lfFunc with rest := copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3 ++ contTail }] }] }
        evM := by
      constructor
      dsimp only [contAfterCopyOut, contTail]
      simp only [List.cons_append, List.nil_append]
      apply StepsTo.step step_i32_const
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i64_load (lf := lfFunc) hbRet8)
      rw [hrepRead4]
      apply StepsTo.step (step_i64_store (lf := lfFunc) hbOut0)
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, i64MemArg]; rw [← hm5]
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i64_load (lf := lfFunc) hbRet16)
      rw [heffRead5]
      apply StepsTo.step (step_i32_wrap_i64 m m5 _ cfC2 lfFunc [] _ [] _)
      apply StepsTo.step step_i32_const
      apply StepsTo.step (step_i32_shl m m5 _ cfC2 lfFunc [] _ 5#32 [] _)
      rw [hshl5]
      apply StepsTo.step (step_local_set (cf := cfC2) (lf := lfFunc) (by omega))
      have hc :
          ((((((((((((cost3.add { alu := 5, mem := 1, branch := 1 }).add (copyWordsCost stateWords)).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { mem := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) =
          costAfterMid := by
        dsimp only [costAfterMid]
        cases ((cost3.add { alu := 5, mem := 1, branch := 1 }).add (copyWordsCost stateWords))
        simp [WasmCostVec.add]
      rw [hc]
      exact StepsTo.refl _
    obtain ⟨evM, hmid⟩ := hmid
    -- Step 5d: copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    obtain ⟨cfC3, mFinal, evC3, hcopyEff, hszC3, harC3, hothC3, hmFPg, hmFSz, hmFCp, hmFOut⟩ :=
      copyWordsLoop_simulates m WASM_EFFECT_BASE CANON_EFFECT_BASE 3 (4 * res.effects.length)
        (by unfold MAX_ARRAY_LEN; omega) (by decide)
        (by unfold WASM_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
        (by unfold CANON_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
        (Or.inr (by unfold CANON_EFFECT_BASE WASM_EFFECT_BASE; omega))
        m5 costAfterMid cfS2 lfFunc [] contTail (by omega) hcfS2_3 rfl hm5Pg hm5Sz
    have hcfC3_3 : cfC3.locals[3]? = some (.i32 (BitVec.ofNat 32 (8 * (4 * res.effects.length)))) :=
      (hothC3 3 (by decide)).trans hcfS2_3
    -- Step 5e: return `((effLen <<< 24) ||| 8#32)`
    let costFinal : WasmCostVec := (costAfterMid.add (copyWordsCost (4 * res.effects.length))).add { alu := 5 }
    have hretValEq :
        (BitVec.shiftLeft (BitVec.ofNat 32 (8 * (4 * res.effects.length))) ((24#32 : BitVec 32).toNat % 32)) ||| 8#32 =
        expectedRet := by
      rw [hexpRet, show 8 * (4 * res.effects.length) = res.effects.length * 32 from by omega,
          show (24#32 : BitVec 32).toNat % 32 = 24 from by decide]
      rfl
    have htail : ∃ evT, StepsHalt m 6
        { mem := mFinal, cost := costAfterMid.add (copyWordsCost (4 * res.effects.length)),
          frames := [{ cfC3 with labels := [{ lfFunc with rest := contTail }] }] }
        [.i32 expectedRet] mFinal costFinal evT := by
      constructor
      dsimp only [contTail]
      apply StepsHalt.step (step_local_get hcfC3_3)
      apply StepsHalt.step step_i32_const
      apply StepsHalt.step (step_i32_shl m mFinal _ cfC3 lfFunc [] _ 24#32 [] _)
      apply StepsHalt.step step_i32_const
      apply StepsHalt.step (step_i32_or m mFinal _ cfC3 lfFunc [] _ 8#32 [] _)
      rw [hretValEq]
      have hc :
          ((((((costAfterMid.add (copyWordsCost (4 * res.effects.length))).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }) =
          costFinal := by
        dsimp only [costFinal]
        cases (costAfterMid.add (copyWordsCost (4 * res.effects.length)))
        simp [WasmCostVec.add]
      rw [hc]
      exact StepsHalt.halt (step_end_func_top m mFinal costFinal cfC3 lfFunc (.i32 expectedRet) rfl)
    obtain ⟨evT, htail⟩ := htail
    -- Compose full accepted execution
    have htotal := ((((hprefix.trans haccPre).trans hcopyOut).trans hmid).trans hcopyEff).transHalt htail
    have hfuelLe :
        22 + na0 + na1 + na2 + ZERO_SCRATCH_STEPS + 2 + copyWordsSteps stateWords + 9 + nCore +
        8 + copyWordsSteps stateWords + 10 + copyWordsSteps (4 * res.effects.length) + 6 ≤
        canonMachineFuel prog stateWords maxEffs := by
      unfold canonMachineFuel copyWordsSteps at *; omega
    have hexec : execModule m "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
        m0 (canonMachineFuel prog stateWords maxEffs) = .ok [.i32 expectedRet] mFinal costFinal := by
      rw [h8argsEq]
      exact execModule_of_stepsHalt (fidx := 1) (by simp [m, compileIRToWasmCanonMachine, findExportedFunc])
        (by simp [m, compileIRToWasmCanonMachine, initExecState, funcTypeOf?, handleFrameType,
                  compileMachineHandleFrame, Val.typeOf, Val.default, cf0]; rfl)
        htotal hfuelLe
    refine ⟨mFinal, costFinal, hexec, hmFPg, hmFSz, ?_, ?_, fun hz => absurd hz hrej, ?_⟩
    · -- Cost bound
      have h1 := hcost3
      dsimp only [costFinal, costAfterMid, costBeforeCall] at h1 ⊢
      unfold canonMachineCostVec
      unfold ZERO_SCRATCH_COST copyWordsCost at h1 ⊢
      cases costA2; cases cost3
      simp only [WasmCostVec.add, WasmCostVec.le] at hcostA2Bnd h1 ⊢
      omega
    · -- Secret region preserved
      have hsecM0 : readBytes mFinal standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
          readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
        apply readBytes_eq_of_getD
        intro i hi
        have hsecB : standardPrivateLayout.secretRegion.base = CANON_SECRET_BASE := rfl
        have hsecL : standardPrivateLayout.secretRegion.len = CANON_SECRET_LEN := rfl
        rw [hsecB]; rw [hsecL] at hi
        have g6 := hmFOut (CANON_SECRET_BASE + i) (Or.inr (by unfold CANON_EFFECT_BASE CANON_SECRET_BASE; omega))
        have g5 : m5.bytes.getD (CANON_SECRET_BASE + i) 0 = m4.bytes.getD (CANON_SECRET_BASE + i) 0 := by
          rw [hm5]
          exact writeWasmWord_getD_outside m4 CANON_OUTPUT_BASE (CANON_SECRET_BASE + i) res.reply hOutFit4
            (Or.inr (by unfold CANON_OUTPUT_BASE CANON_SECRET_BASE; omega))
        have g4 := hm4Out (CANON_SECRET_BASE + i) (Or.inr (by unfold CANON_STATE_BASE CANON_SECRET_BASE MAX_ARRAY_LEN at *; omega))
        have g3 := hm3PreM0 (CANON_SECRET_BASE + i) (by unfold CANON_SECRET_LEN at hi; unfold CANON_SECRET_BASE WASM_IN_BASE; omega)
        rw [g6, g5, g4, g3]
      rw [hsecM0]
      exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem stateBytes inputBytes entropyBytes
        (by rw [hstBytesLen]; exact hswRegion) hinFit hent
    · -- Accepted postconditions: unpackFrameRet, stateRegion, outputRegion, effectRegion
      intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- unpackFrameRet
        rw [hexpRet]
        have heffLt : res.effects.length ≤ 3 := by omega
        rcases (show res.effects.length = 0 ∨ res.effects.length = 1 ∨ res.effects.length = 2 ∨ res.effects.length = 3 by omega) with
          h | h | h | h <;> (rw [h]; decide)
      · -- stateRegion = encodeWordsLE res.outWords
        have houtLen : res.outWords.length = stateWords := by
          rw [← hm3OutW, readWasmOutWords_length, hswOut]
        rw [hstBytesLen, show stateWords * 8 = res.outWords.length * 8 from by rw [houtLen]]
        change readBytes mFinal CANON_STATE_BASE (res.outWords.length * 8) = encodeWordsLE res.outWords
        apply readBytes_eq_encodeWordsLE mFinal CANON_STATE_BASE res.outWords
          (by rw [hmFSz, houtLen]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
        intro k hk
        have hks : k < stateWords := by omega
        have heq65 : readWasmWord mFinal (CANON_STATE_BASE + 8 * k) = readWasmWord m5 (CANON_STATE_BASE + 8 * k) :=
          readWasmWord_eq_of_getD mFinal m5 (CANON_STATE_BASE + 8 * k)
            (by rw [hmFSz]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
            (by rw [hm5Sz]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
            (fun i hi => hmFOut _ (Or.inl (by unfold CANON_STATE_BASE CANON_EFFECT_BASE MAX_ARRAY_LEN at *; omega)))
        have heq54 : readWasmWord m5 (CANON_STATE_BASE + 8 * k) = readWasmWord m4 (CANON_STATE_BASE + 8 * k) :=
          readWasmWord_eq_of_getD m5 m4 (CANON_STATE_BASE + 8 * k)
            (by rw [hm5Sz]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
            (by rw [hm4Sz]; unfold CANON_STATE_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE MAX_ARRAY_LEN at *; omega)
            (fun i hi => by
              rw [hm5]
              exact writeWasmWord_getD_outside m4 CANON_OUTPUT_BASE _ res.reply hOutFit4
                (Or.inl (by unfold CANON_STATE_BASE CANON_OUTPUT_BASE MAX_ARRAY_LEN at *; omega)))
        rw [heq65, heq54, hm4Cp k hks]
        have hget := congrArg (fun l => l.getD k 0#64) hm3OutW
        rw [readWasmOutWords_getD m3 prog.outWords k (by omega)] at hget
        exact hget
      · -- outputRegion = encodeU64LE res.reply
        change readBytes mFinal CANON_OUTPUT_BASE 8 = encodeU64LE res.reply
        rw [readBytes_eq_encodeU64LE_of_readWasmWord mFinal CANON_OUTPUT_BASE
              (by rw [hmFSz]; simp [CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])]
        have heq65 : readWasmWord mFinal CANON_OUTPUT_BASE = readWasmWord m5 CANON_OUTPUT_BASE :=
          readWasmWord_eq_of_getD mFinal m5 CANON_OUTPUT_BASE
            (by rw [hmFSz]; simp [CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
            (by rw [hm5Sz]; simp [CANON_OUTPUT_BASE, WASM_MEM_BYTES, WASM_PAGES, WASM_PAGE_SIZE])
            (fun i hi => hmFOut _ (Or.inl (by unfold CANON_OUTPUT_BASE CANON_EFFECT_BASE; omega)))
        rw [heq65, hm5, readWasmWord_write_same m4 CANON_OUTPUT_BASE res.reply hOutFit4]
      · -- effectRegion = encodeEffectsLE res.effects
        let flat := res.effects.flatMap fun e => [e.tag, e.arg0, e.arg1, e.arg2]
        have hflatLen : flat.length = 4 * res.effects.length := by
          dsimp only [flat]
          induction res.effects with
          | nil => simp
          | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
        change readBytes mFinal CANON_EFFECT_BASE (res.effects.length * 32) = encodeWordsLE flat
        rw [show res.effects.length * 32 = flat.length * 8 from by rw [hflatLen]; omega]
        apply readBytes_eq_encodeWordsLE mFinal CANON_EFFECT_BASE flat
          (by rw [hmFSz, hflatLen]; unfold CANON_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
        intro k hk
        rw [hflatLen] at hk
        rw [hmFCp k hk]
        have heq54 : readWasmWord m5 (WASM_EFFECT_BASE + 8 * k) = readWasmWord m4 (WASM_EFFECT_BASE + 8 * k) :=
          readWasmWord_eq_of_getD m5 m4 (WASM_EFFECT_BASE + 8 * k)
            (by rw [hm5Sz]; unfold WASM_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
            (by rw [hm4Sz]; unfold WASM_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
            (fun i hi => by
              rw [hm5]
              exact writeWasmWord_getD_outside m4 CANON_OUTPUT_BASE _ res.reply hOutFit4
                (Or.inr (by unfold CANON_OUTPUT_BASE WASM_EFFECT_BASE; omega)))
        have heq43 : readWasmWord m4 (WASM_EFFECT_BASE + 8 * k) = readWasmWord m3 (WASM_EFFECT_BASE + 8 * k) :=
          readWasmWord_eq_of_getD m4 m3 (WASM_EFFECT_BASE + 8 * k)
            (by rw [hm4Sz]; unfold WASM_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
            (by rw [hm3Sz]; unfold WASM_EFFECT_BASE WASM_MEM_BYTES WASM_PAGES WASM_PAGE_SIZE; omega)
            (fun i hi => hm4Out _ (Or.inr (by unfold CANON_STATE_BASE WASM_EFFECT_BASE MAX_ARRAY_LEN at *; omega)))
        rw [heq54, heq43]
        exact readWasmWord_effects_flat m3 res.effects hm3Effs k hk

/-- **Unconditional Two-Run Secret Noninterference for Canonical Stateful-Machine Wasm Modules**. -/
theorem compileIRToWasmCanonMachine_secret_ni (prog : IRProg) (hwf : prog.wf)
    (stateWords numHandlers : Nat)
    (hsw : stateWords ≤ MAX_ARRAY_LEN) (hswOut : prog.outWords = stateWords)
    (hswRegion : stateWords * 8 ≤ standardPrivateLayout.stateRegion.len)
    (hnh : numHandlers < 2 ^ 31)
    (stWords : List U64) (hstLen : stWords.length = stateWords)
    (hIdx : Nat) (hhIdx : hIdx < numHandlers)
    (argWords : List U64) (hargsLe : argWords.length ≤ 3)
    (entropyBytes : List UInt8) (hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len)
    (mem1 mem2 : WasmMem)
    (hp1 : mem1.pages = WASM_PAGES) (hs1 : mem1.bytes.size = WASM_MEM_BYTES)
    (hp2 : mem2.pages = WASM_PAGES) (hs2 : mem2.bytes.size = WASM_MEM_BYTES)
    {res : IRResult}
    (heval : evalIRProg prog
      (IRInput.ofMachine stWords (BitVec.ofNat 64 hIdx)
        (argWords.getD 0 0#64) (argWords.getD 1 0#64) (argWords.getD 2 0#64)) = some res)
    (maxEffs : Nat) (hmaxEffs : maxEffs ≤ 3) (heffLen : res.effects.length ≤ maxEffs) :
    let m := compileIRToWasmCanonMachine prog stateWords numHandlers
    let stateBytes := encodeWordsLE stWords
    let inputBytes := encodeWordsLE argWords
    let m1 := preparePrivateMem standardPrivateLayout mem1 stateBytes inputBytes entropyBytes
    let m2 := preparePrivateMem standardPrivateLayout mem2 stateBytes inputBytes entropyBytes
    ∀ ret1 f1 c1 ret2 f2 c2,
      execModule m "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
        m1 (canonMachineFuel prog stateWords maxEffs) = .ok [.i32 ret1] f1 c1 →
      execModule m "handle_frame"
        [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
        m2 (canonMachineFuel prog stateWords maxEffs) = .ok [.i32 ret2] f2 c2 →
      ret1 = ret2 ∧
      let (st1, oLen1, eLen1) := unpackFrameRet ret1
      let (st2, oLen2, eLen2) := unpackFrameRet ret2
      extractPublicReplyMem standardPrivateLayout f1 st1 stateBytes.length oLen1 eLen1 =
        extractPublicReplyMem standardPrivateLayout f2 st2 stateBytes.length oLen2 eLen2 := by
  intro m stateBytes inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
  obtain ⟨fm1, cm1, he1, _, _, _, _, hrej1, hacc1⟩ :=
    compileIRToWasmCanonMachine_simulates prog hwf stateWords numHandlers hsw hswOut hswRegion hnh
      stWords hstLen hIdx hhIdx argWords hargsLe entropyBytes hent mem1 hp1 hs1 heval maxEffs hmaxEffs heffLen
  obtain ⟨fm2, cm2, he2, _, _, _, _, hrej2, hacc2⟩ :=
    compileIRToWasmCanonMachine_simulates prog hwf stateWords numHandlers hsw hswOut hswRegion hnh
      stWords hstLen hIdx hhIdx argWords hargsLe entropyBytes hent mem2 hp2 hs2 heval maxEffs hmaxEffs heffLen
  rw [h1] at he1; cases he1
  rw [h2] at he2; cases he2
  refine ⟨rfl, ?_⟩
  by_cases hrej : res.status = 0#64
  · have hst1 := hrej1 hrej
    have hst2 := hrej2 hrej
    dsimp only [stateBytes]
    simp only [hrej, ↓reduceIte, show unpackFrameRet 0xFFFFFFFF#32 = (0xFFFFFFFF#32, 0, 0) from by decide,
      extractPublicReplyMem, readBytes, hst1, hst2]
  · obtain ⟨hunp1, hst1, hout1, heff1⟩ := hacc1 hrej
    obtain ⟨_, hst2, hout2, heff2⟩ := hacc2 hrej
    dsimp only [stateBytes]
    simp only [hunp1, extractPublicReplyMem, hst1, hst2, hout1, hout2, heff1, heff2]


/-! ============================================================================
    10E. Canonical-ABI IR Combinators & 4 Canonical Private-ABI Wasm Modules
    ============================================================================ -/

/-- Map WrelaIR 1-indexed effect tags (`tag = 1#64`) to Canonical 0-indexed tags (`0#64`). -/
def mapCanonEffTag (e : EffectRecord) : EffectRecord :=
  { e with tag := if e.tag == 1#64 then 0#64 else e.tag }

/-- Generic IR AST combinator replacing `.emitEffect oldTag a0 a1 a2` with
    `.emitEffect newTag a0 a1 a2`. -/
noncomputable def remapEffectTag (oldTag newTag : Slot) : IRStmt → IRStmt
  | .nop => .nop
  | .seq s1 s2 => .seq (remapEffectTag oldTag newTag s1) (remapEffectTag oldTag newTag s2)
  | .ifThenElse c t e => .ifThenElse c (remapEffectTag oldTag newTag t) (remapEffectTag oldTag newTag e)
  | .whileLoop b c body => .whileLoop b c (remapEffectTag oldTag newTag body)
  | .emitEffect t a0 a1 a2 =>
      .emitEffect (if t == oldTag then newTag else t) a0 a1 a2
  | other => other

theorem remapEffectTag_wfSlots (oldTag newTag : Slot) (hnew : newTag < MAX_SLOTS) :
    ∀ s : IRStmt, s.wfSlots → (remapEffectTag oldTag newTag s).wfSlots
  | .nop, h => h
  | .seq s1 s2, ⟨h1, h2⟩ => ⟨remapEffectTag_wfSlots oldTag newTag hnew s1 h1,
                              remapEffectTag_wfSlots oldTag newTag hnew s2 h2⟩
  | .ifThenElse _ t e, ⟨hc, ht, he⟩ =>
      ⟨hc, remapEffectTag_wfSlots oldTag newTag hnew t ht,
           remapEffectTag_wfSlots oldTag newTag hnew e he⟩
  | .whileLoop _ _ b, ⟨hc, hb⟩ => ⟨hc, remapEffectTag_wfSlots oldTag newTag hnew b hb⟩
  | .emitEffect t _ _ _, ⟨ht, ha0, ha1, ha2⟩ => by
      unfold remapEffectTag IRStmt.wfSlots
      split
      · exact ⟨hnew, ha0, ha1, ha2⟩
      · exact ⟨ht, ha0, ha1, ha2⟩
  | .assignConst _ _, h => h
  | .assignMov _ _, h => h
  | .assignBinOp _ _ _ _, h => h
  | .select _ _ _ _, h => h
  | .loadWord _ _ _, h => h
  | .storeWord _ _ _, h => h
  | .returnOk _, h => h
  | .returnReject _, h => h

/-- Static check that a statement never writes slots 5 or 6. -/
noncomputable def noWrite56 : IRStmt → Bool
  | .nop => true
  | .seq s1 s2 => noWrite56 s1 && noWrite56 s2
  | .assignConst d _ => d != 5 && d != 6
  | .assignMov d _ => d != 5 && d != 6
  | .assignBinOp d _ _ _ => d != 5 && d != 6
  | .select d _ _ _ => d != 5 && d != 6
  | .loadWord d _ _ => d != 5 && d != 6
  | .storeWord _ _ _ => true
  | .emitEffect t _ _ _ => t == 6
  | .ifThenElse _ t e => noWrite56 t && noWrite56 e
  | .whileLoop _ _ b => noWrite56 b
  | .returnOk _ => true
  | .returnReject _ => true

private def RelEffTag (s1 s2 : IRState) : Prop :=
  s2.slots = s1.slots ∧ s2.inMem = s1.inMem ∧ s2.outMem = s1.outMem ∧
  s2.scratchMem = s1.scratchMem ∧ s2.effects = s1.effects.map mapCanonEffTag ∧
  s1.slots 5 = 0#64 ∧ s1.slots 6 = 1#64

private theorem evalWhileFuel_remapEff56 (mode : IRMode) (body : IRStmt)
    (ih : ∀ s1 s2, RelEffTag s1 s2 →
      (∀ s1', evalIRStmt mode body s1 = .cont s1' →
        ∃ s2', evalIRStmt mode (remapEffectTag 6 5 body) s2 = .cont s2' ∧ RelEffTag s1' s2') ∧
      (∀ r1, evalIRStmt mode body s1 = .halted r1 →
        ∃ r2, evalIRStmt mode (remapEffectTag 6 5 body) s2 = .halted r2 ∧
          r2.status = r1.status ∧ r2.reply = r1.reply ∧ RelEffTag r1.state r2.state)) :
    ∀ (fuel : Nat) (cond : Slot) (s1 s2 : IRState), RelEffTag s1 s2 →
      (∀ s1', evalWhileFuel (evalIRStmt mode body) fuel cond s1 = .cont s1' →
        ∃ s2', evalWhileFuel (evalIRStmt mode (remapEffectTag 6 5 body)) fuel cond s2 = .cont s2' ∧ RelEffTag s1' s2') ∧
      (∀ r1, evalWhileFuel (evalIRStmt mode body) fuel cond s1 = .halted r1 →
        ∃ r2, evalWhileFuel (evalIRStmt mode (remapEffectTag 6 5 body)) fuel cond s2 = .halted r2 ∧
          r2.status = r1.status ∧ r2.reply = r1.reply ∧ RelEffTag r1.state r2.state)
  | 0, cond, s1, s2, hrel => by
      constructor
      · intro s1' h; unfold evalWhileFuel at h
        cases hc : (s1.slots cond != 0#64) with
        | true => simp [hc] at h
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h
            subst h; exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1, hc], hrel⟩
      · intro r1 h; unfold evalWhileFuel at h; split at h <;> cases h
  | fuel + 1, cond, s1, s2, hrel => by
      constructor
      · intro s1' h; unfold evalWhileFuel at h
        cases hc : (s1.slots cond != 0#64) with
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h
            subst h; exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1, hc], hrel⟩
        | true =>
            simp only [hc, ↓reduceIte] at h
            cases hb : evalIRStmt mode body s1 with
            | fault => simp [hb] at h
            | halted r => simp [hb] at h
            | cont s1a =>
                simp only [hb] at h
                obtain ⟨s2a, hb2, hrelA⟩ := (ih s1 s2 hrel).1 s1a hb
                obtain ⟨s2f, hw2, hrelF⟩ := (evalWhileFuel_remapEff56 mode body ih fuel cond s1a s2a hrelA).1 s1' h
                exact ⟨s2f, by unfold evalWhileFuel; simp [hrel.1, hc, hb2, hw2], hrelF⟩
      · intro r1 h; unfold evalWhileFuel at h
        cases hc : (s1.slots cond != 0#64) with
        | false => simp [hc] at h
        | true =>
            simp only [hc, ↓reduceIte] at h
            cases hb : evalIRStmt mode body s1 with
            | fault => simp [hb] at h
            | halted r =>
                simp only [hb, IRStepResult.halted.injEq] at h; subst h
                obtain ⟨r2, hb2, hs, hr, hrelR⟩ := (ih s1 s2 hrel).2 r hb
                exact ⟨r2, by unfold evalWhileFuel; simp [hrel.1, hc, hb2], hs, hr, hrelR⟩
            | cont s1a =>
                simp only [hb] at h
                obtain ⟨s2a, hb2, hrelA⟩ := (ih s1 s2 hrel).1 s1a hb
                obtain ⟨r2, hw2, hs, hr, hrelR⟩ := (evalWhileFuel_remapEff56 mode body ih fuel cond s1a s2a hrelA).2 r1 h
                exact ⟨r2, by unfold evalWhileFuel; simp [hrel.1, hc, hb2, hw2], hs, hr, hrelR⟩

private theorem ne_of_bne_true {a b : Nat} (h : (a != b) = true) : a ≠ b := by
  intro heq; subst heq; simp at h

private theorem evalIRStmt_remapEff56 (mode : IRMode) :
    ∀ (stmt : IRStmt), noWrite56 stmt = true →
      ∀ (s1 s2 : IRState), RelEffTag s1 s2 →
      (∀ s1', evalIRStmt mode stmt s1 = .cont s1' →
        ∃ s2', evalIRStmt mode (remapEffectTag 6 5 stmt) s2 = .cont s2' ∧ RelEffTag s1' s2') ∧
      (∀ r1, evalIRStmt mode stmt s1 = .halted r1 →
        ∃ r2, evalIRStmt mode (remapEffectTag 6 5 stmt) s2 = .halted r2 ∧
          r2.status = r1.status ∧ r2.reply = r1.reply ∧ RelEffTag r1.state r2.state)
  | .nop, _, s1, s2, hrel =>
      ⟨fun _ h => by cases h; exact ⟨s2, rfl, hrel⟩, fun _ h => by cases h⟩
  | .seq a b, hnw, s1, s2, hrel => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have iha := evalIRStmt_remapEff56 mode a hnw.1 s1 s2 hrel
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases ha : evalIRStmt mode a s1 with
        | fault => simp [ha] at h
        | halted r => simp [ha] at h
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨s2b, hb2, hrelB⟩ := (evalIRStmt_remapEff56 mode b hnw.2 s1a s2a hrelA).1 s1' h
            exact ⟨s2b, by simp [remapEffectTag, evalIRStmt_seq, ha2, hb2], hrelB⟩
      · intro r1 h; unfold evalIRStmt at h
        cases ha : evalIRStmt mode a s1 with
        | fault => simp [ha] at h
        | halted r =>
            simp only [ha, IRStepResult.halted.injEq] at h; subst h
            obtain ⟨r2, ha2, hs, hr, hrelR⟩ := iha.2 r ha
            exact ⟨r2, by simp [remapEffectTag, evalIRStmt_seq, ha2], hs, hr, hrelR⟩
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨r2, hb2, hs, hr, hrelR⟩ := (evalIRStmt_remapEff56 mode b hnw.2 s1a s2a hrelA).2 r1 h
            exact ⟨r2, by simp [remapEffectTag, evalIRStmt_seq, ha2, hb2], hs, hr, hrelR⟩
  | .assignConst d v, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      refine ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d v, rfl,
          by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
          by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩,
        fun _ h => by cases h⟩
  | .assignMov d src, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      refine ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (s2.slots src), rfl,
          by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
          by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩,
        fun _ h => by cases h⟩
  | .assignBinOp d op l r, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hv : evalIRBinOp op (s1.slots l) (s1.slots r) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2.setSlot d v, by unfold remapEffectTag evalIRStmt; simp [hsl, hv],
              by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
              by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩
      · intro r1 h; unfold evalIRStmt at h; split at h <;> cases h
  | .select d c t f, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      refine ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (if s2.slots c != 0#64 then s2.slots t else s2.slots f), rfl,
          by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
          by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩,
        fun _ h => by cases h⟩
  | .loadWord d buf idx, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          have hrb : s2.readBuf buf (s1.slots idx).toNat = s1.readBuf buf (s1.slots idx).toNat := by
            cases buf <;> simp [IRState.readBuf, hin, hout, hscr]
          exact ⟨s2.setSlot d (s1.readBuf buf (s1.slots idx).toNat),
            by unfold remapEffectTag evalIRStmt; simp [hsl, hk, hrb],
            by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
            by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩
        · cases h
      · intro r1 h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord buf idx val, _, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          refine ⟨s2.writeBuf buf (s1.slots idx).toNat (s1.slots val),
            by unfold remapEffectTag evalIRStmt; simp [hsl, hk],
            by simp [hsl], by simp [hin], ?_, ?_, ?_, by simp [h5], by simp [h6]⟩
          · cases buf <;> simp [IRState.writeBuf, hout]
          · cases buf <;> simp [IRState.writeBuf, hscr]
          · cases buf <;> simp [IRState.writeBuf, heff]
        · cases h
      · intro r1 h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect t a0 a1 a2, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      have ht6 : t = 6 := by simp [noWrite56] at hnw; exact hnw
      subst ht6
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hlt; cases h
          have hlenEq : s2.effects.length = s1.effects.length := by rw [heff]; simp
          refine ⟨s2.pushEffect { tag := s2.slots 5, arg0 := s2.slots a0, arg1 := s2.slots a1, arg2 := s2.slots a2 },
            by unfold remapEffectTag evalIRStmt; simp [hlenEq, hlt],
            hsl, hin, hout, hscr, ?_, h5, h6⟩
          simp [IRState.pushEffect, heff, hsl, h5, h6, mapCanonEffTag]
        · cases h
      · intro r1 h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse c t e, hnw, s1, s2, hrel => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hc : (s1.slots c != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            obtain ⟨s2', ht2, hrel'⟩ := (evalIRStmt_remapEff56 mode t hnw.1 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, ht2], hrel'⟩
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s2', he2, hrel'⟩ := (evalIRStmt_remapEff56 mode e hnw.2 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, he2], hrel'⟩
      · intro r1 h; unfold evalIRStmt at h
        cases hc : (s1.slots c != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            obtain ⟨r2, ht2, hs, hr, hrel'⟩ := (evalIRStmt_remapEff56 mode t hnw.1 s1 s2 hrel).2 r1 h
            exact ⟨r2, by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, ht2], hs, hr, hrel'⟩
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r2, he2, hs, hr, hrel'⟩ := (evalIRStmt_remapEff56 mode e hnw.2 s1 s2 hrel).2 r1 h
            exact ⟨r2, by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, he2], hs, hr, hrel'⟩
  | .whileLoop b c body, hnw, s1, s2, hrel => by
      simp only [noWrite56] at hnw
      have ih := evalIRStmt_remapEff56 mode body hnw
      have hw := evalWhileFuel_remapEff56 mode body ih b c s1 s2 hrel
      simpa [remapEffectTag, evalIRStmt] using hw
  | .returnOk val, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases mode <;> cases h),
       fun _ h => (by
         cases mode <;> (cases h; exact ⟨_, rfl, rfl, by simp [hrel.1], hrel⟩))⟩
  | .returnReject err, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases mode <;> cases h),
       fun _ h => (by
         cases mode <;> (cases h; exact ⟨_, rfl, rfl, by simp [hrel.1], hrel⟩))⟩

/-- Effect-tag remapped funded ledger IR program (reuses `fundedLedgerIR` verbatim). -/
noncomputable def fundedLedgerCanonIR : IRProg :=
  { fundedLedgerIR with body := remapEffectTag 6 5 fundedLedgerIR.body }

theorem fundedLedgerCanonIR_wf : fundedLedgerCanonIR.wf :=
  ⟨remapEffectTag_wfSlots 6 5 (by decide) fundedLedgerIR.body fundedLedgerIR_wf.1,
   fundedLedgerIR_wf.2.1, fundedLedgerIR_wf.2.2⟩

/-- Explicit tail of `fundedLedgerIR.body` after `slot 5 := 0; slot 6 := 1`. -/
private noncomputable def seqTail1 : IRStmt → IRStmt
  | .seq _ t => t
  | s => s

private noncomputable def fundedLedgerTailStmt : IRStmt :=
  seqTail1 (seqTail1 fundedLedgerIR.body)

private theorem fundedLedgerIR_body_split :
    fundedLedgerIR.body = .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) fundedLedgerTailStmt) := rfl

private theorem fundedLedgerTailStmt_noWrite56 : noWrite56 fundedLedgerTailStmt = true := by
  decide

/-- Direct compositional refinement lemma: `fundedLedgerCanonIR` evaluates identically to
    `fundedLedgerIR` on every 8-account state and input, with effect tag `1#64 ↦ 0#64`!
    Reuses `WrelaIRSpecLib.fundedLedgerIR_eval_spec` directly with ZERO duplicated ledger proof! -/
theorem fundedLedgerCanonIR_eval_spec (st : List U64) (hinv : st.length = LEDGER_ACCOUNTS)
    (inp : LedgerInput) :
    ∃ res orig,
      evalIRProg fundedLedgerCanonIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = some res ∧
      evalIRProg fundedLedgerIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = some orig ∧
      res.status = orig.status ∧
      res.reply = orig.reply ∧
      res.outWords = orig.outWords ∧
      res.effects = orig.effects.map mapCanonEffTag ∧
      ledgerAbstractContract.step st inp orig.outWords (decodeLedgerOutcome orig.status orig.reply) orig.effects := by
  obtain ⟨orig, horig, hstepA⟩ := fundedLedgerIR_eval_spec st hinv inp
  let inpIR := IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt
  let s0 := initIRState inpIR
  let s1 := (s0.setSlot 5 0#64).setSlot 6 1#64
  have hrel1 : RelEffTag s1 s1 :=
    ⟨rfl, rfl, rfl, rfl, by simp [s1, s0, initIRState], by simp [s1], by simp [s1]⟩
  have hsim := evalIRStmt_remapEff56 .machine fundedLedgerTailStmt fundedLedgerTailStmt_noWrite56 s1 s1 hrel1
  have hstepOrig : evalIRStmt .machine fundedLedgerIR.body s0 = evalIRStmt .machine fundedLedgerTailStmt s1 := by
    rw [fundedLedgerIR_body_split]
    simp only [evalIRStmt_seq, evalIRStmt_assignConst]
    rfl
  have hstepCan : evalIRStmt .machine fundedLedgerCanonIR.body s0 =
      evalIRStmt .machine (remapEffectTag 6 5 fundedLedgerTailStmt) s1 := by
    change evalIRStmt .machine (remapEffectTag 6 5 fundedLedgerIR.body) s0 = _
    rw [fundedLedgerIR_body_split]
    simp only [remapEffectTag, evalIRStmt_seq, evalIRStmt_assignConst]
    rfl
  have horig' := horig
  unfold evalIRProg at horig'
  change (match evalIRStmt .machine fundedLedgerIR.body s0 with
    | .halted ret => some { status := ret.status, reply := ret.reply, outWords := readIROutWords ret.state fundedLedgerIR.outWords, effects := ret.state.effects }
    | .cont st' => some { status := 0#64, reply := 0#64, outWords := readIROutWords st' fundedLedgerIR.outWords, effects := st'.effects }
    | .fault => none) = some orig at horig'
  rw [hstepOrig] at horig'
  cases ht : evalIRStmt .machine fundedLedgerTailStmt s1 with
  | fault => simp [ht] at horig'
  | cont sc =>
      simp only [ht, Option.some.injEq] at horig'
      obtain ⟨sc2, hsc2, hrelC⟩ := hsim.1 sc ht
      refine ⟨{ status := 0#64, reply := 0#64, outWords := readIROutWords sc2 fundedLedgerIR.outWords, effects := sc2.effects },
              orig, ?_, horig, by rw [← horig'], by rw [← horig'],
              by rw [← horig']; simp [readIROutWords, hrelC.2.2.1],
              by rw [← horig']; exact hrelC.2.2.2.2.1, hstepA⟩
      unfold evalIRProg; dsimp only
      rw [show fundedLedgerCanonIR.mode = .machine from rfl, show initIRState (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = s0 from rfl, hstepCan, hsc2]
      rfl
  | halted r1 =>
      simp only [ht, Option.some.injEq] at horig'
      obtain ⟨r2, hr2, hstEq, hrepEq, hrelR⟩ := hsim.2 r1 ht
      refine ⟨{ status := r2.status, reply := r2.reply, outWords := readIROutWords r2.state fundedLedgerIR.outWords, effects := r2.state.effects },
              orig, ?_, horig, by rw [← horig']; exact hstEq, by rw [← horig']; exact hrepEq,
              by rw [← horig']; simp [readIROutWords, hrelR.2.2.1],
              by rw [← horig']; exact hrelR.2.2.2.2.1, hstepA⟩
      unfold evalIRProg; dsimp only
      rw [show fundedLedgerCanonIR.mode = .machine from rfl, show initIRState (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = s0 from rfl, hstepCan, hr2]
      rfl

/-! ### Representation #2 Interchange Adapter: `seatsSortedSetInterchangeIR`
    Composes:
      1. `decodeMaskToSortedStmt`: decodes logical `inBuf[0]` bitmask into a 65-word strictly
         sorted array `[len, s_0, ..., s_{len-1}, 0, ...]` in `scratchBuf[0..64]`.
      2. `remapInToScratch` + `replaceTailReturn` applied to `WrelaIRSpecLib.seatsSortedSetIR.body`:
         executes the EXACT sorted-set reserve/release algorithm on `scratchBuf[0..64] -> outBuf[0..64]`
         (reusing `WrelaIRSpecLib.seatsSortedSetIR_eval_spec` verbatim!).
      3. `encodeSortedToMaskStmt`: encodes the updated 65-word sorted array `outBuf[0..64]` back to
         logical interchange `outBuf[0]`, returning the exact `ok`/`reject` outcome! -/


private theorem slotReg_cases (s : Slot) (hs : s < MAX_SLOTS) :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
    s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by
  revert hs; unfold Slot MAX_SLOTS; intro hs; omega

/-- Decode 64-bit logical seat bitmask `inBuf[0]` into canonical 65-word sorted array
    `[len, s_0, ..., s_{len-1}, 0, ...]` in `scratchBuf[0..64]` (preserves slots 0..4). -/
noncomputable def decodeMaskToSortedStmt : IRStmt :=
  .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .assignConst 7 64#64
    , .loadWord 8 .inBuf 5
    , .assignConst 9 0#64
    , .assignConst 10 0#64
    , .assignBinOp 11 .ult 9 7
    , .whileLoop 64 11
        (.seqList
          [ .assignBinOp 12 .shr 8 9
          , .assignBinOp 12 .bitAnd 12 6
          , .ifThenElse 12
              (.seqList
                [ .assignBinOp 13 .add 10 6
                , .storeWord .scratchBuf 13 9
                , .assignBinOp 10 .add 10 6
                ])
              .nop
          , .assignBinOp 9 .add 9 6
          , .assignBinOp 11 .ult 9 7
          ])
    , .storeWord .scratchBuf 5 10
    , .assignConst 0 65#64
    , .assignConst 5 0#64
    , .assignConst 6 0#64
    , .assignConst 7 0#64
    , .assignConst 8 0#64
    , .assignConst 9 0#64
    , .assignConst 10 0#64
    , .assignConst 11 0#64
    , .assignConst 12 0#64
    , .assignConst 13 0#64
    ]

/-- Encode 65-word sorted array `outBuf[0..64]` back into logical bitmask at `outBuf[0]`,
    preserving `valSlot` into slot `15` and terminating with `returnOk 15` / `returnReject 15`. -/
noncomputable def encodeSortedAndReturn (isOk : Bool) (valSlot : Slot) : IRStmt :=
  .seqList
    [ .assignMov 15 valSlot
    , .assignConst 5 0#64
    , .assignConst 6 1#64
    , .loadWord 7 .outBuf 5
    , .assignConst 8 0#64
    , .assignConst 9 0#64
    , .assignBinOp 10 .ult 9 7
    , .whileLoop 64 10
        (.seqList
          [ .assignBinOp 11 .add 9 6
          , .loadWord 12 .outBuf 11
          , .assignBinOp 13 .shl 6 12
          , .assignBinOp 8 .bitOr 8 13
          , .assignBinOp 9 .add 9 6
          , .assignBinOp 10 .ult 9 7
          ])
    , .storeWord .outBuf 5 8
    , if isOk then .returnOk 15 else .returnReject 15
    ]

/-- Generic IR combinator: redirect `.inBuf` reads to `.scratchBuf` and replace every
    `.returnOk v` / `.returnReject e` with `onOk v` / `onRej e`. -/
noncomputable def remapInToScratchAndReturn (onOk onRej : Slot → IRStmt) : IRStmt → IRStmt
  | .nop => .nop
  | .seq s1 s2 => .seq (remapInToScratchAndReturn onOk onRej s1) (remapInToScratchAndReturn onOk onRej s2)
  | .loadWord d buf idx =>
      .loadWord d (match buf with | .inBuf => .scratchBuf | other => other) idx
  | .ifThenElse c t e =>
      .ifThenElse c (remapInToScratchAndReturn onOk onRej t) (remapInToScratchAndReturn onOk onRej e)
  | .whileLoop b c body =>
      .whileLoop b c (remapInToScratchAndReturn onOk onRej body)
  | .returnOk v => onOk v
  | .returnReject e => onRej e
  | other => other

/-- Composed sorted-set seats IR program over the identical 1-word canonical interchange ABI! -/
noncomputable def seatsSortedSetInterchangeIR : IRProg where
  name       := "seats_sorted_set_interchange"
  mode       := .machine
  outWords   := 1
  maxEffects := 0
  body       := .seq decodeMaskToSortedStmt
                  (remapInToScratchAndReturn
                    (encodeSortedAndReturn true)
                    (encodeSortedAndReturn false)
                    seatsSortedSetIR.body)

theorem seatsSortedSetInterchangeIR_wf : seatsSortedSetInterchangeIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- Helper: bit test `((mask >>> k) &&& 1#64 != 0#64)` equals `mask.getLsbD k` for `k < 64`. -/
private theorem bitTest_ne_zero_iff (mask : U64) (k : Nat) (hk : k < 64) :
    (((mask >>> (k % 64)) &&& 1#64) != 0#64) = mask.getLsbD k := by
  rw [Nat.mod_eq_of_lt hk]
  have hlsb : ((mask >>> k) &&& 1#64).toNat = if mask.getLsbD k then 1 else 0 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h1 : (1#64 : U64).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hget : mask.getLsbD k = ((mask.toNat / 2 ^ k) % 2 == 1) := by
      change Nat.testBit mask.toNat k = _
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hget]
    cases hbit : (mask.toNat / 2 ^ k) % 2 with
    | zero => simp
    | succ n =>
        have hlt : (mask.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hn : n = 0 := by omega
        subst hn; simp
  cases h : mask.getLsbD k with
  | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hlsb
      have heq : ((mask >>> k) &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq hlsb
      rw [heq]; rfl
  | true =>
      simp only [h, ↓reduceIte] at hlsb
      have hne : ((mask >>> k) &&& 1#64) ≠ 0#64 := by
        intro heq; rw [heq] at hlsb; cases hlsb
      simp [bne, beq_false_of_ne hne]

@[simp] private theorem scratchMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).scratchMem = st.scratchMem := rfl

/-- Inductive loop proof for `decodeMaskToSortedStmt`. -/
private theorem decodeMask_loop_spec (mask : U64) :
    ∀ (rem k len : Nat) (ir : IRState),
      k + rem = 64 →
      len ≤ k →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = 64#64 →
      ir.slots 8 = mask →
      ir.slots 9 = BitVec.ofNat 64 k →
      ir.slots 10 = BitVec.ofNat 64 len →
      ir.slots 11 = (if k < 64 then 1#64 else 0#64) →
      (∀ i, i < len → (ir.scratchMem (i + 1)).toNat < k) →
      (∀ i j, i < j → j < len → (ir.scratchMem (i + 1)).toNat < (ir.scratchMem (j + 1)).toNat) →
      (∀ i, len ≤ i → i < 64 → ir.scratchMem (i + 1) = 0#64) →
      (∀ m, 65 ≤ m → ir.scratchMem m = 0#64) →
      (∀ s : Nat, s < k →
        (mask.getLsbD s = true ↔ ∃ i, i < len ∧ (ir.scratchMem (i + 1)).toNat = s)) →
      ∃ (len' : Nat) (ir' : IRState),
        evalIRStmt.evalWhile .machine rem 11
          (.seqList
            [ .assignBinOp 12 .shr 8 9
            , .assignBinOp 12 .bitAnd 12 6
            , .ifThenElse 12
                (.seqList
                  [ .assignBinOp 13 .add 10 6
                  , .storeWord .scratchBuf 13 9
                  , .assignBinOp 10 .add 10 6
                  ])
                .nop
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 11 .ult 9 7
            ]) ir = .cont ir' ∧
        len' ≤ 64 ∧
        ir'.slots 1 = ir.slots 1 ∧
        ir'.slots 2 = ir.slots 2 ∧
        ir'.slots 3 = ir.slots 3 ∧
        ir'.slots 4 = ir.slots 4 ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 10 = BitVec.ofNat 64 len' ∧
        ir'.slots 14 = ir.slots 14 ∧
        ir'.slots 15 = ir.slots 15 ∧
        ir'.outMem = ir.outMem ∧
        ir'.effects = ir.effects ∧
        (∀ i, i < len' → (ir'.scratchMem (i + 1)).toNat < 64) ∧
        (∀ i j, i < j → j < len' → (ir'.scratchMem (i + 1)).toNat < (ir'.scratchMem (j + 1)).toNat) ∧
        (∀ i, len' ≤ i → i < 64 → ir'.scratchMem (i + 1) = 0#64) ∧
        (∀ m, 65 ≤ m → ir'.scratchMem m = 0#64) ∧
        (∀ s : Nat, s < 64 →
          (mask.getLsbD s = true ↔ ∃ i, i < len' ∧ (ir'.scratchMem (i + 1)).toNat = s))
  | 0, k, len, ir, hsum, hle, hs5, _, _, _, _, hs10, hs11, helt, hstr, htz, htzHi, hcov => by
      have hk64 : k = 64 := by omega
      subst hk64
      exact ⟨len, ir, evalWhile_false _ 0 _ _ ir (by simp [hs11]),
        hle, rfl, rfl, rfl, rfl, hs5, hs10, rfl, rfl, rfl, rfl, helt, hstr, htz, htzHi, hcov⟩
  | rem + 1, k, len, ir, hsum, hle, hs5, hs6, hs7, hs8, hs9, hs10, hs11, helt, hstr, htz, htzHi, hcov => by
      have hklt : k < 64 := by omega
      have hk_nat : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt (by omega)
      have hlen_nat : (BitVec.ofNat 64 len).toNat = len := bv64_toNat_ofNat_lt (by omega)
      rw [evalWhile_true_succ _ rem _ _ ir (by simp [hs11, hklt])]
      simp only [IRStmt.seqList, evalIRStmt_seq]
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .shr (ir.slots 8) (ir.slots 9) = some (BitVec.ushiftRight mask (k % 64)) by
          simp [evalIRBinOp, hs8, hs9, hk_nat])]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .bitAnd _ _ = some ((BitVec.ushiftRight mask (k % 64)) &&& 1#64) by
          simp [evalIRBinOp, hs6])]
      dsimp only
      have hbt := bitTest_ne_zero_iff mask k hklt
      cases hbit : mask.getLsbD k with
      | true =>
          rw [hbit] at hbt
          rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simpa using hbt)]
          simp only [evalIRStmt_seq]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (len + 1)) by
              simp [evalIRBinOp, hs10, hs6, bv64_ofNat_add])]
          dsimp only
          have hlp1 : (BitVec.ofNat 64 (len + 1)).toNat = len + 1 := bv64_toNat_ofNat_lt (by omega)
          rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hlp1]; unfold MAX_ARRAY_LEN; omega)]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (len + 1)) by
              simp [evalIRBinOp, hs10, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (k + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if k + 1 < 64 then 1#64 else 0#64) by
              simp [evalIRBinOp, hs7, bv64_ult_ofNat (k + 1) 64 (by omega) (by decide)])]
          dsimp only
          apply decodeMask_loop_spec mask rem (k + 1) (len + 1) _ (by omega) (by omega)
          · simp [hs5]
          · simp [hs6]
          · simp [hs7]
          · simp [hs8]
          · simp
          · simp
          · simp
          · intro i hi
            by_cases hilen : i = len
            · subst hilen; simp [IRState.writeBuf, hlp1, hs9, hk_nat]
            · have hilt : i < len := by omega
              simp [IRState.writeBuf, hlp1, hilen]; have := helt i hilt; omega
          · intro i j hij hj
            by_cases hjlen : j = len
            · have hilt : i < len := by omega
              have hne : i ≠ len := by omega
              simp [IRState.writeBuf, hlp1, hne, hjlen, hs9, hk_nat]; exact helt i hilt
            · have hjlt : j < len := by omega
              have hnei : i ≠ len := by omega
              simp [IRState.writeBuf, hlp1, hnei, hjlen]; exact hstr i j hij hjlt
          · intro i hge hi64
            have hne : i ≠ len := by omega
            simp [IRState.writeBuf, hlp1, hne]; exact htz i (by omega) hi64
          · intro m hm
            have hne : m ≠ len + 1 := by omega
            simp [IRState.writeBuf, hlp1, hne]; exact htzHi m hm
          · intro s hs
            by_cases hsk : s = k
            · subst hsk; constructor
              · intro _; exact ⟨len, by omega, by simp [IRState.writeBuf, hlp1, hs9, hk_nat]⟩
              · intro _; exact hbit
            · have hslt : s < k := by omega
              rw [hcov s hslt]; constructor
              · rintro ⟨i, hi, heq⟩
                have hne : i ≠ len := by omega
                exact ⟨i, by omega, by simp [IRState.writeBuf, hlp1, hne, heq]⟩
              · rintro ⟨i, hi, heq⟩
                by_cases hilen : i = len
                · subst hilen; simp [IRState.writeBuf, hlp1, hs9, hk_nat] at heq; omega
                · simp [IRState.writeBuf, hlp1, hilen] at heq
                  exact ⟨i, by omega, heq⟩
      | false =>
          rw [hbit] at hbt
          rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simpa using hbt)]
          simp only [evalIRStmt_nop]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (k + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if k + 1 < 64 then 1#64 else 0#64) by
              simp [evalIRBinOp, hs7, bv64_ult_ofNat (k + 1) 64 (by omega) (by decide)])]
          dsimp only
          apply decodeMask_loop_spec mask rem (k + 1) len _ (by omega) (by omega)
          · simp [hs5]
          · simp [hs6]
          · simp [hs7]
          · simp [hs8]
          · simp
          · simp [hs10]
          · simp
          · intro i hi; simp only [scratchMem_setSlot]; have := helt i hi; omega
          · intro i j hij hj; simp only [scratchMem_setSlot]; exact hstr i j hij hj
          · intro i hge hi64; simp only [scratchMem_setSlot]; exact htz i hge hi64
          · intro m hm; simp only [scratchMem_setSlot]; exact htzHi m hm
          · intro s hs
            by_cases hsk : s = k
            · subst hsk; constructor
              · intro ht; rw [hbit] at ht; cases ht
              · rintro ⟨i, hi, heq⟩; simp only [scratchMem_setSlot] at heq; have := helt i hi; omega
            · simp only [scratchMem_setSlot]; exact hcov s (by omega)

/-- Full specification of `decodeMaskToSortedStmt`: produces a valid 65-word `SortedSetInv`
    array in `scratchBuf` denoting the exact same `SeatSet` as `bitsetDenotes mask`, with
    all 16 slots matching `initIRState (IRInput.ofMachine arr cmd a0 a1 a2)`! -/
private theorem decodeMaskToSorted_spec (mask cmd a0 a1 a2 : U64) :
    let s0 := initIRState (IRInput.ofMachine [mask] cmd a0 a1 a2)
    ∃ (arr : List U64) (s1 : IRState),
      evalIRStmt .machine decodeMaskToSortedStmt s0 = .cont s1 ∧
      SortedSetInv arr ∧
      sortedSetDenotes arr = bitsetDenotes mask ∧
      (∀ s, s < MAX_SLOTS → s1.slots s = (initIRState (IRInput.ofMachine arr cmd a0 a1 a2)).slots s) ∧
      (∀ k, s1.scratchMem k = arr.getD k 0#64) ∧
      s1.outMem = (fun _ => 0#64) ∧
      s1.effects = [] := by
  intro s0
  simp only [decodeMaskToSortedStmt, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [MAX_ARRAY_LEN])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _ (show evalIRBinOp .ult 0#64 64#64 = some 1#64 by decide)]
  dsimp only
  let sA := (((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 64#64)
  have hload0 : sA.readBuf .inBuf (sA.slots 5).toNat = mask := by
    simp [sA, s0, initIRState, IRInput.ofMachine, IRState.readBuf, IRState.setSlot]
  let sPre := (((sA.setSlot 8 (sA.readBuf .inBuf (sA.slots 5).toNat)).setSlot 9 0#64).setSlot 10 0#64).setSlot 11 1#64
  have hloop := decodeMask_loop_spec mask 64 0 0 sPre rfl (Nat.le_refl 0)
    rfl rfl rfl (by simpa [sPre] using hload0)
    rfl rfl rfl (fun _ hi => by omega) (fun _ _ _ hj => by omega)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ hs => by omega)
  obtain ⟨len', s1, hlp, hle, hs1, hs2, hs3, hs4, hs5, hs10, hs14, hs15, hout, heff, helt, hstr, htz, htzHi, hcov⟩ := hloop
  simp only [IRStmt.seqList] at hlp
  rw [evalIRStmt_whileLoop, hlp]
  dsimp only
  rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by rw [hs5]; decide)]
  dsimp only
  let sW := s1.writeBuf .scratchBuf 0 (BitVec.ofNat 64 len')
  let sF := ((((((((((sW.setSlot 0 65#64).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 0#64).setSlot 8 0#64).setSlot 9 0#64).setSlot 10 0#64).setSlot 11 0#64).setSlot 12 0#64).setSlot 13 0#64)
  let arr : List U64 := (List.range 65).map sW.scratchMem
  have hget : ∀ k, k < 65 → arr.getD k 0#64 = sW.scratchMem k := by
    intro k hk
    rw [list_getD_eq_getElem arr 0#64 (by simp [arr, hk])]
    simp [arr]
  have hlen_nat : (BitVec.ofNat 64 len').toNat = len' := bv64_toNat_ofNat_lt (by omega)
  have h0 : arr.getD 0 0#64 = BitVec.ofNat 64 len' := by
    rw [hget 0 (by decide)]; simp [sW, IRState.writeBuf]
  have hsucc : ∀ i, i < 64 → arr.getD (i + 1) 0#64 = s1.scratchMem (i + 1) := by
    intro i hi; rw [hget (i + 1) (by omega)]; simp [sW, IRState.writeBuf]
  have hinv : SortedSetInv arr :=
    { len65    := by simp [arr]
      countLe  := by rw [h0, hlen_nat]; exact hle
      elemLt   := fun i hi => by
        rw [h0, hlen_nat] at hi; rw [hsucc i (by omega)]; exact helt i hi
      strict   := fun i j hij hj => by
        rw [h0, hlen_nat] at hj
        rw [hsucc i (by omega), hsucc j (by omega)]; exact hstr i j hij hj
      tailZero := fun i hge hi64 => by
        rw [h0, hlen_nat] at hge; rw [hsucc i hi64]; exact htz i hge hi64 }
  have hden : sortedSetDenotes arr = bitsetDenotes mask := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [sortedSetDenotes_eq_true_iff arr s, h0, hlen_nat]
    unfold bitsetDenotes
    rw [hcov s.val s.isLt]
    constructor
    · rintro ⟨i, hi, heq⟩; rw [hsucc i (by omega)] at heq; exact ⟨i, hi, heq⟩
    · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, by rw [hsucc i (by omega)]; exact heq⟩
  refine ⟨arr, sF, by simp [sF, sW, hs5, hs10], hinv, hden, ?_, ?_,
    by simp [sF, sW, IRState.writeBuf, hout, sPre, sA, s0, initIRState],
    by simp [sF, sW, IRState.writeBuf, heff, sPre, sA, s0, initIRState]⟩
  · intro s hs
    rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sF, sW, sPre, sA, s0, initIRState, IRInput.ofMachine, IRState.writeBuf, hinv.len65, hs1, hs2, hs3, hs4, hs14, hs15]
  · intro k
    have hsfScr : sF.scratchMem k = sW.scratchMem k := rfl
    rw [hsfScr]
    by_cases hk : k < 65
    · exact (hget k hk).symm
    · have hge : 65 ≤ k := by omega
      rw [list_getD_eq_default arr 0#64 (by simp [arr]; omega)]
      have hk0 : k ≠ 0 := by omega
      simp [sW, IRState.writeBuf, hk0]; exact htzHi k hge

/-- Helper: setting bit `s` in `acc` via `acc ||| (1#64 <<< (s % 64))`. -/
private theorem getLsbD_or_shl1 (acc : U64) (s j : Nat) (hs : s < 64) (hj : j < 64) :
    (acc ||| (1#64 <<< (s % 64))).getLsbD j = (acc.getLsbD j || decide (j = s)) := by
  rw [Nat.mod_eq_of_lt hs, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hjs : j = s
  · subst hjs; simp [hj]
  · simp only [hjs, decide_false, Bool.or_false]
    by_cases hle : s ≤ j
    · have hpos : j - s ≠ 0 := by omega
      have h1 : (1#64 : U64).getLsbD (j - s) = false := by
        change Nat.testBit 1 (j - s) = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (j - s) ≥ 2 := Nat.le_self_pow hpos 2
        have hdiv : 1 / 2 ^ (j - s) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
      simp [hj, h1]
    · simp [hj, show ¬ (s ≤ j) by omega]

/-- Inductive loop proof for `encodeSortedAndReturn`. -/
private theorem encodeSorted_loop_spec (arr : List U64) (hinv : SortedSetInv arr)
    (len : Nat) (hlen : len = (arr.getD 0 0#64).toNat) :
    ∀ (rem i : Nat) (acc : U64) (ir : IRState),
      i + rem = 64 →
      i ≤ len →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = BitVec.ofNat 64 len →
      ir.slots 8 = acc →
      ir.slots 9 = BitVec.ofNat 64 i →
      ir.slots 10 = (if i < len then 1#64 else 0#64) →
      (∀ k, k < 65 → ir.outMem k = arr.getD k 0#64) →
      (∀ s : Seat, acc.getLsbD s.val =
        (List.range i).any (fun j => arr.getD (j + 1) 0#64 == BitVec.ofNat 64 s.val)) →
      ∃ (acc' : U64) (ir' : IRState),
        evalIRStmt.evalWhile .machine rem 10
          (.seqList
            [ .assignBinOp 11 .add 9 6
            , .loadWord 12 .outBuf 11
            , .assignBinOp 13 .shl 6 12
            , .assignBinOp 8 .bitOr 8 13
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 10 .ult 9 7
            ]) ir = .cont ir' ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 8 = acc' ∧
        ir'.slots 15 = ir.slots 15 ∧
        ir'.effects = ir.effects ∧
        bitsetDenotes acc' = sortedSetDenotes arr
  | 0, i, acc, ir, hsum, hle, hs5, _, _, hs8, _, hs10, _, hacc => by
      have hi64 : i = 64 := by omega
      have hlen64 : len = 64 := by have := hinv.countLe; omega
      subst hi64; subst hlen64
      refine ⟨acc, ir, evalWhile_false _ 0 _ _ ir (by simp [hs10]), hs5, hs8, rfl, rfl, ?_⟩
      funext s; unfold bitsetDenotes sortedSetDenotes; rw [← hlen]; exact hacc s
  | rem + 1, i, acc, ir, hsum, hle, hs5, hs6, hs7, hs8, hs9, hs10, hout, hacc => by
      have hlenLe : len ≤ 64 := hlen ▸ hinv.countLe
      by_cases hilt : i < len
      · rw [evalWhile_true_succ _ rem _ _ ir (by simp [hs10, hilt])]
        let w := arr.getD (i + 1) 0#64
        have hwLt : w.toNat < 64 := hinv.elemLt i (by omega)
        have hread : ir.outMem (i + 1) = w := hout (i + 1) (by omega)
        have hip1 : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := bv64_toNat_ofNat_lt (by omega)
        let ir1 := ir.setSlot 11 (BitVec.ofNat 64 (i + 1))
        let ir2 := ir1.setSlot 12 w
        let ir3 := ir2.setSlot 13 (1#64 <<< (w.toNat % 64))
        let ir4 := ir3.setSlot 8 (acc ||| (1#64 <<< (w.toNat % 64)))
        let ir5 := ir4.setSlot 9 (BitVec.ofNat 64 (i + 1))
        let ir6 := ir5.setSlot 10 (if i + 1 < len then 1#64 else 0#64)
        have hbodyStep :
            evalIRStmt .machine
              (.seqList
                [ .assignBinOp 11 .add 9 6
                , .loadWord 12 .outBuf 11
                , .assignBinOp 13 .shl 6 12
                , .assignBinOp 8 .bitOr 8 13
                , .assignBinOp 9 .add 9 6
                , .assignBinOp 10 .ult 9 7
                ]) ir = .cont ir6 := by
          have h1 : evalIRStmt .machine (.assignBinOp 11 .add 9 6) ir = .cont ir1 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add (ir.slots 9) (ir.slots 6) = some (BitVec.ofNat 64 (i + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])
          have h2 : evalIRStmt .machine (.loadWord 12 .outBuf 11) ir1 = .cont ir2 := by
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [ir1, hip1]; unfold MAX_ARRAY_LEN; omega)]
            congr 1; simp [ir2, ir1, IRState.readBuf, hip1, hread]
          have h3 : evalIRStmt .machine (.assignBinOp 13 .shl 6 12) ir2 = .cont ir3 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .shl (ir2.slots 6) (ir2.slots 12) = some (1#64 <<< (w.toNat % 64)) by
                simp [ir2, ir1, evalIRBinOp, hs6])
          have h4 : evalIRStmt .machine (.assignBinOp 8 .bitOr 8 13) ir3 = .cont ir4 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .bitOr (ir3.slots 8) (ir3.slots 13) = some (acc ||| (1#64 <<< (w.toNat % 64))) by
                simp [ir3, ir2, ir1, evalIRBinOp, hs8])
          have h5 : evalIRStmt .machine (.assignBinOp 9 .add 9 6) ir4 = .cont ir5 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add (ir4.slots 9) (ir4.slots 6) = some (BitVec.ofNat 64 (i + 1)) by
                simp [ir4, ir3, ir2, ir1, evalIRBinOp, hs9, hs6, bv64_ofNat_add])
          have h6 : evalIRStmt .machine (.assignBinOp 10 .ult 9 7) ir5 = .cont ir6 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ult (ir5.slots 9) (ir5.slots 7) = some (if i + 1 < len then 1#64 else 0#64) by
                simp [ir5, ir4, ir3, ir2, ir1, evalIRBinOp, hs7, bv64_ult_ofNat (i + 1) len (by omega) (by omega)])
          simp only [IRStmt.seqList, evalIRStmt_seq, h1, h2, h3, h4, h5, h6]
        rw [hbodyStep]
        dsimp only
        have hnext := encodeSorted_loop_spec arr hinv len hlen rem (i + 1) (acc ||| (1#64 <<< (w.toNat % 64))) ir6
          (by omega) (by omega)
          (by simp [ir6, ir5, ir4, ir3, ir2, ir1, hs5])
          (by simp [ir6, ir5, ir4, ir3, ir2, ir1, hs6])
          (by simp [ir6, ir5, ir4, ir3, ir2, ir1, hs7])
          (by simp [ir6, ir5, ir4])
          (by simp [ir6, ir5])
          (by simp [ir6])
          hout
          (fun s => by
            rw [getLsbD_or_shl1 acc w.toNat s.val hwLt s.isLt, hacc s, List.range_succ, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false]
            congr 1
            have hwEq : (w == BitVec.ofNat 64 s.val) = decide (s.val = w.toNat) := by
              by_cases h : s.val = w.toNat
              · have hbv : w = BitVec.ofNat 64 s.val :=
                  BitVec.eq_of_toNat_eq (by rw [bv64_toNat_ofNat_lt (by omega), h])
                rw [decide_eq_true h, hbv, beq_self_eq_true]
              · have hne : w ≠ BitVec.ofNat 64 s.val := by
                  intro hbv; have := congrArg BitVec.toNat hbv; rw [bv64_toNat_ofNat_lt (by omega)] at this; omega
                rw [beq_false_of_ne hne, decide_eq_false h]
            exact hwEq.symm)
        obtain ⟨acc', ir', hlp', hs5', hs8', hs15', heff', hden'⟩ := hnext
        exact ⟨acc', ir', hlp', hs5', hs8', by simpa [ir6, ir5, ir4, ir3, ir2, ir1] using hs15', by simpa [ir6, ir5, ir4, ir3, ir2, ir1] using heff', hden'⟩
      · have hieq : i = len := by omega
        subst hieq
        refine ⟨acc, ir, evalWhile_false _ (rem + 1) _ _ ir (by simp [hs10]), hs5, hs8, rfl, rfl, ?_⟩
        funext s; unfold bitsetDenotes sortedSetDenotes; rw [← hlen]; exact hacc s

/-- Full specification of `encodeSortedAndReturn`: converts `outMem[0..64]` (`SortedSetInv`)
    back to `outMem[0] = newMask` with `bitsetDenotes newMask = sortedSetDenotes arr`! -/
private theorem encodeSortedAndReturn_spec (isOk : Bool) (valSlot : Slot) (arr : List U64)
    (hinv : SortedSetInv arr) (ir : IRState)
    (hout : ∀ k, k < 65 → ir.outMem k = arr.getD k 0#64) :
    ∃ (newMask : U64) (ret : IRHalted),
      evalIRStmt .machine (encodeSortedAndReturn isOk valSlot) ir = .halted ret ∧
      ret.status = (if isOk then 1#64 else 0#64) ∧
      ret.reply = ir.slots valSlot ∧
      ret.state.outMem 0 = newMask ∧
      ret.state.effects = ir.effects ∧
      bitsetDenotes newMask = sortedSetDenotes arr := by
  simp only [encodeSortedAndReturn, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignMov, evalIRStmt_assignConst]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [MAX_ARRAY_LEN])]
  dsimp only
  let len := (arr.getD 0 0#64).toNat
  have hlenLe : len ≤ 64 := hinv.countLe
  have h0eq : ir.outMem 0 = BitVec.ofNat 64 len := by
    rw [hout 0 (by decide)]
    apply BitVec.eq_of_toNat_eq; rw [bv64_toNat_ofNat_lt (by omega)]
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ult _ _ = some (if 0 < len then 1#64 else 0#64) by
      simp [evalIRBinOp, IRState.readBuf, h0eq, bv64_ult_ofNat 0 len (by decide) (by omega)])]
  dsimp only
  let sA := (((ir.setSlot 15 (ir.slots valSlot)).setSlot 5 0#64).setSlot 6 1#64)
  have hload0 : sA.readBuf .outBuf (sA.slots 5).toNat = BitVec.ofNat 64 len := by
    simp [sA, IRState.readBuf, IRState.setSlot, h0eq]
  let sPre := (((sA.setSlot 7 (sA.readBuf .outBuf (sA.slots 5).toNat)).setSlot 8 0#64).setSlot 9 0#64).setSlot 10 (if 0 < len then 1#64 else 0#64)
  have hloop := encodeSorted_loop_spec arr hinv len rfl 64 0 0#64 sPre rfl (Nat.zero_le _)
    rfl rfl (by simpa [sPre] using hload0) rfl rfl rfl hout
    (fun s => by simp)
  obtain ⟨newMask, ir1, hlp, hs5, hs8, hs15, heff, hden⟩ := hloop
  simp only [IRStmt.seqList] at hlp
  rw [evalIRStmt_whileLoop, hlp]
  dsimp only
  rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by rw [hs5]; decide)]
  dsimp only
  cases isOk with
  | true =>
      simp only [↓reduceIte, evalIRStmt_returnOk_machine]
      exact ⟨newMask, _, rfl, rfl, by simpa [sPre, sA] using hs15,
        by simp [IRState.writeBuf, hs5, hs8], by simpa [IRState.writeBuf, sPre, sA] using heff, hden⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalIRStmt_returnReject_machine]
      exact ⟨newMask, _, rfl, rfl, by simpa [sPre, sA] using hs15,
        by simp [IRState.writeBuf, hs5, hs8], by simpa [IRState.writeBuf, sPre, sA] using heff, hden⟩

/-- Static check that `whileLoop` bodies contain no `.returnOk` / `.returnReject`. -/
noncomputable def noReturns : IRStmt → Bool
  | .nop => true
  | .seq a b => noReturns a && noReturns b
  | .ifThenElse _ t e => noReturns t && noReturns e
  | .whileLoop _ _ b => noReturns b
  | .returnOk _ => false
  | .returnReject _ => false
  | _ => true

private theorem evalIRStmt_noReturns_not_halted :
    ∀ (s : IRStmt), noReturns s = true → ∀ st r, evalIRStmt .machine s st ≠ .halted r := by
  intro s
  induction s with
  | nop => intro _ st r h; cases h
  | seq a b iha ihb =>
      intro hnr st r h; simp only [noReturns, Bool.and_eq_true] at hnr
      unfold evalIRStmt at h
      cases ha : evalIRStmt .machine a st with
      | fault => simp [ha] at h
      | halted r0 => exact iha hnr.1 st r0 ha
      | cont st1 => simp only [ha] at h; exact ihb hnr.2 st1 r h
  | assignConst _ _ => intro _ st r h; cases h
  | assignMov _ _ => intro _ st r h; cases h
  | assignBinOp _ _ _ _ => intro _ st r h; unfold evalIRStmt at h; split at h <;> cases h
  | select _ _ _ _ => intro _ st r h; cases h
  | loadWord _ _ _ => intro _ st r h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | storeWord _ _ _ => intro _ st r h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | emitEffect _ _ _ _ => intro _ st r h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | ifThenElse _ t e iht ihe =>
      intro hnr st r h; simp only [noReturns, Bool.and_eq_true] at hnr
      unfold evalIRStmt at h; split at h
      · exact iht hnr.1 st r h
      · exact ihe hnr.2 st r h
  | whileLoop b c body ihb =>
      intro hnr st r h; simp only [noReturns] at hnr
      have hgen : ∀ fuel st0, evalWhileFuel (evalIRStmt .machine body) fuel c st0 ≠ .halted r := by
        intro fuel; induction fuel with
        | zero => intro st0 hw; unfold evalWhileFuel at hw; split at hw <;> cases hw
        | succ f ihf =>
            intro st0 hw; unfold evalWhileFuel at hw
            split at hw
            · cases hb : evalIRStmt .machine body st0 with
              | fault => simp [hb] at hw
              | halted r0 => exact ihb hnr st0 r0 hb
              | cont st1 => simp only [hb] at hw; exact ihf st1 hw
            · cases hw
      exact hgen b st h
  | returnOk _ => intro hnr; cases hnr
  | returnReject _ => intro hnr; cases hnr

/-- Check that a statement never accesses `.scratchBuf`, has no returns on the left of `.seq`,
    and has no returns inside `whileLoop`. -/
noncomputable def safeForInToScr : IRStmt → Bool
  | .nop => true
  | .seq a b => noReturns a && safeForInToScr a && safeForInToScr b
  | .ifThenElse _ t e => safeForInToScr t && safeForInToScr e
  | .whileLoop _ _ b => noReturns b && safeForInToScr b
  | .loadWord _ .scratchBuf _ => false
  | .storeWord .scratchBuf _ _ => false
  | _ => true

/-- Generic simulation lemma for `remapInToScratchAndReturn` whenever `inBuf` accesses
    stay within `< 65` (guaranteed when `s1.inMem k = 0#64` for `k ≥ 65` AND `s2.scratchMem k = 0#64`
    for `k ≥ 65`, which holds identically for `initIRState` and `decodeMaskToSortedStmt`!). -/
private def RelInToScrFull (s1 s2 : IRState) : Prop :=
  (∀ s, s < MAX_SLOTS → s2.slots s = s1.slots s) ∧
  (∀ k, s2.scratchMem k = s1.inMem k) ∧
  s2.outMem = s1.outMem ∧
  s2.effects = s1.effects

private theorem evalWhileFuel_remapInFull (onOk onRej : Slot → IRStmt) (body : IRStmt)
    (ih : ∀ s1 s2, RelInToScrFull s1 s2 →
      ∀ s1', evalIRStmt .machine body s1 = .cont s1' →
        ∃ s2', evalIRStmt .machine (remapInToScratchAndReturn onOk onRej body) s2 = .cont s2' ∧ RelInToScrFull s1' s2') :
    ∀ (fuel : Nat) (cond : Slot), cond < MAX_SLOTS → ∀ (s1 s2 : IRState), RelInToScrFull s1 s2 →
      ∀ s1', evalWhileFuel (evalIRStmt .machine body) fuel cond s1 = .cont s1' →
        ∃ s2', evalWhileFuel (evalIRStmt .machine (remapInToScratchAndReturn onOk onRej body)) fuel cond s2 = .cont s2' ∧
          RelInToScrFull s1' s2'
  | 0, cond, hc, s1, s2, hrel, s1', h => by
      unfold evalWhileFuel at h
      cases hq : (s1.slots cond != 0#64) with
      | true => simp [hq] at h
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h; subst h
          exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1 cond hc, hq], hrel⟩
  | fuel + 1, cond, hc, s1, s2, hrel, s1', h => by
      unfold evalWhileFuel at h
      cases hq : (s1.slots cond != 0#64) with
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h; subst h
          exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1 cond hc, hq], hrel⟩
      | true =>
          simp only [hq, ↓reduceIte] at h
          cases hb : evalIRStmt .machine body s1 with
          | fault => simp [hb] at h
          | halted _ => simp [hb] at h
          | cont s1a =>
              simp only [hb] at h
              obtain ⟨s2a, hb2, hrelA⟩ := ih s1 s2 hrel s1a hb
              obtain ⟨s2f, hw2, hrelF⟩ := evalWhileFuel_remapInFull onOk onRej body ih fuel cond hc s1a s2a hrelA s1' h
              exact ⟨s2f, by unfold evalWhileFuel; simp [hrel.1 cond hc, hq, hb2, hw2], hrelF⟩

private theorem evalIRStmt_remapInToScr (onOk onRej : Slot → IRStmt) :
    ∀ (stmt : IRStmt), stmt.wfSlots → safeForInToScr stmt = true →
      ∀ (s1 s2 : IRState), RelInToScrFull s1 s2 →
      (∀ s1', evalIRStmt .machine stmt s1 = .cont s1' →
        ∃ s2', evalIRStmt .machine (remapInToScratchAndReturn onOk onRej stmt) s2 = .cont s2' ∧
          RelInToScrFull s1' s2') ∧
      (∀ r1, evalIRStmt .machine stmt s1 = .halted r1 →
        ∃ (isOk : Bool) (vSlot : Slot) (s2h : IRState),
          vSlot < MAX_SLOTS ∧
          r1.status = (if isOk then 1#64 else 0#64) ∧
          r1.reply = r1.state.slots vSlot ∧
          RelInToScrFull r1.state s2h ∧
          evalIRStmt .machine (remapInToScratchAndReturn onOk onRej stmt) s2 =
            evalIRStmt .machine (if isOk then onOk vSlot else onRej vSlot) s2h)
  | .nop, _, _, s1, s2, hrel =>
      ⟨fun _ h => by cases h; exact ⟨s2, rfl, hrel⟩, fun _ h => by cases h⟩
  | .seq a b, ⟨hwa, hwb⟩, hsf, s1, s2, hrel => by
      simp only [safeForInToScr, Bool.and_eq_true] at hsf
      have iha := evalIRStmt_remapInToScr onOk onRej a hwa hsf.1.2 s1 s2 hrel
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases ha : evalIRStmt .machine a s1 with
        | fault => simp [ha] at h
        | halted _ => simp [ha] at h
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨s2b, hb2, hrelB⟩ := (evalIRStmt_remapInToScr onOk onRej b hwb hsf.2 s1a s2a hrelA).1 s1' h
            exact ⟨s2b, by simp [remapInToScratchAndReturn, evalIRStmt_seq, ha2, hb2], hrelB⟩
      · intro r1 h; unfold evalIRStmt at h
        cases ha : evalIRStmt .machine a s1 with
        | fault => simp [ha] at h
        | halted r0 =>
            exact absurd ha (evalIRStmt_noReturns_not_halted a hsf.1.1 s1 r0)
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH, hev⟩ :=
              (evalIRStmt_remapInToScr onOk onRej b hwb hsf.2 s1a s2a hrelA).2 r1 h
            exact ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH,
              by simp [remapInToScratchAndReturn, evalIRStmt_seq, ha2, hev]⟩
  | .assignConst d v, _, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ =>
      ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d v, rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
          hsc, hout, heff⟩,
       fun _ h => by cases h⟩
  | .assignMov d src, ⟨_, hsrc⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ =>
      ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (s2.slots src), rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hsl src hsrc],
          hsc, hout, heff⟩,
       fun _ h => by cases h⟩
  | .assignBinOp d op l r, ⟨_, hl, hr⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hv : evalIRBinOp op (s1.slots l) (s1.slots r) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2.setSlot d v, by unfold remapInToScratchAndReturn evalIRStmt; simp [hsl l hl, hsl r hr, hv],
              fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
              hsc, hout, heff⟩
      · intro _ h; unfold evalIRStmt at h; split at h <;> cases h
  | .select d c t f, ⟨_, hc, ht, hf⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ =>
      ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (if s2.slots c != 0#64 then s2.slots t else s2.slots f), rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hsl c hc, hsl t ht, hsl f hf],
          hsc, hout, heff⟩,
       fun _ h => by cases h⟩
  | .loadWord d buf idx, ⟨_, hidx⟩, hsf, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          cases buf with
          | scratchBuf => simp [safeForInToScr] at hsf
          | inBuf =>
              exact ⟨s2.setSlot d (s1.readBuf .inBuf (s1.slots idx).toNat),
                by unfold remapInToScratchAndReturn evalIRStmt; dsimp only; rw [hsl idx hidx]; simp [hk, IRState.readBuf, hsc],
                fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
                hsc, hout, heff⟩
          | outBuf =>
              exact ⟨s2.setSlot d (s1.readBuf .outBuf (s1.slots idx).toNat),
                by unfold remapInToScratchAndReturn evalIRStmt; dsimp only; rw [hsl idx hidx]; simp [hk, IRState.readBuf, hout],
                fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
                hsc, hout, heff⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord buf idx val, ⟨hidx, hval⟩, hsf, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      cases buf with
      | scratchBuf => simp [safeForInToScr] at hsf
      | outBuf =>
          constructor
          · intro s1' h; unfold evalIRStmt at h; dsimp only at h
            split at h
            · rename_i hk; cases h
              exact ⟨s2.writeBuf .outBuf (s1.slots idx).toNat (s1.slots val),
                by unfold remapInToScratchAndReturn evalIRStmt; simp [hsl idx hidx, hsl val hval, hk],
                hsl, hsc, by simp [IRState.writeBuf, hout], heff⟩
            · cases h
          · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect t a0 a1 a2, ⟨ht, h0, h1, h2⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hlt; cases h
          exact ⟨s2.pushEffect { tag := s1.slots t, arg0 := s1.slots a0, arg1 := s1.slots a1, arg2 := s1.slots a2 },
            by unfold remapInToScratchAndReturn evalIRStmt; simp [heff, hlt, hsl t ht, hsl a0 h0, hsl a1 h1, hsl a2 h2],
            hsl, hsc, hout, by simp [IRState.pushEffect, heff]⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse c t e, ⟨hc, hwt, hwe⟩, hsf, s1, s2, hrel => by
      simp only [safeForInToScr, Bool.and_eq_true] at hsf
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hq : (s1.slots c != 0#64) with
        | true =>
            simp only [hq, ↓reduceIte] at h
            obtain ⟨s2', ht2, hrel'⟩ := (evalIRStmt_remapInToScr onOk onRej t hwt hsf.1 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapInToScratchAndReturn evalIRStmt; simp [hrel.1 c hc, hq, ht2], hrel'⟩
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s2', he2, hrel'⟩ := (evalIRStmt_remapInToScr onOk onRej e hwe hsf.2 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapInToScratchAndReturn evalIRStmt; simp [hrel.1 c hc, hq, he2], hrel'⟩
      · intro r1 h; unfold evalIRStmt at h
        cases hq : (s1.slots c != 0#64) with
        | true =>
            simp only [hq, ↓reduceIte] at h
            obtain ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH, hev⟩ :=
              (evalIRStmt_remapInToScr onOk onRej t hwt hsf.1 s1 s2 hrel).2 r1 h
            exact ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH,
              by rw [show evalIRStmt .machine (remapInToScratchAndReturn onOk onRej (.ifThenElse c t e)) s2 =
                     if (s2.slots c != 0#64) then evalIRStmt .machine (remapInToScratchAndReturn onOk onRej t) s2
                     else evalIRStmt .machine (remapInToScratchAndReturn onOk onRej e) s2 from rfl,
                     hrel.1 c hc, hq]
                 simpa only [↓reduceIte] using hev⟩
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH, hev⟩ :=
              (evalIRStmt_remapInToScr onOk onRej e hwe hsf.2 s1 s2 hrel).2 r1 h
            exact ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH,
              by rw [show evalIRStmt .machine (remapInToScratchAndReturn onOk onRej (.ifThenElse c t e)) s2 =
                     if (s2.slots c != 0#64) then evalIRStmt .machine (remapInToScratchAndReturn onOk onRej t) s2
                     else evalIRStmt .machine (remapInToScratchAndReturn onOk onRej e) s2 from rfl,
                     hrel.1 c hc, hq]
                 simpa only [Bool.false_eq_true, ↓reduceIte] using hev⟩
  | .whileLoop b c body, ⟨hc, hwb⟩, hsf, s1, s2, hrel => by
      simp only [safeForInToScr, Bool.and_eq_true] at hsf
      have ih := fun sa sb hr => (evalIRStmt_remapInToScr onOk onRej body hwb hsf.2 sa sb hr).1
      constructor
      · intro s1' h
        exact evalWhileFuel_remapInFull onOk onRej body ih b c hc s1 s2 hrel s1' h
      · intro r1 h
        exact absurd h (evalIRStmt_noReturns_not_halted (.whileLoop b c body) hsf.1 s1 r1)
  | .returnOk v, hv, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases h),
       fun r1 h => (by
         cases h
         exact ⟨true, v, s2, hv, rfl, rfl, hrel, rfl⟩)⟩
  | .returnReject e, he, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases h),
       fun r1 h => (by
         cases h
         exact ⟨false, e, s2, he, rfl, rfl, hrel, rfl⟩)⟩

/-- Static check that every execution path of `stmt` ends in `.returnOk` or `.returnReject`. -/
noncomputable def alwaysHalts : IRStmt → Bool
  | .seq a b => alwaysHalts a || alwaysHalts b
  | .ifThenElse _ t e => alwaysHalts t && alwaysHalts e
  | .returnOk _ => true
  | .returnReject _ => true
  | _ => false

private theorem evalIRStmt_alwaysHalts_ne_cont :
    ∀ (s : IRStmt), alwaysHalts s = true → ∀ st s', evalIRStmt .machine s st ≠ .cont s' := by
  intro s
  induction s with
  | seq a b iha ihb =>
      intro ha st s' h; simp only [alwaysHalts, Bool.or_eq_true] at ha
      unfold evalIRStmt at h
      cases h1 : evalIRStmt .machine a st with
      | fault => simp [h1] at h
      | halted _ => simp [h1] at h
      | cont st1 =>
          simp only [h1] at h
          rcases ha with ha1 | hb1
          · exact iha ha1 st st1 h1
          · exact ihb hb1 st1 s' h
  | ifThenElse _ t e iht ihe =>
      intro ha st s' h; simp only [alwaysHalts, Bool.and_eq_true] at ha
      unfold evalIRStmt at h; split at h
      · exact iht ha.1 st s' h
      · exact ihe ha.2 st s' h
  | returnOk _ => intro _ st s' h; cases h
  | returnReject _ => intro _ st s' h; cases h
  | _ => intro ha; cases ha

theorem seatsSortedSetInterchangeIR_eval_spec (mask : U64) (inp : SeatsInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res,
      evalIRProg seatsSortedSetInterchangeIR (IRInput.ofMachine [mask] cmd a0 a1 a2) = some res ∧
      seatsAbstractContract.step (bitsetDenotes mask) inp
        (bitsetDenotes (res.outWords.getD 0 0#64))
        (decodeSeatsOutcome res.status res.reply) res.effects ∧
      (res.status = 1#64 ∨ res.status = 0#64) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  -- Step 1: decode `mask` into 65-word `SortedSetInv` array `arr` in `scratchBuf`
  obtain ⟨arr, s1, hdec, hinv, hdenArr, hslotsEq, hscrEq, houtZ, heffZ⟩ :=
    decodeMaskToSorted_spec mask cmd a0 a1 a2
  -- Step 2: invoke UNCHANGED `WrelaIRSpecLib.seatsSortedSetIR_eval_spec` on `arr`!
  have hsorted := seatsSortedSetIR_eval_spec arr hinv inp
  dsimp only at hsorted; rw [hargs] at hsorted; dsimp only at hsorted
  obtain ⟨resS, hevalS, hinv', hstepA⟩ := hsorted
  let sInitArr := initIRState (IRInput.ofMachine arr cmd a0 a1 a2)
  have hsafe : safeForInToScr seatsSortedSetIR.body = true := by decide
  have hhalts : alwaysHalts seatsSortedSetIR.body = true := by decide
  have hrelInit : RelInToScrFull sInitArr s1 :=
    ⟨hslotsEq, hscrEq, houtZ, heffZ⟩
  have hnoCont : ∀ s', evalIRStmt .machine seatsSortedSetIR.body sInitArr ≠ .cont s' :=
    evalIRStmt_alwaysHalts_ne_cont seatsSortedSetIR.body hhalts sInitArr
  unfold evalIRProg at hevalS
  change (match evalIRStmt .machine seatsSortedSetIR.body sInitArr with
    | .halted ret => some { status := ret.status, reply := ret.reply, outWords := readIROutWords ret.state 65, effects := ret.state.effects }
    | .cont st' => some { status := 0#64, reply := 0#64, outWords := readIROutWords st' 65, effects := st'.effects }
    | .fault => none) = some resS at hevalS
  cases hstS : evalIRStmt .machine seatsSortedSetIR.body sInitArr with
  | fault => simp [hstS] at hevalS
  | cont sC => exact absurd hstS (hnoCont sC)
  | halted r1 =>
      simp only [hstS, Option.some.injEq] at hevalS
      subst hevalS
      -- Step 2b: transfer `seatsSortedSetIR.body` from `inBuf` to `scratchBuf` via `evalIRStmt_remapInToScr`!
      obtain ⟨isOk, vSlot, s2h, hvSlot, hr1St, hr1Rep, hrelH, hremEv⟩ :=
        (evalIRStmt_remapInToScr (encodeSortedAndReturn true) (encodeSortedAndReturn false)
          seatsSortedSetIR.body seatsSortedSetIR_wf.1 hsafe sInitArr s1 hrelInit).2 r1 hstS
      -- Step 3: encode `s2h.outMem[0..64]` (`SortedSetInv`) back to `outBuf[0]`!
      have houtMatch : ∀ k, k < 65 → s2h.outMem k = (readIROutWords r1.state 65).getD k 0#64 := by
        intro k hk; rw [hrelH.2.2.1, readIROutWords_getD r1.state 65 k hk]
      obtain ⟨newMask, retF, hencF, hretSt, hretRep, hretOut0, hretEff, hdenNew⟩ :=
        encodeSortedAndReturn_spec isOk vSlot (readIROutWords r1.state 65) hinv' s2h houtMatch
      have hbodyEv :
          evalIRStmt .machine seatsSortedSetInterchangeIR.body
            (initIRState (IRInput.ofMachine [mask] cmd a0 a1 a2)) = .halted retF := by
        change evalIRStmt .machine (.seq decodeMaskToSortedStmt _) _ = _
        rw [evalIRStmt_seq, hdec]
        dsimp only
        rw [hremEv]
        cases isOk <;> exact hencF
      refine ⟨{ status := retF.status, reply := retF.reply,
                outWords := readIROutWords retF.state 1, effects := retF.state.effects },
        by unfold evalIRProg; dsimp only; rw [show seatsSortedSetInterchangeIR.mode = .machine from rfl, hbodyEv]; rfl,
        ?_, by cases isOk <;> simp [hretSt]⟩
      have hout0 : (readIROutWords retF.state 1).getD 0 0#64 = newMask := by
        rw [readIROutWords_getD retF.state 1 0 (by decide)]; exact hretOut0
      have hrepEq : retF.reply = r1.reply := by
        rw [hretRep, hrelH.1 vSlot hvSlot, hr1Rep]
      have hstEq : retF.status = r1.status := by rw [hretSt, hr1St]
      have heffEq : retF.state.effects = r1.state.effects := by rw [hretEff, hrelH.2.2.2]
      rw [hout0, hdenNew, hrepEq, hstEq, heffEq, ← hdenArr]
      exact hstepA



/-! ### 10E.1 Canonical Private-ABI Wasm Modules for All 4 Shared-IR Applications -/

noncomputable def wasmCanonSearchArgminMod : WasmModule :=
  compileIRToWasmCanonPureSeq searchArgminIR 1 1024

noncomputable def wasmCanonFundedLedgerMod : WasmModule :=
  compileIRToWasmCanonMachine fundedLedgerCanonIR 8 1

noncomputable def wasmCanonSeatsBitsetMod : WasmModule :=
  compileIRToWasmCanonMachine seatsBitsetIR 1 2

noncomputable def wasmCanonSeatsSortedSetMod : WasmModule :=
  compileIRToWasmCanonMachine seatsSortedSetInterchangeIR 1 2

noncomputable def wasmCanonSearchArgminBytes : List UInt8 :=
  encodeModule wasmCanonSearchArgminMod

noncomputable def wasmCanonFundedLedgerBytes : List UInt8 :=
  encodeModule wasmCanonFundedLedgerMod

noncomputable def wasmCanonSeatsBitsetBytes : List UInt8 :=
  encodeModule wasmCanonSeatsBitsetMod

noncomputable def wasmCanonSeatsSortedSetBytes : List UInt8 :=
  encodeModule wasmCanonSeatsSortedSetMod

theorem wasmCanonSearchArgmin_validatePrivateApp (c : WasmAppContract) (expD : List UInt8)
    (hprof : c.profile = .wasm_int_private) (hlay : c.layout = standardPrivateLayout)
    (hentry : c.entryName = "handle_frame") (hsig : c.entrySig = .i32PairToI32)
    (hdig : c.expectedDigest = some expD) :
    validatePrivateApp c wasmCanonSearchArgminBytes (some expD) = .ok ⟨wasmCanonSearchArgminMod⟩ :=
  compileIRToWasmCanonPureSeq_validatePrivateApp searchArgminIR searchArgminIR_wf 1 1024
    (compileFuncBody_payload_lt_canon searchArgminIR (by decide)) c expD hprof hlay hentry hsig hdig

theorem wasmCanonFundedLedger_validatePrivateApp (c : WasmAppContract) (expD : List UInt8)
    (hprof : c.profile = .wasm_int_private) (hlay : c.layout = standardPrivateLayout)
    (hentry : c.entryName = "handle_frame") (hsig : c.entrySig = .i32PairToI32)
    (hdig : c.expectedDigest = some expD) :
    validatePrivateApp c wasmCanonFundedLedgerBytes (some expD) = .ok ⟨wasmCanonFundedLedgerMod⟩ :=
  compileIRToWasmCanonMachine_validatePrivateApp fundedLedgerCanonIR fundedLedgerCanonIR_wf 8 1
    (compileFuncBody_payload_lt_canon fundedLedgerCanonIR (by decide)) c expD hprof hlay hentry hsig hdig

theorem wasmCanonSeatsBitset_validatePrivateApp (c : WasmAppContract) (expD : List UInt8)
    (hprof : c.profile = .wasm_int_private) (hlay : c.layout = standardPrivateLayout)
    (hentry : c.entryName = "handle_frame") (hsig : c.entrySig = .i32PairToI32)
    (hdig : c.expectedDigest = some expD) :
    validatePrivateApp c wasmCanonSeatsBitsetBytes (some expD) = .ok ⟨wasmCanonSeatsBitsetMod⟩ :=
  compileIRToWasmCanonMachine_validatePrivateApp seatsBitsetIR seatsBitsetIR_wf 1 2
    (compileFuncBody_payload_lt_canon seatsBitsetIR (by decide)) c expD hprof hlay hentry hsig hdig

theorem wasmCanonSeatsSortedSet_validatePrivateApp (c : WasmAppContract) (expD : List UInt8)
    (hprof : c.profile = .wasm_int_private) (hlay : c.layout = standardPrivateLayout)
    (hentry : c.entryName = "handle_frame") (hsig : c.entrySig = .i32PairToI32)
    (hdig : c.expectedDigest = some expD) :
    validatePrivateApp c wasmCanonSeatsSortedSetBytes (some expD) = .ok ⟨wasmCanonSeatsSortedSetMod⟩ :=
  compileIRToWasmCanonMachine_validatePrivateApp seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf 1 2
    (compileFuncBody_payload_lt_canon seatsSortedSetInterchangeIR (by decide)) c expD hprof hlay hentry hsig hdig

/-- Exact byte encoding of the canonical `["memory", "handle_frame"]` export section
    (eliminating `@[extern]` `String.toUTF8` for pure-kernel `candidate_bytes_exact` proofs). -/
theorem encodeExportSec_canon (m : WasmModule)
    (he : m.exports = [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }]) :
    encodeExportSec m =
      [0x07, 0x19, 0x02,
       0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
       0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] := by
  have hm : "memory".toUTF8.toList = [0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79] := by
    rw [byteArray_toList_eq]; simp only [String.toUTF8]; decide
  have hh : "handle_frame".toUTF8.toList =
      [0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65] := by
    rw [byteArray_toList_eq]; simp only [String.toUTF8]; decide
  unfold encodeExportSec encodeSection encodeVec encodeExport encodeName
  rw [he]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, hm, hh]
  rfl

/-- Helper for chunked `List UInt8` equality proofs (keeps kernel recursion depth bounded!). -/
theorem list_append_eq_of_eq {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) :
    a ++ b = c ++ d := by
  rw [h1, h2]

theorem wasmCostWithinBound_of_le {c1 c2 : WasmCostVec} {b : WrelaCore.Constitution.CostBound} {n : Nat}
    (hle : c1.le c2) (hb : wasmCostWithinBound c2 b n) :
    wasmCostWithinBound c1 b n := by
  unfold wasmCostWithinBound wasmCostToCoreCostVec at hb ⊢
  simp only [WrelaCore.Isa.Rv64.CostVec.le] at hb ⊢
  simp only [WasmCostVec.le] at hle
  omega

theorem decodeWasmScalarOutcome_ok_8 (v : U64) :
    decodeWasmScalarOutcome 8#32 (encodeU64LE v) =
      some (.ok (WrelaCore.Core.Canonical.wordToCanonVal v)) := by
  unfold decodeWasmScalarOutcome
  have hnn : ¬ ((8#32 : BitVec 32).toInt < 0) := by decide
  simp only [hnn, ↓reduceIte]
  rw [← List.append_nil (encodeU64LE v), decodeU64LE_encodeU64LE v []]

theorem decodeWasmScalarOutcome_accept_eff (k : Nat) (hk : k ≤ 3) (v : U64) :
    decodeWasmScalarOutcome ((BitVec.ofNat 32 (k * 32) <<< 24) ||| 8#32) (encodeU64LE v) =
      some (.ok (WrelaCore.Core.Canonical.wordToCanonVal v)) := by
  unfold decodeWasmScalarOutcome
  have hnn : ¬ (((BitVec.ofNat 32 (k * 32) <<< 24) ||| 8#32).toInt < 0) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  simp only [hnn, ↓reduceIte]
  rw [← List.append_nil (encodeU64LE v), decodeU64LE_encodeU64LE v []]

theorem decodeWasmScalarOutcome_reject (bs : List UInt8) :
    decodeWasmScalarOutcome 0xFFFFFFFF#32 bs =
      some (.reject (WrelaCore.Core.Canonical.wordToCanonVal (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat))) := by
  unfold decodeWasmScalarOutcome
  have hneg : (0xFFFFFFFF#32 : BitVec 32).toInt < 0 := by decide
  simp only [hneg, ↓reduceIte]

theorem decodeWasmEffects_empty (emits : List WrelaCore.Core.Canonical.CanonEffectCall) :
    decodeWasmEffects? emits [] = some [] := by
  unfold decodeWasmEffects?; rfl

theorem decodeWasmEffects_single_3 (ec : WrelaCore.Core.Canonical.CanonEffectCall)
    (hlen : ec.args.length = 3) (a0 a1 a2 : U64) :
    decodeWasmEffects? [ec] (encodeWordsLE [0#64, a0, a1, a2]) =
      some [(ec.name, [WrelaCore.Core.Canonical.wordToCanonVal a0,
                       WrelaCore.Core.Canonical.wordToCanonVal a1,
                       WrelaCore.Core.Canonical.wordToCanonVal a2])] := by
  have hlenBytes : (encodeWordsLE [0#64, a0, a1, a2]).length = 32 := by
    rw [encodeWordsLE_length]; rfl
  unfold decodeWasmEffects?
  rw [hlenBytes]
  simp only [show (32 % 32 != 0) = false from by decide, Bool.false_eq_true, ↓reduceIte,
    show 32 / 32 = 1 from by decide]
  unfold decodeWasmEffects?.go
  simp only [encodeWordsLE, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [decodeU64LE_encodeU64LE 0#64 _]; dsimp only
  rw [decodeU64LE_encodeU64LE a0 _]; dsimp only
  rw [decodeU64LE_encodeU64LE a1 _]; dsimp only
  rw [← List.append_nil (encodeU64LE a2), decodeU64LE_encodeU64LE a2 []]; dsimp only
  simp [hlen, decodeWasmEffects?.go]

theorem encodeInstrs_append_eq (a b : List Instr) :
    encodeInstrs (a ++ b) = encodeInstrs a ++ encodeInstrs b := by
  induction a with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, encodeInstrs, ih, List.append_assoc]

end WrelaIRToWasm
