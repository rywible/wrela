/-
  MatrixRef: Behavioral Matrix Reference Specification, Balanced Host Partitioning,
  and Checked Level 3 `shared_regions` Layout Function.

  Tier 3 proof artifact (`cas_seed/targets/wasm/shared_regions_matrix/`).
  ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
  ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
  ZERO `implemented_by`, ZERO `Float`.

  Contents:
  1. Exact behavioral feature-mask matrix specification (`matrixRef`) in host-major
     then catalog order (`h * J + j`), proving refinement to repeated ordered
     single-mask batches (`matrixRef_refines_single_mask_batches`), exact indexing,
     and match-count accounting (`matrixTotalMatches`).
  2. Balanced contiguous host partition (`sliceStart`, `sliceHosts`, `sliceEnd`)
     handling arbitrary `(H, W)` with `W ≥ 1`, including uneven host counts (`H % W ≠ 0`)
     and empty surplus workers (`W > H` → `sliceHosts H W i = 0`).
  3. Checked physical layout constructor `mkMatrixL3Layout (H J W pages : Nat)`
     allocating ONE frozen input region `I` (`4 * H + 4 * J` bytes holding all `H`
     host masks + ONE shared `J`-row catalog), disjoint host-major per-worker output
     regions `O_i` (`sliceHosts H W i * J` bytes), and disjoint 4-byte-aligned
     per-worker scratch regions `S_i` (`4 * sliceHosts H W i` bytes).
  4. Universal soundness theorem `mkMatrixL3Layout_valid` proving `L3LayoutValid`
     (exact `Nat` half-open interval non-overlap, zero 32-bit wraparound) and clean
     rejection theorems for zero workers, invalid page counts, memory-ceiling
     overflow, and 32-bit integer overflow.
-/

import WrelaTargets.Isa.WasmSharedRegions

namespace CasSeed.Wasm.SharedRegionsMatrix

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSharedRegions

/-! ## 1. Behavioral Feature-Mask Matrix Specification & Single-Mask Refinement -/

/-- Ordered single-mask batch reference: for a single public host mask `avail`
    and ordered catalog `required[0..J)`, entry `j` is `1` iff
    `(required[j] &&& avail) == required[j]`, else `0`. -/
def singleMaskBatchRef (avail : BitVec 32) (required : List (BitVec 32)) : List UInt8 :=
  required.map (fun req => if (req &&& avail) == req then (1 : UInt8) else (0 : UInt8))

/-- Exact behavioral matrix reference specification in host-major then catalog order
    (`entry(h, j)` sits at index `h * required.length + j`). -/
def matrixRef (available required : List (BitVec 32)) : List UInt8 :=
  available.flatMap (fun av => singleMaskBatchRef av required)

/-- Exact match count for one host row against catalog `required`. -/
def hostRowMatchCount (avail : BitVec 32) (required : List (BitVec 32)) : Nat :=
  (singleMaskBatchRef avail required).foldl (fun acc b => acc + b.toNat) 0

/-- Exact total match count across host slice `[hStart, hEnd)`. -/
def sliceMatchCount (available required : List (BitVec 32)) (hStart hEnd : Nat) : Nat :=
  ((List.range (hEnd - hStart)).map (fun k => hStart + k)).foldl
    (fun acc h =>
      match available[h]? with
      | some av => acc + hostRowMatchCount av required
      | none    => acc)
    0

/-- Exact total match count across the entire `H × J` matrix. -/
def matrixTotalMatches (available required : List (BitVec 32)) : Nat :=
  available.foldl (fun acc av => acc + hostRowMatchCount av required) 0

theorem singleMaskBatchRef_eq_featureMaskRowRef (avail : BitVec 32) (required : List (BitVec 32)) :
    singleMaskBatchRef avail required = featureMaskRowRef avail required := rfl

theorem matrixRef_eq_featureMaskMatrixRef (available required : List (BitVec 32)) :
    matrixRef available required = featureMaskMatrixRef available required := rfl

theorem singleMaskBatchRef_length (avail : BitVec 32) (required : List (BitVec 32)) :
    (singleMaskBatchRef avail required).length = required.length := by
  simp [singleMaskBatchRef]

theorem singleMaskBatchRef_getElem? (avail : BitVec 32) (required : List (BitVec 32))
    (j : Nat) (hj : j < required.length) :
    (singleMaskBatchRef avail required)[j]? =
      some (if (required[j] &&& avail) == required[j] then (1 : UInt8) else (0 : UInt8)) := by
  simp [singleMaskBatchRef, hj]

theorem matrixRef_length (available required : List (BitVec 32)) :
    (matrixRef available required).length = available.length * required.length := by
  induction available with
  | nil => simp [matrixRef]
  | cons av rest ih =>
    simp only [matrixRef, List.flatMap_cons, List.length_append, List.length_cons,
               singleMaskBatchRef_length]
    change required.length + (matrixRef rest required).length = (rest.length + 1) * required.length
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Refinement theorem (`matrixRef_refines_single_mask_batches`):
    `matrixRef` is the exact ordered concatenation of repeated single-mask
    batches over `available`, with length `H * J` and exact host-major index
    `(h * J + j)` matching `(required[j] &&& available[h]) == required[j]`. -/
theorem matrixRef_refines_single_mask_batches (available required : List (BitVec 32)) :
    matrixRef available required = available.flatMap (fun av => singleMaskBatchRef av required) ∧
    matrixRef available required = featureMaskMatrixRef available required ∧
    (matrixRef available required).length = available.length * required.length ∧
    (∀ (h : Nat) (hh : h < available.length) (j : Nat) (hj : j < required.length),
      (matrixRef available required)[h * required.length + j]? =
        some (if (required[j] &&& available[h]) == required[j] then (1 : UInt8) else (0 : UInt8))) := by
  refine ⟨rfl, rfl, matrixRef_length available required, ?_⟩
  intro h hh j hj
  induction available generalizing h with
  | nil => simp at hh
  | cons av rest ih =>
    cases h with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, matrixRef, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [singleMaskBatchRef_length]; exact hj)]
      exact singleMaskBatchRef_getElem? av required j hj
    | succ h' =>
      simp only [matrixRef, List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (singleMaskBatchRef av required).length = required.length :=
        singleMaskBatchRef_length av required
      have hge : required.length ≤ (h' + 1) * required.length + j := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem?_append_right (by omega)]
      have hsub : (h' + 1) * required.length + j - (singleMaskBatchRef av required).length =
          h' * required.length + j := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      exact ih h' (by simp at hh; omega)

private theorem foldl_add_byte_shift (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc + b.toNat) init =
      init + bs.foldl (fun acc b => acc + b.toNat) 0 := by
  induction bs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + b.toNat), ih b.toNat, Nat.add_assoc]

theorem hostRowMatchCount_le (avail : BitVec 32) (required : List (BitVec 32)) :
    hostRowMatchCount avail required ≤ required.length := by
  unfold hostRowMatchCount singleMaskBatchRef
  induction required with
  | nil => simp
  | cons req rest ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add_byte_shift]
    have hb : (if (req &&& avail) == req then (1 : UInt8) else (0 : UInt8)).toNat ≤ 1 := by
      split <;> decide
    omega

theorem hostRowMatchCount_append (avail : BitVec 32) (xs ys : List (BitVec 32)) :
    hostRowMatchCount avail (xs ++ ys) =
      hostRowMatchCount avail xs + hostRowMatchCount avail ys := by
  unfold hostRowMatchCount singleMaskBatchRef
  rw [List.map_append, List.foldl_append, foldl_add_byte_shift]

theorem hostRowMatchCount_take_zero (avail : BitVec 32) (required : List (BitVec 32)) :
    hostRowMatchCount avail (required.take 0) = 0 := rfl

theorem hostRowMatchCount_take_succ (avail : BitVec 32) (required : List (BitVec 32))
    (j : Nat) (hj : j < required.length) :
    hostRowMatchCount avail (required.take (j + 1)) =
      hostRowMatchCount avail (required.take j) +
        (featureMaskByte avail (required[j]'hj)).toNat := by
  rw [List.take_succ_eq_append_getElem hj, hostRowMatchCount_append]
  simp [hostRowMatchCount, singleMaskBatchRef, featureMaskByte]

theorem sliceMatchCount_self (available required : List (BitVec 32)) (hStart : Nat) :
    sliceMatchCount available required hStart hStart = 0 := by
  simp [sliceMatchCount]

theorem sliceMatchCount_succ (available required : List (BitVec 32))
    (hStart h : Nat) (hlo : hStart ≤ h) (hh : h < available.length) :
    sliceMatchCount available required hStart (h + 1) =
      sliceMatchCount available required hStart h +
        hostRowMatchCount (available[h]'hh) required := by
  unfold sliceMatchCount
  have hsub : h + 1 - hStart = (h - hStart) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
  have hadd : hStart + (h - hStart) = h := by omega
  simp [hadd, hh]

/-! ## 2. Balanced Contiguous Host Partition (Uneven & Empty-Surplus Safe) -/

/-- Starting host index assigned to worker `i` in a balanced partition of `H` hosts
    across `W` workers (`0 < W`). First `H % W` workers get `H / W + 1` hosts;
    remaining workers get `H / W` hosts (which is `0` when `W > H` and `i ≥ H`). -/
def sliceStart (H W i : Nat) : Nat :=
  (H / W) * i + min i (H % W)

/-- Number of host rows assigned to worker `i` (`0` for surplus workers when `i ≥ H`). -/
def sliceHosts (H W i : Nat) : Nat :=
  H / W + if i < H % W then 1 else 0

/-- Exclusive ending host index assigned to worker `i`. -/
def sliceEnd (H W i : Nat) : Nat :=
  sliceStart H W i + sliceHosts H W i

theorem sliceStart_zero (H W : Nat) : sliceStart H W 0 = 0 := by
  simp [sliceStart]

theorem sliceStart_le_sliceEnd (H W i : Nat) : sliceStart H W i ≤ sliceEnd H W i :=
  Nat.le_add_right _ _

theorem sliceStart_succ (H W i : Nat) : sliceStart H W (i + 1) = sliceEnd H W i := by
  unfold sliceEnd sliceHosts sliceStart
  by_cases hlt : i < H % W
  · have h1 : min i (H % W) = i := Nat.min_eq_left (Nat.le_of_lt hlt)
    have h2 : min (i + 1) (H % W) = i + 1 := Nat.min_eq_left hlt
    rw [h1, h2, Nat.mul_add, Nat.mul_one]
    simp only [hlt, ↓reduceIte]
    omega
  · have hge : H % W ≤ i := Nat.le_of_not_lt hlt
    have h1 : min i (H % W) = H % W := Nat.min_eq_right hge
    have h2 : min (i + 1) (H % W) = H % W := Nat.min_eq_right (Nat.le_succ_of_le hge)
    rw [h1, h2, Nat.mul_add, Nat.mul_one]
    simp only [hlt, ↓reduceIte]
    omega

theorem sliceStart_mono (H W : Nat) {a b : Nat} (hab : a ≤ b) :
    sliceStart H W a ≤ sliceStart H W b := by
  unfold sliceStart
  have h1 : (H / W) * a ≤ (H / W) * b := Nat.mul_le_mul_left (H / W) hab
  have h2 : min a (H % W) ≤ min b (H % W) := by omega
  omega

theorem sliceStart_eq_H (H W : Nat) (hW : 0 < W) : sliceStart H W W = H := by
  unfold sliceStart
  have hmod : H % W < W := Nat.mod_lt H hW
  rw [Nat.min_eq_right (Nat.le_of_lt hmod), Nat.mul_comm]
  exact Nat.div_add_mod H W

theorem sliceEnd_le_H (H W i : Nat) (hW : 0 < W) (hi : i < W) :
    sliceEnd H W i ≤ H := by
  rw [← sliceStart_succ]
  exact Nat.le_trans (sliceStart_mono H W hi) (Nat.le_of_eq (sliceStart_eq_H H W hW))

theorem sliceEnd_le_sliceStart_of_lt (H W : Nat) {i j : Nat} (hij : i < j) :
    sliceEnd H W i ≤ sliceStart H W j := by
  rw [← sliceStart_succ]
  exact sliceStart_mono H W hij

/-- Empty surplus worker property: whenever `W > H` and `H ≤ i < W`, worker `i`
    receives an empty partition `[H, H)` (`sliceHosts H W i = 0`). -/
theorem balancedPartition_surplus_empty (H W i : Nat) (hgt : H < W) (hi : H ≤ i) :
    sliceHosts H W i = 0 ∧ sliceStart H W i = H ∧ sliceEnd H W i = H := by
  have hdiv : H / W = 0 := Nat.div_eq_of_lt hgt
  have hmod : H % W = H := Nat.mod_eq_of_lt hgt
  unfold sliceEnd sliceHosts sliceStart
  simp [hdiv, hmod, Nat.min_eq_right hi, Nat.not_lt.mpr hi]

private theorem list_range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ b' ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
        ih, List.append_assoc]

private theorem balancedPartition_prefix_eq (H W n : Nat) :
    (List.range n).flatMap (fun i =>
      (List.range (sliceEnd H W i - sliceStart H W i)).map (fun k => sliceStart H W i + k)) =
    List.range (sliceStart H W n) := by
  induction n with
  | zero => simp [sliceStart_zero]
  | succ n' ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, sliceStart_succ]
    have hle : sliceStart H W n' ≤ sliceEnd H W n' := sliceStart_le_sliceEnd H W n'
    have hadd : sliceStart H W n' + (sliceEnd H W n' - sliceStart H W n') = sliceEnd H W n' := by
      omega
    rw [← list_range_add, hadd]

private theorem finRange_map_val (W : Nat) :
    (List.finRange W).map Fin.val = List.range W := by
  apply List.ext_getElem (by simp)
  intro _ _ _
  simp

/-- Universal partition coverage theorem: the balanced host partition covers `[0, H)`
    contiguously, disjointly, and in exact host order for ANY `H : Nat` and `W > 0`
    (including uneven splits and empty surplus workers). -/
theorem balancedPartition_valid (W H : Nat) (hW : 0 < W) :
    ValidHostPartition W H (fun i => sliceStart H W i.val) (fun i => sliceEnd H W i.val) := by
  unfold ValidHostPartition
  have hmap : (List.finRange W).flatMap (fun i =>
      (List.range (sliceEnd H W i.val - sliceStart H W i.val)).map (fun k => sliceStart H W i.val + k)) =
      ((List.finRange W).map Fin.val).flatMap (fun i =>
        (List.range (sliceEnd H W i - sliceStart H W i)).map (fun k => sliceStart H W i + k)) := by
    rw [List.flatMap_map]
  rw [hmap, finRange_map_val, balancedPartition_prefix_eq, sliceStart_eq_H H W hW]

/-! ## 3. Checked Level 3 Matrix Layout Function (`mkMatrixL3Layout`) -/

/-- Round `n` up to the next multiple of 4 (for naturally 4-byte-aligned `i32.store`
    scratch slots). -/
def align4 (n : Nat) : Nat :=
  ((n + 3) / 4) * 4

theorem le_align4 (n : Nat) : n ≤ align4 n := by
  unfold align4
  omega

theorem align4_mod4 (n : Nat) : align4 n % 4 = 0 := by
  unfold align4
  omega

/-- Byte offset of the shared catalog `required[0..J)` inside frozen input `I`:
    immediately after `available[0..H)` (`4 * H` bytes). -/
def matrixReqPtr (H : Nat) : Nat := 4 * H

/-- Byte length of frozen input region `I`: `4 * H + 4 * J` bytes holding all `H`
    host masks and ONE shared `J`-row catalog (independent of worker count `W`!). -/
def matrixInputBytes (H J : Nat) : Nat := 4 * H + 4 * J

/-- Byte offset of the host-major output matrix `O[0..H][0..J)`: immediately after `I`. -/
def matrixOutBase (H J : Nat) : Nat := matrixInputBytes H J

/-- 4-byte-aligned base offset of per-worker scratch regions `S_0 .. S_{W-1}`. -/
def matrixScratchBase (H J : Nat) : Nat := align4 (matrixOutBase H J + H * J)

/-- Exact total linear memory footprint required by `mkMatrixL3Layout H J W pages`
    in exact `Nat` (ZERO 32-bit wraparound):
    `align4 (4 * H + 4 * J + H * J) + 4 * H`. -/
def matrixL3TotalBytes (H J : Nat) : Nat := matrixScratchBase H J + 4 * H

/-- Construct the concrete `L3RegionLayout W` record once bounds are verified. -/
def buildMatrixL3Layout (H J W pages : Nat) : L3RegionLayout W :=
  { pages         := pages
    inputRegion   := { base := 0, len := matrixInputBytes H J }
    outputRegion  := fun i =>
      { base := matrixOutBase H J + sliceStart H W i.val * J
        len  := sliceHosts H W i.val * J }
    scratchRegion := fun i =>
      { base := matrixScratchBase H J + 4 * sliceStart H W i.val
        len  := 4 * sliceHosts H W i.val } }

/-- Checked Level 3 matrix layout constructor:
    - Requires `0 < W` (at least one worker slot),
    - Requires `1 ≤ pages ≤ MAX_L3_PAGES` (`1200` pages = 75 MiB),
    - Requires `matrixL3TotalBytes H J ≤ pages * WASM_PAGE_SIZE` in exact `Nat`
      (which simultaneously eliminates all memory-ceiling and 32-bit integer overflows!).
    Returns `some layout` iff all invariants hold, `none` otherwise. -/
def mkMatrixL3Layout (H J W pages : Nat) : Option (L3RegionLayout W) :=
  if 0 < W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
     matrixL3TotalBytes H J ≤ pages * WASM_PAGE_SIZE then
    some (buildMatrixL3Layout H J W pages)
  else
    none

/-- Decomposition helper: extract the checked invariants when `mkMatrixL3Layout` succeeds. -/
theorem mkMatrixL3Layout_some_iff {H J W pages : Nat} {layout : L3RegionLayout W} :
    mkMatrixL3Layout H J W pages = some layout ↔
      0 < W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
      matrixL3TotalBytes H J ≤ pages * WASM_PAGE_SIZE ∧
      layout = buildMatrixL3Layout H J W pages := by
  unfold mkMatrixL3Layout
  split
  · next h =>
    simp only [Option.some.injEq]
    exact ⟨fun heq => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, heq.symm⟩,
           fun ⟨_, _, _, _, heq⟩ => heq.symm⟩
  · next h =>
    constructor
    · intro hnone; cases hnone
    · intro ⟨h1, h2, h3, h4, _⟩; exact absurd ⟨h1, h2, h3, h4⟩ h

/-- Exact `Nat` arithmetic bounds guaranteed whenever `mkMatrixL3Layout` returns `some layout`:
    no 32-bit wraparound is possible on any pointer, length, product, or SIMD `+4` step. -/
theorem mkMatrixL3Layout_bounds {H J W pages : Nat} {layout : L3RegionLayout W}
    (h : mkMatrixL3Layout H J W pages = some layout) :
    0 < W ∧
    1 ≤ pages ∧
    pages ≤ MAX_L3_PAGES ∧
    layout.pages = pages ∧
    layout.memBytes = pages * WASM_PAGE_SIZE ∧
    matrixL3TotalBytes H J ≤ layout.memBytes ∧
    layout.memBytes ≤ MAX_L3_PAGES * WASM_PAGE_SIZE ∧
    layout.memBytes < 2 ^ 32 ∧
    matrixOutBase H J + H * J ≤ matrixScratchBase H J ∧
    matrixScratchBase H J + 4 * H ≤ layout.memBytes ∧
    4 * H + 4 * J ≤ layout.memBytes ∧
    J + 4 < 2 ^ 32 := by
  obtain ⟨hW, hp1, hpMax, hfit, hEq⟩ := mkMatrixL3Layout_some_iff.mp h
  subst hEq
  have hmemEq : (buildMatrixL3Layout H J W pages).memBytes = pages * WASM_PAGE_SIZE := rfl
  have hmaxBytes : pages * WASM_PAGE_SIZE ≤ MAX_L3_PAGES * WASM_PAGE_SIZE :=
    Nat.mul_le_mul_right WASM_PAGE_SIZE hpMax
  have hlt32 : MAX_L3_PAGES * WASM_PAGE_SIZE < 2 ^ 32 := by
    unfold MAX_L3_PAGES WASM_PAGE_SIZE; decide
  have halign : matrixOutBase H J + H * J ≤ matrixScratchBase H J := le_align4 _
  have htot : matrixL3TotalBytes H J = matrixScratchBase H J + 4 * H := rfl
  have h4j : 4 * J ≤ matrixL3TotalBytes H J := by
    unfold matrixL3TotalBytes matrixScratchBase matrixOutBase matrixInputBytes
    have := le_align4 (4 * H + 4 * J + H * J)
    omega
  refine ⟨hW, hp1, hpMax, rfl, hmemEq, by rw [hmemEq]; exact hfit,
          by rw [hmemEq]; exact hmaxBytes, by omega, halign,
          by rw [hmemEq, ← htot]; exact hfit,
          by unfold matrixOutBase matrixInputBytes at halign; omega,
          by omega⟩

/-- Single-catalog guarantee: frozen input `I` has exact size `4 * H + 4 * J`
    independent of worker count `W` (ONE shared catalog copy!). -/
theorem mkMatrixL3Layout_single_catalog {H J W pages : Nat} {layout : L3RegionLayout W}
    (h : mkMatrixL3Layout H J W pages = some layout) :
    layout.inputRegion = { base := 0, len := 4 * H + 4 * J } ∧
    (∀ i : Fin W, (layout.outputRegion i).len = sliceHosts H W i.val * J) ∧
    (∀ i : Fin W, (layout.scratchRegion i).len = 4 * sliceHosts H W i.val) := by
  obtain ⟨_, _, _, _, hEq⟩ := mkMatrixL3Layout_some_iff.mp h
  subst hEq
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Master Layout Soundness Theorem (`mkMatrixL3Layout_valid`)**:
    Whenever `mkMatrixL3Layout H J W pages = some layout`, `L3LayoutValid layout` holds
    universally over ALL `(H, J, W, pages)` with exact half-open interval non-overlap
    and zero integer overflow! -/
theorem mkMatrixL3Layout_valid (H J W pages : Nat) (layout : L3RegionLayout W)
    (h : mkMatrixL3Layout H J W pages = some layout) :
    L3LayoutValid layout := by
  obtain ⟨hW, hp1, hpMax, hfit, hEq⟩ := mkMatrixL3Layout_some_iff.mp h
  subst hEq
  have halign : matrixOutBase H J + H * J ≤ matrixScratchBase H J := le_align4 _
  have houtEnd : ∀ i : Fin W,
      ((buildMatrixL3Layout H J W pages).outputRegion i).base +
      ((buildMatrixL3Layout H J W pages).outputRegion i).len =
      matrixOutBase H J + sliceEnd H W i.val * J := by
    intro i
    dsimp [buildMatrixL3Layout, sliceEnd]
    rw [Nat.add_mul, Nat.add_assoc]
  have hscrEnd : ∀ i : Fin W,
      ((buildMatrixL3Layout H J W pages).scratchRegion i).base +
      ((buildMatrixL3Layout H J W pages).scratchRegion i).len =
      matrixScratchBase H J + 4 * sliceEnd H W i.val := by
    intro i
    dsimp [buildMatrixL3Layout, sliceEnd]
    rw [Nat.mul_add, Nat.add_assoc]
  refine
    { pagesPos := hp1
      pagesBound := hpMax
      inputInBounds := by
        dsimp [ByteRegion.inBounds, buildMatrixL3Layout, L3RegionLayout.memBytes]
        unfold matrixL3TotalBytes at hfit
        unfold matrixOutBase at halign
        omega
      outputInBounds := fun i => by
        dsimp [ByteRegion.inBounds, L3RegionLayout.memBytes]
        rw [houtEnd i]
        dsimp [buildMatrixL3Layout]
        have he : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
        have hmul : sliceEnd H W i.val * J ≤ H * J := Nat.mul_le_mul_right J he
        unfold matrixL3TotalBytes at hfit
        omega
      scratchInBounds := fun i => by
        dsimp [ByteRegion.inBounds, L3RegionLayout.memBytes]
        rw [hscrEnd i]
        dsimp [buildMatrixL3Layout]
        have he : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
        unfold matrixL3TotalBytes at hfit
        omega
      inputDisjOutput := fun i addr ⟨hin, ho⟩ => by
        dsimp [ByteRegion.contains, buildMatrixL3Layout, matrixOutBase] at hin ho
        omega
      inputDisjScratch := fun i addr ⟨hin, hs⟩ => by
        dsimp [ByteRegion.contains, buildMatrixL3Layout] at hin hs
        unfold matrixOutBase at halign
        omega
      outDisjScratch := fun i addr ⟨ho, hs⟩ => by
        dsimp [ByteRegion.contains] at ho hs
        rw [houtEnd i] at ho
        dsimp [buildMatrixL3Layout] at hs
        have he : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
        have hmul : sliceEnd H W i.val * J ≤ H * J := Nat.mul_le_mul_right J he
        omega
      peerOutDisjOut := fun i j hij addr ⟨hi, hj⟩ => by
        dsimp [ByteRegion.contains] at hi hj
        rw [houtEnd i] at hi
        rw [houtEnd j] at hj
        dsimp [buildMatrixL3Layout] at hi hj
        have hne : i.val ≠ j.val := fun hval => hij (Fin.ext hval)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : sliceEnd H W i.val ≤ sliceStart H W j.val :=
            sliceEnd_le_sliceStart_of_lt H W hlt
          have hmul : sliceEnd H W i.val * J ≤ sliceStart H W j.val * J :=
            Nat.mul_le_mul_right J hle
          omega
        · have hle : sliceEnd H W j.val ≤ sliceStart H W i.val :=
            sliceEnd_le_sliceStart_of_lt H W hgt
          have hmul : sliceEnd H W j.val * J ≤ sliceStart H W i.val * J :=
            Nat.mul_le_mul_right J hle
          omega
      peerOutDisjScr := fun i j _ addr ⟨ho, hs⟩ => by
        dsimp [ByteRegion.contains] at ho hs
        rw [houtEnd i] at ho
        dsimp [buildMatrixL3Layout] at hs
        have he : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
        have hmul : sliceEnd H W i.val * J ≤ H * J := Nat.mul_le_mul_right J he
        omega
      peerScrDisjScr := fun i j hij addr ⟨hi, hj⟩ => by
        dsimp [ByteRegion.contains] at hi hj
        rw [hscrEnd i] at hi
        rw [hscrEnd j] at hj
        dsimp [buildMatrixL3Layout] at hi hj
        have hne : i.val ≠ j.val := fun hval => hij (Fin.ext hval)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : sliceEnd H W i.val ≤ sliceStart H W j.val :=
            sliceEnd_le_sliceStart_of_lt H W hlt
          omega
        · have hle : sliceEnd H W j.val ≤ sliceStart H W i.val :=
            sliceEnd_le_sliceStart_of_lt H W hgt
          omega }

/-! ## 4. Clean Overflow & Invalid-Parameter Rejection Theorems -/

/-- `mkMatrixL3Layout` rejects zero workers (`W = 0`). -/
theorem mkMatrixL3Layout_rejects_zero_workers (H J pages : Nat) :
    mkMatrixL3Layout H J 0 pages = none := by
  simp [mkMatrixL3Layout]

/-- `mkMatrixL3Layout` rejects zero pages (`pages = 0`). -/
theorem mkMatrixL3Layout_rejects_zero_pages (H J W : Nat) :
    mkMatrixL3Layout H J W 0 = none := by
  simp [mkMatrixL3Layout]

/-- `mkMatrixL3Layout` rejects page counts above `MAX_L3_PAGES` (`1200` pages = 75 MiB). -/
theorem mkMatrixL3Layout_rejects_pages_above_max (H J W pages : Nat)
    (hgt : MAX_L3_PAGES < pages) :
    mkMatrixL3Layout H J W pages = none := by
  unfold mkMatrixL3Layout
  have hnot : ¬ (pages ≤ MAX_L3_PAGES) := by omega
  simp [hnot]

/-- `mkMatrixL3Layout` rejects any dimension `(H, J)` whose exact `Nat` footprint
    exceeds the configured memory ceiling `pages * WASM_PAGE_SIZE`. -/
theorem mkMatrixL3Layout_rejects_mem_overflow (H J W pages : Nat)
    (hovf : pages * WASM_PAGE_SIZE < matrixL3TotalBytes H J) :
    mkMatrixL3Layout H J W pages = none := by
  unfold mkMatrixL3Layout
  have hnot : ¬ (matrixL3TotalBytes H J ≤ pages * WASM_PAGE_SIZE) := by omega
  simp [hnot]

/-- `mkMatrixL3Layout` rejects any dimension `(H, J)` that would wrap or overflow
    32-bit unsigned addressing (`2^32 ≤ matrixL3TotalBytes H J`), regardless of `pages`! -/
theorem mkMatrixL3Layout_rejects_u32_overflow (H J W pages : Nat)
    (hovf : 2 ^ 32 ≤ matrixL3TotalBytes H J) :
    mkMatrixL3Layout H J W pages = none := by
  unfold mkMatrixL3Layout
  by_cases hp : pages ≤ MAX_L3_PAGES
  · have hmax : pages * WASM_PAGE_SIZE ≤ MAX_L3_PAGES * WASM_PAGE_SIZE :=
      Nat.mul_le_mul_right WASM_PAGE_SIZE hp
    have hlt : MAX_L3_PAGES * WASM_PAGE_SIZE < 2 ^ 32 := by
      unfold MAX_L3_PAGES WASM_PAGE_SIZE; decide
    have hnot : ¬ (matrixL3TotalBytes H J ≤ pages * WASM_PAGE_SIZE) := by omega
    simp [hnot]
  · simp [hp]

end CasSeed.Wasm.SharedRegionsMatrix
