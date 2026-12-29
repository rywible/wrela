/-
  WorkloadSpecs: Shared target-independent logical specifications for
  integer SIMD workloads.

  CRITICAL SPEC DISCIPLINE:
  - Pure target-independent mathematical definitions (ZERO `v128`, ZERO Wasm/RV64
    ISA syntax, ZERO memory-layout or worker-count syntax).
  - ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `bv_decide`,
    ZERO `unsafe`, ZERO `partial`, ZERO `implemented_by`, ZERO `Float`.

  Workloads:
  1. `dotProductU16Spec (a b : List Nat) : Nat`
     Exact mathematical dot product `∑ (a[i] * b[i])` over bounded `U16` elements
     (`x < 2^16`), with proved `dotProductU16_fits_u64` guaranteeing zero U64
     overflow for every length `≤ 2^32` (when widening `U16 -> U64` before multiply).
  2. `featureMaskBatchSpec (req : List UInt32) (avail : UInt32) : List UInt8`
     Exact stable ordered batch test `1` if `(req[j] &&& avail) == req[j]` else `0`,
     preserving exact index order for all lengths (0, odd, multiples of 4, and tails),
     paired with `featureMaskMatchCount`.
-/

namespace WrelaTargets.Wasm.SimdWorkloads

/-! ## Workload 1: Bounded `U16` Dot Product -> Exact `U64` Sum -/

/-- Strict upper bound for unsigned 16-bit elements (`2^16 = 65536`). -/
def U16_BOUND : Nat := 2 ^ 16

/-- Maximum unsigned 16-bit element value (`2^16 - 1 = 65535`). -/
def U16_MAX : Nat := 65535

/-- Strict upper bound for unsigned 64-bit exact sums (`2^64`). -/
def U64_BOUND : Nat := 2 ^ 64

/-- Maximum supported dot-product length (`2^32`). -/
def DOT_U16_MAX_LEN : Nat := 2 ^ 32

/-- Predicate asserting every element of a `List Nat` fits in unsigned 16 bits. -/
def IsU16List (xs : List Nat) : Prop :=
  ∀ x ∈ xs, x < U16_BOUND

/-- Exact target-independent mathematical dot product `∑ (a[i] * b[i])`. -/
def dotProductU16Spec (a b : List Nat) : Nat :=
  (a.zipWith (· * ·) b).foldr (· + ·) 0

theorem dotProductU16Spec_nil_left (b : List Nat) :
    dotProductU16Spec [] b = 0 := rfl

theorem dotProductU16Spec_nil_right (a : List Nat) :
    dotProductU16Spec a [] = 0 := by
  cases a <;> rfl

theorem dotProductU16Spec_cons (x y : Nat) (xs ys : List Nat) :
    dotProductU16Spec (x :: xs) (y :: ys) = x * y + dotProductU16Spec xs ys := rfl

theorem dotProductU16Spec_comm (a b : List Nat) :
    dotProductU16Spec a b = dotProductU16Spec b a := by
  induction a generalizing b with
  | nil => simp [dotProductU16Spec_nil_left, dotProductU16Spec_nil_right]
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [dotProductU16Spec_cons, Nat.mul_comm x y, ih ys]

theorem dotProductU16Spec_append {a1 a2 b1 b2 : List Nat} (hlen : a1.length = b1.length) :
    dotProductU16Spec (a1 ++ a2) (b1 ++ b2) =
      dotProductU16Spec a1 b1 + dotProductU16Spec a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => simp [dotProductU16Spec]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, dotProductU16Spec_cons, ih hlen, Nat.add_assoc]

theorem dotProductU16Spec_take_succ (a b : List Nat) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) :
    dotProductU16Spec (a.take (i + 1)) (b.take (i + 1)) =
      dotProductU16Spec (a.take i) (b.take i) + a[i] * b[i] := by
  have hta : a.take (i + 1) = a.take i ++ [a[i]] := List.take_succ_eq_append_getElem ha
  have htb : b.take (i + 1) = b.take i ++ [b[i]] := List.take_succ_eq_append_getElem hb
  have hlen : (a.take i).length = (b.take i).length := by
    simp [List.length_take]; omega
  rw [hta, htb, dotProductU16Spec_append hlen]
  simp [dotProductU16Spec]

theorem dotProductU16Spec_take_add_two (a b : List Nat) (i : Nat)
    (ha : i + 1 < a.length) (hb : i + 1 < b.length) :
    dotProductU16Spec (a.take (i + 2)) (b.take (i + 2)) =
      dotProductU16Spec (a.take i) (b.take i) + a[i] * b[i] + a[i + 1] * b[i + 1] := by
  have h1 := dotProductU16Spec_take_succ a b (i + 1) ha hb
  have h0 := dotProductU16Spec_take_succ a b i (by omega) (by omega)
  rw [h1, h0]

theorem dotProductU16Spec_le_bound (a b : List Nat)
    (ha : IsU16List a) (hb : IsU16List b) :
    dotProductU16Spec a b ≤ min a.length b.length * (U16_MAX * U16_MAX) := by
  induction a generalizing b with
  | nil => simp [dotProductU16Spec]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotProductU16Spec]
    | cons y ys =>
      have hx : x ≤ U16_MAX := by
        have := ha x (List.mem_cons_self ..)
        unfold U16_BOUND U16_MAX at *; omega
      have hy : y ≤ U16_MAX := by
        have := hb y (List.mem_cons_self ..)
        unfold U16_BOUND U16_MAX at *; omega
      have hxs : IsU16List xs := fun z hz => ha z (List.mem_cons_of_mem x hz)
      have hys : IsU16List ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
      have hprod : x * y ≤ U16_MAX * U16_MAX := Nat.mul_le_mul hx hy
      have htail := ih ys hxs hys
      have hmin : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
      simp only [dotProductU16Spec_cons, List.length_cons, hmin, Nat.add_mul, Nat.one_mul]
      omega

/-- Exact no-overflow theorem (`dotProductU16_fits_u64`):
    For ANY `U16`-bounded lists `a` and `b` whose effective length `min a.length b.length ≤ 2^32`,
    their exact mathematical dot product fits strictly within `U64` (`< 2^64`).
    Because `65535 * 65535 * 2^32 = 2^64 - 2^49 + 2^32 < 2^64`, widening each `U16`
    element to `U64` before `i64x2.mul` and accumulating in `U64` NEVER overflows. -/
theorem dotProductU16_fits_u64 (a b : List Nat)
    (ha : IsU16List a) (hb : IsU16List b)
    (hlen : min a.length b.length ≤ DOT_U16_MAX_LEN) :
    dotProductU16Spec a b < U64_BOUND := by
  have hbound := dotProductU16Spec_le_bound a b ha hb
  have hmul : min a.length b.length * (U16_MAX * U16_MAX) ≤
      DOT_U16_MAX_LEN * (U16_MAX * U16_MAX) :=
    Nat.mul_le_mul_right _ hlen
  have hmax : DOT_U16_MAX_LEN * (U16_MAX * U16_MAX) < U64_BOUND := by
    unfold DOT_U16_MAX_LEN U16_MAX U64_BOUND
    decide
  exact Nat.lt_of_le_of_lt (Nat.le_trans hbound hmul) hmax

theorem dotProductU16_take_fits_u64 (a b : List Nat) (k : Nat)
    (ha : IsU16List a) (hb : IsU16List b)
    (hlen : min a.length b.length ≤ DOT_U16_MAX_LEN) :
    dotProductU16Spec (a.take k) (b.take k) < U64_BOUND := by
  apply dotProductU16_fits_u64
  · intro x hx; exact ha x (List.mem_of_mem_take hx)
  · intro y hy; exact hb y (List.mem_of_mem_take hy)
  · simp only [List.length_take]; omega

/-! ## Workload 2: Ordered `U32` Feature-Mask Batch -/

/-- Exact single-element feature-mask match test:
    `1` iff every required bit in `r` is present in `avail`, else `0`. -/
def featureMaskMatch (r avail : UInt32) : UInt8 :=
  if (r &&& avail) == r then 1 else 0

/-- Exact target-independent stable ordered feature-mask batch specification:
    preserves exact catalog index order for ALL lengths (including 0, odd,
    multiples of 4, and arbitrary remainder tails). -/
def featureMaskBatchSpec (req : List UInt32) (avail : UInt32) : List UInt8 :=
  req.map (fun r => featureMaskMatch r avail)

/-- Exact count of matching entries in `featureMaskBatchSpec req avail`. -/
def featureMaskMatchCount (req : List UInt32) (avail : UInt32) : Nat :=
  (featureMaskBatchSpec req avail).foldl (fun acc b => acc + b.toNat) 0

theorem featureMaskMatch_binary (r avail : UInt32) :
    featureMaskMatch r avail = 0 ∨ featureMaskMatch r avail = 1 := by
  unfold featureMaskMatch
  split <;> simp

theorem featureMaskMatch_toNat_le_one (r avail : UInt32) :
    (featureMaskMatch r avail).toNat ≤ 1 := by
  rcases featureMaskMatch_binary r avail with h | h <;> simp [h]

theorem featureMaskBatchSpec_nil (avail : UInt32) :
    featureMaskBatchSpec [] avail = [] := rfl

theorem featureMaskBatchSpec_length (req : List UInt32) (avail : UInt32) :
    (featureMaskBatchSpec req avail).length = req.length := by
  simp [featureMaskBatchSpec]

theorem featureMaskBatchSpec_getElem (req : List UInt32) (avail : UInt32)
    (j : Nat) (hj : j < req.length) :
    (featureMaskBatchSpec req avail)[j]'(by rw [featureMaskBatchSpec_length]; exact hj) =
      featureMaskMatch (req[j]'hj) avail := by
  simp [featureMaskBatchSpec]

theorem featureMaskBatchSpec_append (r1 r2 : List UInt32) (avail : UInt32) :
    featureMaskBatchSpec (r1 ++ r2) avail =
      featureMaskBatchSpec r1 avail ++ featureMaskBatchSpec r2 avail := by
  simp [featureMaskBatchSpec, List.map_append]

private theorem foldl_add_shift (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc + b.toNat) init =
      init + bs.foldl (fun acc b => acc + b.toNat) 0 := by
  induction bs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + b.toNat), ih b.toNat, Nat.add_assoc]

theorem featureMaskMatchCount_nil (avail : UInt32) :
    featureMaskMatchCount [] avail = 0 := rfl

theorem featureMaskMatchCount_cons (r : UInt32) (rs : List UInt32) (avail : UInt32) :
    featureMaskMatchCount (r :: rs) avail =
      (featureMaskMatch r avail).toNat + featureMaskMatchCount rs avail := by
  unfold featureMaskMatchCount featureMaskBatchSpec
  simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift _ _

theorem featureMaskMatchCount_append (r1 r2 : List UInt32) (avail : UInt32) :
    featureMaskMatchCount (r1 ++ r2) avail =
      featureMaskMatchCount r1 avail + featureMaskMatchCount r2 avail := by
  induction r1 with
  | nil => simp [featureMaskMatchCount_nil]
  | cons r rs ih =>
    simp only [List.cons_append, featureMaskMatchCount_cons, ih, Nat.add_assoc]

theorem featureMaskMatchCount_take_succ (req : List UInt32) (avail : UInt32)
    (j : Nat) (hj : j < req.length) :
    featureMaskMatchCount (req.take (j + 1)) avail =
      featureMaskMatchCount (req.take j) avail + (featureMaskMatch (req[j]'hj) avail).toNat := by
  rw [List.take_succ_eq_append_getElem hj, featureMaskMatchCount_append,
      featureMaskMatchCount_cons, featureMaskMatchCount_nil, Nat.add_zero]

theorem featureMaskMatchCount_le_length (req : List UInt32) (avail : UInt32) :
    featureMaskMatchCount req avail ≤ req.length := by
  induction req with
  | nil => simp [featureMaskMatchCount_nil]
  | cons r rs ih =>
    rw [featureMaskMatchCount_cons, List.length_cons]
    have h1 := featureMaskMatch_toNat_le_one r avail
    omega

end WrelaTargets.Wasm.SimdWorkloads
