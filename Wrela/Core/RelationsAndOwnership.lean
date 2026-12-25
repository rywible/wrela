/-
  Wrela.Core.RelationsAndOwnership: Core #2 (Symmetric Bidirectional Relations),
  Core #3 (Graded Ownership & Secrecy + Disjoint Separation Logic `*`), and
  Core #4 (`extern`/`assume` Service Ports, `recover within K steps` Self-Stabilization,
  and `protocol` Multiparty Session Sugar desugared into `MachineSpecDef`).

  Soundness discipline:
  - Total kernel-checked proofs strictly within `{propext, Quot.sound, Classical.choice}`.
  - Pure exact semantics with zero IEEE-754 floating-point values anywhere.
-/
import Wrela.Semantics

namespace Wrela.Core.RelationsAndOwnership

open Wrela.Semantics

/-! ## Core #2: Symmetric Bidirectional Relations (`relate a, b`) -/

/-- Bidirectional relation bundling specification predicate `rel` with forward transform `fwd`
    and inverse transform `inv`. -/
structure BiRel (A B : Type) where
  rel : A → B → Prop
  fwd : A → Option B
  inv : B → Option A

/-- Soundness obligation for a bidirectional relation: `a` and `b` are related iff
    `fwd a = some b` and `inv b = some a`. -/
def RoundTripSound {A B : Type} (br : BiRel A B) : Prop :=
  ∀ (a : A) (b : B), br.rel a b ↔ br.fwd a = some b ∧ br.inv b = some a

namespace BiRel

/-- Symmetric flip of a bidirectional relation (`relate b, a`). -/
def symm {A B : Type} (br : BiRel A B) : BiRel B A :=
  { rel := fun b a => br.rel a b
    fwd := br.inv
    inv := br.fwd }

/-- Sequential composition of two bidirectional relations. -/
def comp {A B C : Type} (r1 : BiRel A B) (r2 : BiRel B C) : BiRel A C :=
  { rel := fun a c => ∃ b, r1.rel a b ∧ r2.rel b c
    fwd := fun a => (r1.fwd a).bind r2.fwd
    inv := fun c => (r2.inv c).bind r1.inv }

theorem roundTrip_symm {A B : Type} {br : BiRel A B} (hs : RoundTripSound br) :
    RoundTripSound br.symm := by
  intro b a
  unfold symm
  rw [hs a b]
  exact ⟨fun ⟨hf, hi⟩ => ⟨hi, hf⟩, fun ⟨hi, hf⟩ => ⟨hf, hi⟩⟩

theorem roundTrip_right_unique {A B : Type} {br : BiRel A B} (hs : RoundTripSound br)
    {a : A} {b1 b2 : B} (h1 : br.rel a b1) (h2 : br.rel a b2) : b1 = b2 := by
  have hf1 := ((hs a b1).mp h1).1
  have hf2 := ((hs a b2).mp h2).1
  rw [hf1] at hf2
  exact Option.some.inj hf2

theorem roundTrip_left_unique {A B : Type} {br : BiRel A B} (hs : RoundTripSound br)
    {a1 a2 : A} {b : B} (h1 : br.rel a1 b) (h2 : br.rel a2 b) : a1 = a2 := by
  have hi1 := ((hs a1 b).mp h1).2
  have hi2 := ((hs a2 b).mp h2).2
  rw [hi1] at hi2
  exact Option.some.inj hi2

/-- Tight partial-bijection consistency: `fwd` and `inv` agree on every defined pair. -/
def TightBiRel {A B : Type} (br : BiRel A B) : Prop :=
  ∀ (a : A) (b : B), br.fwd a = some b ↔ br.inv b = some a

theorem roundTrip_comp {A B C : Type} {r1 : BiRel A B} {r2 : BiRel B C}
    (h1 : RoundTripSound r1) (h2 : RoundTripSound r2)
    (ht2 : TightBiRel r2) :
    RoundTripSound (comp r1 r2) := by
  intro a c
  unfold comp
  constructor
  · rintro ⟨b, h1ab, h2bc⟩
    have ⟨hf1, hi1⟩ := (h1 a b).mp h1ab
    have ⟨hf2, hi2⟩ := (h2 b c).mp h2bc
    simp [hf1, hf2, hi1, hi2]
  · rintro ⟨hf, hi⟩
    cases hf1 : r1.fwd a with
    | none => simp [hf1] at hf
    | some b1 =>
      simp only [hf1, Option.bind_some] at hf
      cases hi2 : r2.inv c with
      | none => simp [hi2] at hi
      | some b2 =>
        simp only [hi2, Option.bind_some] at hi
        have hi2_b1 : r2.inv c = some b1 := (ht2 b1 c).mp hf
        rw [hi2] at hi2_b1
        have hbEq : b2 = b1 := Option.some.inj hi2_b1
        subst hbEq
        exact ⟨b2, (h1 a b2).mpr ⟨hf1, hi⟩, (h2 b2 c).mpr ⟨hf, hi2⟩⟩

end BiRel

/-! ### Concrete Reversible Run-Length Codec (RLE) -/

/-- Canonical RLE invariant: every run has count `≥ 1` and adjacent runs have distinct bytes. -/
def canonicalRLE : List (Nat × UInt8) → Bool
  | [] => true
  | [(n, _)] => decide (1 ≤ n)
  | (n1, b1) :: (n2, b2) :: rest =>
    decide (1 ≤ n1) && (b1 != b2) && canonicalRLE ((n2, b2) :: rest)

/-- Prepend a single byte onto an existing RLE list, merging into the head run if bytes match. -/
def rleCons (b : UInt8) : List (Nat × UInt8) → List (Nat × UInt8)
  | [] => [(1, b)]
  | (n, c) :: rest =>
    if b == c then (n + 1, c) :: rest else (1, b) :: (n, c) :: rest

/-- Forward run-length encoder `List UInt8 → List (Nat × UInt8)`. -/
def rleEncode : List UInt8 → List (Nat × UInt8)
  | []      => []
  | b :: bs => rleCons b (rleEncode bs)

/-- Raw run-length expander `List (Nat × UInt8) → List UInt8`. -/
def rleExpand : List (Nat × UInt8) → List UInt8
  | []             => []
  | (n, b) :: rest => List.replicate n b ++ rleExpand rest

/-- Checked inverse run-length decoder: accepts only canonical RLE sequences. -/
def rleDecode (runs : List (Nat × UInt8)) : Option (List UInt8) :=
  if canonicalRLE runs then some (rleExpand runs) else none

private theorem rleExpand_rleCons (b : UInt8) (runs : List (Nat × UInt8)) :
    rleExpand (rleCons b runs) = b :: rleExpand runs := by
  cases runs with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨n, c⟩
    unfold rleCons
    by_cases hbc : b == c
    · have heq : b = c := beq_iff_eq.mp hbc
      subst heq
      simp [rleExpand, List.replicate_succ]
    · simp [hbc, rleExpand]

theorem rleExpand_rleEncode (bs : List UInt8) : rleExpand (rleEncode bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold rleEncode
    rw [rleExpand_rleCons, ih]

private theorem canonicalRLE_rleCons (b : UInt8) (runs : List (Nat × UInt8))
    (hc : canonicalRLE runs = true) :
    canonicalRLE (rleCons b runs) = true := by
  match runs with
  | [] => rfl
  | [(n, c)] =>
    unfold rleCons
    by_cases hbc : b == c
    · simp only [hbc, ↓reduceIte, canonicalRLE, decide_eq_true_eq]
      omega
    · have hne : (b != c) = true := by simp [bne, hbc]
      simp only [hbc, Bool.false_eq_true, ↓reduceIte, canonicalRLE] at hc ⊢
      simp [hne, hc]
  | (n1, c1) :: (n2, c2) :: rest =>
    unfold rleCons
    by_cases hbc : b == c1
    · simp only [hbc, ↓reduceIte, canonicalRLE, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
      exact ⟨⟨by omega, hc.1.2⟩, hc.2⟩
    · have hne : (b != c1) = true := by simp [bne, hbc]
      simp only [hbc, Bool.false_eq_true, ↓reduceIte, canonicalRLE, Bool.and_eq_true] at hc ⊢
      refine ⟨⟨by decide, hne⟩, ?_⟩
      simp [hc]

theorem canonicalRLE_rleEncode (bs : List UInt8) : canonicalRLE (rleEncode bs) = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold rleEncode
    exact canonicalRLE_rleCons b (rleEncode rest) ih

private theorem rleEncode_replicate_append_nil (n : Nat) (hn : 1 ≤ n) (b : UInt8) :
    rleEncode (List.replicate n b) = [(n, b)] := by
  match n with
  | 0 => omega
  | 1 => rfl
  | k + 2 =>
    have ih := rleEncode_replicate_append_nil (k + 1) (by omega) b
    rw [List.replicate_succ]
    unfold rleEncode
    rw [ih]
    simp [rleCons]

private theorem rleEncode_replicate_append_cons (n : Nat) (hn : 1 ≤ n) (b c : UInt8) (m : Nat)
    (rest : List (Nat × UInt8)) (xs : List UInt8)
    (hne : b ≠ c) (hxs : rleEncode xs = (m, c) :: rest) :
    rleEncode (List.replicate n b ++ xs) = (n, b) :: (m, c) :: rest := by
  match n with
  | 0 => omega
  | 1 =>
    simp only [List.replicate_one, List.singleton_append, rleEncode, hxs, rleCons]
    have hbeq : (b == c) = false := beq_false_of_ne hne
    simp [hbeq]
  | k + 2 =>
    have ih := rleEncode_replicate_append_cons (k + 1) (by omega) b c m rest xs hne hxs
    rw [List.replicate_succ, List.cons_append]
    unfold rleEncode
    rw [ih]
    simp [rleCons]

theorem rleEncode_rleExpand (runs : List (Nat × UInt8)) (hc : canonicalRLE runs = true) :
    rleEncode (rleExpand runs) = runs := by
  match runs with
  | [] => rfl
  | [(n, b)] =>
    simp only [canonicalRLE, decide_eq_true_eq] at hc
    simp only [rleExpand, List.append_nil]
    exact rleEncode_replicate_append_nil n hc b
  | (n1, b1) :: (n2, b2) :: rest =>
    simp only [canonicalRLE, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hih := rleEncode_rleExpand ((n2, b2) :: rest) hc.2
    have hne : b1 ≠ b2 := by
      have hbn := hc.1.2
      simp only [bne_iff_ne] at hbn
      exact hbn
    simp only [rleExpand]
    exact rleEncode_replicate_append_cons n1 hc.1.1 b1 b2 n2 rest
      (List.replicate n2 b2 ++ rleExpand rest) hne hih

/-- Concrete reversible run-length codec packaged as a `BiRel`. -/
def rleBiRel : BiRel (List UInt8) (List (Nat × UInt8)) :=
  { rel := fun bs runs => canonicalRLE runs = true ∧ rleExpand runs = bs
    fwd := fun bs => some (rleEncode bs)
    inv := rleDecode }

/-- Proved `RoundTripSound` theorem for the concrete reversible RLE codec! -/
theorem rleBiRel_roundTripSound : RoundTripSound rleBiRel := by
  intro bs runs
  unfold rleBiRel rleDecode
  dsimp only
  constructor
  · rintro ⟨hcan, hexp⟩
    rw [← hexp, rleEncode_rleExpand runs hcan]
    simp [hcan]
  · rintro ⟨hfwd, hinv⟩
    have hruns : rleEncode bs = runs := Option.some.inj hfwd
    subst hruns
    exact ⟨canonicalRLE_rleEncode bs, rleExpand_rleEncode bs⟩

/-! ### Concrete Reversible Length-Prefixed Frame Codec -/

/-- Valid frame-list predicate: every frame fits in a 1-byte length prefix (`< 256`). -/
def validFrames (frames : List (List UInt8)) : Bool :=
  frames.all (fun f => decide (f.length < 256))

/-- Raw length-prefixed serializer for frame lists. -/
def lenPrefixSerialize : List (List UInt8) → List UInt8
  | [] => []
  | f :: fs => UInt8.ofNat f.length :: f ++ lenPrefixSerialize fs

/-- Checked forward length-prefixed encoder. -/
def lenPrefixEncode (frames : List (List UInt8)) : Option (List UInt8) :=
  if validFrames frames then some (lenPrefixSerialize frames) else none

/-- Fuel-bounded length-prefixed decoder. -/
def lenPrefixDecodeAux : Nat → List UInt8 → Option (List (List UInt8))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, lenB :: rest =>
    let n := lenB.toNat
    if rest.length < n then
      none
    else
      match lenPrefixDecodeAux fuel (rest.drop n) with
      | none => none
      | some fs => some (rest.take n :: fs)

/-- Inverse length-prefixed decoder. -/
def lenPrefixDecode (bs : List UInt8) : Option (List (List UInt8)) :=
  lenPrefixDecodeAux bs.length bs

private theorem lenPrefixDecodeAux_serialize (frames : List (List UInt8))
    (hv : validFrames frames = true) (fuel : Nat)
    (hfuel : (lenPrefixSerialize frames).length ≤ fuel) :
    lenPrefixDecodeAux fuel (lenPrefixSerialize frames) = some frames := by
  induction frames generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons f fs ih =>
    simp only [validFrames, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ⟨hfLt, hfsValid⟩ := hv
    unfold lenPrefixSerialize at hfuel ⊢
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      have hlenToNat : (UInt8.ofNat f.length).toNat = f.length := by
        rw [UInt8.toNat_ofNat']
        exact Nat.mod_eq_of_lt hfLt
      simp only [lenPrefixDecodeAux, List.cons_append]
      rw [hlenToNat]
      have hnotlt : ¬ (f ++ lenPrefixSerialize fs).length < f.length := by
        simp [List.length_append]
      simp only [hnotlt, ↓reduceIte]
      have hdrop : (f ++ lenPrefixSerialize fs).drop f.length = lenPrefixSerialize fs := by
        rw [List.drop_append]
        simp
      have htake : (f ++ lenPrefixSerialize fs).take f.length = f := by
        rw [List.take_append]
        simp
      rw [hdrop, htake]
      have hk : (lenPrefixSerialize fs).length ≤ k := by
        simp only [List.length_cons, List.length_append] at hfuel
        omega
      rw [ih hfsValid k hk]

private theorem lenPrefixDecodeAux_sound (fuel : Nat) (bs : List UInt8)
    (frames : List (List UInt8))
    (hdec : lenPrefixDecodeAux fuel bs = some frames) :
    validFrames frames = true ∧ lenPrefixSerialize frames = bs := by
  induction fuel generalizing bs frames with
  | zero =>
    cases bs with
    | nil =>
      simp only [lenPrefixDecodeAux, Option.some.injEq] at hdec
      subst hdec
      exact ⟨rfl, rfl⟩
    | cons _ _ => cases hdec
  | succ k ih =>
    cases bs with
    | nil =>
      simp only [lenPrefixDecodeAux, Option.some.injEq] at hdec
      subst hdec
      exact ⟨rfl, rfl⟩
    | cons lenB rest =>
      unfold lenPrefixDecodeAux at hdec
      dsimp only at hdec
      by_cases hlt : rest.length < lenB.toNat
      · simp [hlt] at hdec
      · simp only [hlt, ↓reduceIte] at hdec
        cases hd : lenPrefixDecodeAux k (rest.drop lenB.toNat) with
        | none => simp [hd] at hdec
        | some fs =>
          simp only [hd, Option.some.injEq] at hdec
          subst hdec
          have ⟨hfsV, hfsSer⟩ := ih (rest.drop lenB.toNat) fs hd
          have htakeLen : (rest.take lenB.toNat).length = lenB.toNat := by
            rw [List.length_take]
            omega
          have hlt256 : (rest.take lenB.toNat).length < 256 := by
            rw [htakeLen]; exact lenB.toNat_lt
          have hbyteEq : UInt8.ofNat (rest.take lenB.toNat).length = lenB := by
            rw [htakeLen]
            apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            simp
          constructor
          · unfold validFrames at hfsV ⊢
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hlt256, hfsV⟩
          · unfold lenPrefixSerialize
            rw [hbyteEq, hfsSer, List.cons_append, List.take_append_drop]

/-- Concrete reversible length-prefixed framing codec packaged as a `BiRel`. -/
def lenPrefixBiRel : BiRel (List (List UInt8)) (List UInt8) :=
  { rel := fun frames bs => validFrames frames = true ∧ lenPrefixSerialize frames = bs
    fwd := lenPrefixEncode
    inv := lenPrefixDecode }

/-- Proved `RoundTripSound` theorem for the concrete length-prefixed frame codec! -/
theorem lenPrefixBiRel_roundTripSound : RoundTripSound lenPrefixBiRel := by
  intro frames bs
  unfold lenPrefixBiRel lenPrefixEncode lenPrefixDecode
  dsimp only
  constructor
  · rintro ⟨hv, hser⟩
    subst hser
    refine ⟨by simp [hv], lenPrefixDecodeAux_serialize frames hv _ (Nat.le_refl _)⟩
  · rintro ⟨hfwd, hinv⟩
    by_cases hv : validFrames frames = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hfwd
      exact ⟨hv, hfwd⟩
    · simp [hv] at hfwd

/-! ## Core #3: Graded Ownership & Secrecy (`linear`, `secret`, Disjoint `*`) -/

/-- Unified Quantitative Type Theory (QTT) usage semiring: `0 | 1 | ω`. -/
inductive Qty where
  | zero
  | one
  | omega
  deriving DecidableEq, BEq, Repr

namespace Qty

def add : Qty → Qty → Qty
  | .zero,  q      => q
  | q,      .zero  => q
  | .one,   .one   => .omega
  | .omega, _      => .omega
  | _,      .omega => .omega

def mul : Qty → Qty → Qty
  | .zero,  _      => .zero
  | _,      .zero  => .zero
  | .one,   q      => q
  | q,      .one   => q
  | .omega, .omega => .omega

instance : Add Qty := ⟨Qty.add⟩
instance : Mul Qty := ⟨Qty.mul⟩

/-- Sub-usaging relation: `actual` usage is admissible under declared capability `allowed`
    iff `actual = allowed` or `allowed = ω`. Thus `Qty.one` forbids both `Qty.zero` (leak)
    and `Qty.omega` (double-use). -/
def subuse (actual allowed : Qty) : Prop :=
  actual = allowed ∨ allowed = .omega

theorem add_comm (a b : Qty) : a + b = b + a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : Qty) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem zero_add (a : Qty) : .zero + a = a := by
  cases a <;> rfl

theorem add_zero (a : Qty) : a + .zero = a := by
  cases a <;> rfl

theorem mul_comm (a b : Qty) : a * b = b * a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Qty) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem one_mul (a : Qty) : .one * a = a := by
  cases a <;> rfl

theorem mul_one (a : Qty) : a * .one = a := by
  cases a <;> rfl

theorem zero_mul (a : Qty) : .zero * a = .zero := by
  cases a <;> rfl

theorem mul_zero (a : Qty) : a * .zero = .zero := by
  cases a <;> rfl

theorem left_distrib (a b c : Qty) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : Qty) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem subuse_refl (q : Qty) : subuse q q := Or.inl rfl

theorem subuse_trans {a b c : Qty} (h1 : subuse a b) (h2 : subuse b c) : subuse a c := by
  cases h1 with
  | inl hab => subst hab; exact h2
  | inr hb =>
    subst hb
    cases h2 with
    | inl hbc => subst hbc; exact Or.inr rfl
    | inr hc => exact Or.inr hc

end Qty

/-- Confidentiality / secrecy security lattice `pub ≤ sec`. -/
inductive SecGrade where
  | pub
  | sec
  deriving DecidableEq, BEq, Repr

namespace SecGrade

def le : SecGrade → SecGrade → Prop
  | .pub, _    => True
  | .sec, .sec => True
  | .sec, .pub => False

def join : SecGrade → SecGrade → SecGrade
  | .pub, s    => s
  | .sec, _    => .sec

def meet : SecGrade → SecGrade → SecGrade
  | .pub, _    => .pub
  | .sec, s    => s

theorem le_refl (s : SecGrade) : le s s := by cases s <;> trivial

theorem le_trans {a b c : SecGrade} (h1 : le a b) (h2 : le b c) : le a c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim h1 | exact False.elim h2

theorem le_antisymm {a b : SecGrade} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim h1 | exact False.elim h2

theorem le_join_left (a b : SecGrade) : le a (join a b) := by cases a <;> cases b <;> trivial
theorem le_join_right (a b : SecGrade) : le b (join a b) := by cases a <;> cases b <;> trivial
theorem join_le {a b c : SecGrade} (ha : le a c) (hb : le b c) : le (join a b) c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim ha | exact False.elim hb

theorem meet_le_left (a b : SecGrade) : le (meet a b) a := by cases a <;> cases b <;> trivial
theorem meet_le_right (a b : SecGrade) : le (meet a b) b := by cases a <;> cases b <;> trivial
theorem le_meet {a b c : SecGrade} (ha : le c a) (hb : le c b) : le c (meet a b) := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim ha | exact False.elim hb

theorem sec_not_le_pub : ¬ le .sec .pub := fun h => h

end SecGrade

/-- Core base types in graded contexts. -/
inductive WBaseType where
  | u64
  | i64
  | bytes
  | rat
  | handle
  deriving DecidableEq, BEq, Repr

/-- Unified graded modal type pairing base type, usage quantity, and secrecy grade. -/
structure GradedType where
  base : WBaseType
  qty  : Qty
  sec  : SecGrade
  deriving DecidableEq, BEq, Repr

/-- Count occurrences of resource `id` in a consumption trace within the `Qty` semiring. -/
def countUsageQty (id : Nat) : List Nat → Qty
  | []      => .zero
  | x :: xs => (if x == id then Qty.one else Qty.zero) + countUsageQty id xs

private theorem countUsageQty_eq_zero_of_not_mem (id : Nat) (uses : List Nat)
    (h : id ∉ uses) : countUsageQty id uses = .zero := by
  induction uses with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ id := fun heq => h (heq ▸ List.Mem.head xs)
    have hnot : id ∉ xs := fun hmem => h (List.Mem.tail x hmem)
    unfold countUsageQty
    have hbeq : (x == id) = false := beq_false_of_ne hne
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih hnot]
    rfl

private theorem countUsageQty_ne_zero_of_mem (id : Nat) (uses : List Nat)
    (h : id ∈ uses) : countUsageQty id uses ≠ .zero := by
  induction uses with
  | nil => cases h
  | cons x xs ih =>
    unfold countUsageQty
    by_cases hxeq : x = id
    · subst hxeq
      simp only [beq_self_eq_true, ↓reduceIte]
      cases countUsageQty x xs <;> decide
    · have hbeq : (x == id) = false := beq_false_of_ne hxeq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Qty.zero_add]
      cases h with
      | head _ => exact absurd rfl hxeq
      | tail _ hmem => exact ih hmem

private theorem countUsageQty_omega_of_count_ge_two (id : Nat) (uses : List Nat)
    (h : 2 ≤ uses.count id) : countUsageQty id uses = .omega := by
  induction uses with
  | nil => simp at h
  | cons x xs ih =>
    unfold countUsageQty
    by_cases hxeq : x = id
    · subst hxeq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [List.count_cons_self] at h
      have hpos : 1 ≤ xs.count x := by omega
      have hmem : x ∈ xs := List.count_pos_iff.mp (by omega)
      have hnz := countUsageQty_ne_zero_of_mem x xs hmem
      cases hq : countUsageQty x xs with
      | zero => exact absurd hq hnz
      | one => rfl
      | omega => rfl
    · have hbeq : (x == id) = false := beq_false_of_ne hxeq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Qty.zero_add]
      have hcount : (x :: xs).count id = xs.count id := by
        rw [List.count_cons]
        have hbeq' : (x == id) = false := beq_false_of_ne hxeq
        simp [hbeq']
      rw [hcount] at h
      exact ih h

/-- Linear resource context & consumption judgment:
    1. Every consumed resource ID is declared in `ctx` with secrecy `ty.sec ≤ outSec`.
    2. Every declared resource entry `(id, ty) ∈ ctx` satisfies `Qty.subuse (countUsageQty id uses) ty.qty`. -/
def LinearUsageOk (ctx : List (Nat × GradedType)) (uses : List Nat)
    (outSec : SecGrade := .sec) : Prop :=
  (∀ id ∈ uses, ∃ ty, (id, ty) ∈ ctx ∧ SecGrade.le ty.sec outSec) ∧
  (∀ entry ∈ ctx, Qty.subuse (countUsageQty entry.1 uses) entry.2.qty)

/-- Adversarial linear double-use rejection: consuming a `Qty.one` resource twice (or more)
    violates `LinearUsageOk`! -/
theorem linear_double_use_rejected (ctx : List (Nat × GradedType)) (id : Nat)
    (ty : GradedType) (uses : List Nat) (outSec : SecGrade)
    (hmem : (id, ty) ∈ ctx) (hlin : ty.qty = .one) (hdup : 2 ≤ uses.count id) :
    ¬ LinearUsageOk ctx uses outSec := by
  intro ⟨_, hqty⟩
  have hsub := hqty (id, ty) hmem
  dsimp only at hsub
  rw [hlin, countUsageQty_omega_of_count_ge_two id uses hdup] at hsub
  rcases hsub with h | h <;> cases h

/-- Adversarial linear leak rejection: dropping a `Qty.one` resource unused (`id ∉ uses`)
    violates `LinearUsageOk`! -/
theorem linear_leak_rejected (ctx : List (Nat × GradedType)) (id : Nat)
    (ty : GradedType) (uses : List Nat) (outSec : SecGrade)
    (hmem : (id, ty) ∈ ctx) (hlin : ty.qty = .one) (hunused : id ∉ uses) :
    ¬ LinearUsageOk ctx uses outSec := by
  intro ⟨_, hqty⟩
  have hsub := hqty (id, ty) hmem
  dsimp only at hsub
  rw [hlin, countUsageQty_eq_zero_of_not_mem id uses hunused] at hsub
  rcases hsub with h | h <;> cases h

/-- Valid linear single-use theorem: consuming a `Qty.one` resource exactly once satisfies
    `LinearUsageOk` whenever its secrecy grade flows into `outSec`. -/
theorem linear_single_use_ok (id : Nat) (b : WBaseType) (s outSec : SecGrade)
    (hsec : SecGrade.le s outSec) :
    LinearUsageOk [(id, { base := b, qty := .one, sec := s })] [id] outSec := by
  constructor
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨{ base := b, qty := .one, sec := s }, List.Mem.head _, hsec⟩
  · intro entry hentry
    simp only [List.mem_singleton] at hentry
    subst hentry
    simp [countUsageQty, Qty.subuse]
    rfl

/-- Confidentiality non-interference guard: a `SecGrade.sec` resource cannot flow into a
    `SecGrade.pub` context when its context binding is unique. -/
theorem secret_to_public_flow_rejected (id : Nat) (b : WBaseType) (q : Qty) (uses : List Nat)
    (hused : id ∈ uses) :
    ¬ LinearUsageOk [(id, { base := b, qty := q, sec := .sec })] uses .pub := by
  intro ⟨hflow, _⟩
  obtain ⟨ty, hmem, hle⟩ := hflow id hused
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  rw [hmem.2] at hle
  exact SecGrade.sec_not_le_pub hle

/-! ### Disjoint Separation Logic (`SepStar` over `disjointMap`) -/

/-- Partial memory heap mapping addresses to `U64` words. -/
abbrev Heap := Nat → Option U64

/-- Empty heap. -/
def emptyHeap : Heap := fun _ => none

/-- Singleton heap cell `addr ↦ val`. -/
def singletonHeap (addr : Nat) (val : U64) : Heap :=
  fun a => if a = addr then some val else none

/-- Disjointness of two memory regions: no address is allocated in both heaps. -/
def disjointMap (h1 h2 : Heap) : Prop :=
  ∀ addr : Nat, h1 addr = none ∨ h2 addr = none

/-- Disjoint heap union (left-biased when non-disjoint, commutative when disjoint). -/
def unionMap (h1 h2 : Heap) : Heap :=
  fun addr => match h1 addr with
  | some v => some v
  | none   => h2 addr

theorem disjointMap_symm {h1 h2 : Heap} (hd : disjointMap h1 h2) : disjointMap h2 h1 :=
  fun addr => (hd addr).symm

theorem disjointMap_empty_left (h : Heap) : disjointMap emptyHeap h :=
  fun _ => Or.inl rfl

theorem disjointMap_empty_right (h : Heap) : disjointMap h emptyHeap :=
  fun _ => Or.inr rfl

theorem unionMap_empty_left (h : Heap) : unionMap emptyHeap h = h := rfl

theorem unionMap_empty_right (h : Heap) : unionMap h emptyHeap = h := by
  funext addr
  unfold unionMap emptyHeap
  cases h addr <;> rfl

theorem unionMap_comm {h1 h2 : Heap} (hd : disjointMap h1 h2) :
    unionMap h1 h2 = unionMap h2 h1 := by
  funext addr
  unfold unionMap
  rcases hd addr with h1n | h2n
  · rw [h1n]; cases h2 addr <;> rfl
  · rw [h2n]; cases h1 addr <;> rfl

theorem unionMap_assoc (h1 h2 h3 : Heap) :
    unionMap (unionMap h1 h2) h3 = unionMap h1 (unionMap h2 h3) := by
  funext addr
  unfold unionMap
  cases h1 addr <;> rfl

theorem disjointMap_union_left {h1 h2 h3 : Heap} :
    disjointMap (unionMap h1 h2) h3 ↔ disjointMap h1 h3 ∧ disjointMap h2 h3 := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rcases h a with hu | h3n
      · unfold unionMap at hu
        cases h1a : h1 a with
        | none => exact Or.inl rfl
        | some v => rw [h1a] at hu; cases hu
      · exact Or.inr h3n
    · rcases h a with hu | h3n
      · unfold unionMap at hu
        cases h1a : h1 a with
        | none => rw [h1a] at hu; exact Or.inl hu
        | some v => rw [h1a] at hu; cases hu
      · exact Or.inr h3n
  · rintro ⟨h13, h23⟩ a
    rcases h13 a with h1n | h3n
    · rcases h23 a with h2n | h3n'
      · left; unfold unionMap; rw [h1n, h2n]
      · exact Or.inr h3n'
    · exact Or.inr h3n

theorem disjointMap_union_right {h1 h2 h3 : Heap} :
    disjointMap h1 (unionMap h2 h3) ↔ disjointMap h1 h2 ∧ disjointMap h1 h3 := by
  constructor
  · intro h
    have ⟨h21, h31⟩ := disjointMap_union_left.mp (disjointMap_symm h)
    exact ⟨disjointMap_symm h21, disjointMap_symm h31⟩
  · rintro ⟨h12, h13⟩
    exact disjointMap_symm (disjointMap_union_left.mpr ⟨disjointMap_symm h12, disjointMap_symm h13⟩)

/-- Heap predicate (assertion in separation logic). -/
abbrev HeapPred := Heap → Prop

/-- Empty-heap assertion `emp`. -/
def SepEmp : HeapPred := fun h => h = emptyHeap

/-- Points-to singleton assertion `addr ↦ val`. -/
def PointsTo (addr : Nat) (val : U64) : HeapPred := fun h => h = singletonHeap addr val

/-- Separating conjunction `P * Q`: heap splits into disjoint sub-heaps satisfying `P` and `Q`. -/
def SepStar (P Q : HeapPred) : HeapPred :=
  fun h => ∃ h1 h2 : Heap, disjointMap h1 h2 ∧ h = unionMap h1 h2 ∧ P h1 ∧ Q h2

/-- Commutativity of separating conjunction `P * Q ↔ Q * P`. -/
theorem sepStar_comm (P Q : HeapPred) (h : Heap) :
    SepStar P Q h ↔ SepStar Q P h := by
  constructor
  · rintro ⟨h1, h2, hd, heq, hp, hq⟩
    exact ⟨h2, h1, disjointMap_symm hd, heq.trans (unionMap_comm hd), hq, hp⟩
  · rintro ⟨h2, h1, hd, heq, hq, hp⟩
    exact ⟨h1, h2, disjointMap_symm hd, heq.trans (unionMap_comm hd), hp, hq⟩

/-- Associativity of separating conjunction `(P * Q) * R ↔ P * (Q * R)`. -/
theorem sepStar_assoc (P Q R : HeapPred) (h : Heap) :
    SepStar (SepStar P Q) R h ↔ SepStar P (SepStar Q R) h := by
  constructor
  · rintro ⟨h12, h3, hd12_3, heq, ⟨h1, h2, hd12, heq12, hp, hq⟩, hr⟩
    subst heq12
    have ⟨hd13, hd23⟩ := disjointMap_union_left.mp hd12_3
    have hd1_23 : disjointMap h1 (unionMap h2 h3) := disjointMap_union_right.mpr ⟨hd12, hd13⟩
    exact ⟨h1, unionMap h2 h3, hd1_23, heq.trans (unionMap_assoc h1 h2 h3), hp,
      ⟨h2, h3, hd23, rfl, hq, hr⟩⟩
  · rintro ⟨h1, h23, hd1_23, heq, hp, ⟨h2, h3, hd23, heq23, hq, hr⟩⟩
    subst heq23
    have ⟨hd12, hd13⟩ := disjointMap_union_right.mp hd1_23
    have hd12_3 : disjointMap (unionMap h1 h2) h3 := disjointMap_union_left.mpr ⟨hd13, hd23⟩
    exact ⟨unionMap h1 h2, h3, hd12_3, heq.trans (unionMap_assoc h1 h2 h3).symm,
      ⟨h1, h2, hd12, rfl, hp, hq⟩, hr⟩

theorem sepStar_emp_left (P : HeapPred) (h : Heap) : SepStar SepEmp P h ↔ P h := by
  constructor
  · rintro ⟨h1, h2, _, heq, h1e, hp⟩
    rw [h1e] at heq
    rw [heq, unionMap_empty_left]
    exact hp
  · intro hp
    exact ⟨emptyHeap, h, disjointMap_empty_left h, (unionMap_empty_left h).symm, rfl, hp⟩

theorem sepStar_emp_right (P : HeapPred) (h : Heap) : SepStar P SepEmp h ↔ P h :=
  (sepStar_comm P SepEmp h).trans (sepStar_emp_left P h)

/-- Hoare triple `{P} cmd {Q}` over partial heaps. -/
def HoareTriple (P : HeapPred) (cmd : Heap → Heap → Prop) (Q : HeapPred) : Prop :=
  ∀ h h', P h → cmd h h' → Q h'

/-- Footprint locality condition: when `P h1` holds and `h2` is disjoint from `h1`,
    executing `cmd` on `h1 ⊎ h2` only mutates `h1` and preserves `h2` untouched. -/
def FrameLocal (P : HeapPred) (cmd : Heap → Heap → Prop) : Prop :=
  ∀ h1 h2 h', P h1 → disjointMap h1 h2 → cmd (unionMap h1 h2) h' →
    ∃ h1', cmd h1 h1' ∧ disjointMap h1' h2 ∧ h' = unionMap h1' h2

/-- Separation Logic Frame Rule: any local Hoare triple `{P} cmd {Q}` lifts to
    `{P * R} cmd {Q * R}` for any arbitrary disjoint frame assertion `R`! -/
theorem sep_frame_rule {P Q R : HeapPred} {cmd : Heap → Heap → Prop}
    (hlocal : FrameLocal P cmd) (hhoare : HoareTriple P cmd Q) :
    HoareTriple (SepStar P R) cmd (SepStar Q R) := by
  intro h h' ⟨h1, h2, hd, heq, hp, hr⟩ hcmd
  rw [heq] at hcmd
  obtain ⟨h1', hcmd1, hd', heq'⟩ := hlocal h1 h2 h' hp hd hcmd
  exact ⟨h1', h2, hd', heq', hhoare h1 h1' hp hcmd1, hr⟩

/-- Concrete heap mutation command writing `val` to an already-allocated address `addr`. -/
def writeCellCmd (addr : Nat) (val : U64) : Heap → Heap → Prop :=
  fun h h' => (∃ old, h addr = some old) ∧ h' = (fun a => if a = addr then some val else h a)

theorem writeCellCmd_local (addr : Nat) (v0 val : U64) :
    FrameLocal (PointsTo addr v0) (writeCellCmd addr val) := by
  intro h1 h2 h' hp hd ⟨_, hupd⟩
  subst hp
  refine ⟨singletonHeap addr val, ⟨⟨v0, by simp [singletonHeap]⟩, ?_⟩, ?_, ?_⟩
  · funext a
    unfold singletonHeap
    split <;> rfl
  · intro a
    rcases hd a with h1n | h2n
    · left
      unfold singletonHeap at h1n ⊢
      by_cases ha : a = addr
      · simp [ha] at h1n
      · simp [ha]
    · exact Or.inr h2n
  · funext a
    rw [hupd]
    unfold unionMap singletonHeap
    by_cases ha : a = addr
    · simp [ha]
    · simp [ha]

theorem writeCellCmd_hoare (addr : Nat) (v0 val : U64) :
    HoareTriple (PointsTo addr v0) (writeCellCmd addr val) (PointsTo addr val) := by
  intro h h' hp ⟨_, hupd⟩
  subst hp
  unfold PointsTo
  funext a
  rw [hupd]
  unfold singletonHeap
  by_cases ha : a = addr <;> simp [ha]

/-- End-to-end instantiation of the frame rule on a single heap write preserving disjoint frame `R`. -/
theorem writeCell_frame_safe (addr : Nat) (v0 val : U64) (R : HeapPred) :
    HoareTriple (SepStar (PointsTo addr v0) R) (writeCellCmd addr val) (SepStar (PointsTo addr val) R) :=
  sep_frame_rule (writeCellCmd_local addr v0 val) (writeCellCmd_hoare addr v0 val)

/-! ## Core #4: `extern`/`assume` Service Ports, Self-Stabilization, & `protocol` Sugar -/

/-- Explicit Controlled-English evidence badges matching `docs/V3_PLUS_ROADMAP.md`. -/
inductive EvidenceBadge where
  | proved   -- `[PROVED]`
  | assumed  -- `[ASSUMED]`
  | critic   -- `[CRITIC]`
  deriving DecidableEq, BEq, Repr

/-- External service port contract (`extern` / `assume`) marked `[ASSUMED]`. -/
structure ExternContract (Msg : Type) where
  serviceName  : String
  badge        : EvidenceBadge := .assumed
  atLeastOnce  : Bool
  atMostOnce   : Bool
  mayDuplicate : Bool
  mayTimeout   : Bool
  assumePred   : List Msg → Prop

/-- Predicate asserting an `ExternContract` carries the mandatory `[ASSUMED]` audit badge. -/
def ExternContract.isAssumed {Msg : Type} (c : ExternContract Msg) : Prop :=
  c.badge = .assumed

/-! ### Idempotent Commit-Before-ACK RabbitMQ + Postgres Worker Safety -/

/-- Inbound queue message delivered by RabbitMQ. -/
structure WorkerMsg where
  msgId   : U64
  payload : U64
  deriving DecidableEq, BEq, Repr

/-- Adversarial delivery/failure events permitted under the `[ASSUMED]` RabbitMQ/Postgres contracts. -/
inductive DeliveryEvent where
  | deliver       (msg : WorkerMsg) -- fresh delivery
  | duplicate     (msg : WorkerMsg) -- at-least-once redelivery
  | commitTimeout (msg : WorkerMsg) -- ambiguous commit timeout (DB commits, ACK lost)
  deriving DecidableEq, BEq, Repr

/-- Chronological external side effects emitted by the worker. -/
inductive WorkerEffect where
  | pgCommit (msgId : U64) (payload : U64)
  | rmqAck   (msgId : U64)
  deriving DecidableEq, BEq, Repr

/-- `[ASSUMED]` RabbitMQ at-least-once / duplicate / timeout delivery contract. -/
def rmqExternContract : ExternContract DeliveryEvent :=
  { serviceName  := "RabbitMQ"
    badge        := .assumed
    atLeastOnce  := true
    atMostOnce   := false
    mayDuplicate := true
    mayTimeout   := true
    assumePred   := fun _ => True } -- allows arbitrary duplicates & timeouts!

theorem rmqExternContract_assumed : rmqExternContract.isAssumed := rfl

/-- Durable worker state: Postgres deduplication set, committed DB rows, and ordered effect trace. -/
structure RmqPgState where
  processedIds : List U64
  dbWrites     : List (U64 × U64)
  emittedLog   : List WorkerEffect
  deriving DecidableEq, BEq, Repr

def RmqPgState.init : RmqPgState :=
  { processedIds := [], dbWrites := [], emittedLog := [] }

/-- Idempotent commit-before-ACK worker transition step:
    - On `deliver` or `duplicate`:
      - If `msg.msgId` was already committed in `processedIds`, emit ONLY `rmqAck` (zero DB write).
      - Otherwise atomically commit `(msg.msgId, msg.payload)` to Postgres, record `msg.msgId` in
        `processedIds`, and emit `[pgCommit, rmqAck]` strictly in commit-before-ACK order.
    - On `commitTimeout`:
      - If not yet committed, Postgres commits `(msg.msgId, msg.payload)` and records `msg.msgId`,
        while the network timeout aborts before `rmqAck` (RabbitMQ will redeliver later).
      - If already committed, no-op (zero duplicate write). -/
def rmqPgWorkerStep (st : RmqPgState) (ev : DeliveryEvent) : RmqPgState :=
  match ev with
  | .deliver msg | .duplicate msg =>
    if msg.msgId ∈ st.processedIds then
      { st with emittedLog := st.emittedLog ++ [.rmqAck msg.msgId] }
    else
      { processedIds := msg.msgId :: st.processedIds
        dbWrites     := st.dbWrites ++ [(msg.msgId, msg.payload)]
        emittedLog   := st.emittedLog ++ [.pgCommit msg.msgId msg.payload, .rmqAck msg.msgId] }
  | .commitTimeout msg =>
    if msg.msgId ∈ st.processedIds then
      st
    else
      { processedIds := msg.msgId :: st.processedIds
        dbWrites     := st.dbWrites ++ [(msg.msgId, msg.payload)]
        emittedLog   := st.emittedLog ++ [.pgCommit msg.msgId msg.payload] }

/-- Execute an arbitrary sequence of RabbitMQ deliveries, duplicates, and commit timeouts. -/
def rmqPgRunTrace (st : RmqPgState) (trace : List DeliveryEvent) : RmqPgState :=
  trace.foldl rmqPgWorkerStep st

/-- Zero duplicate DB writes: every committed `(msgId, _)` in `dbWrites` has a unique `msgId`. -/
def NoDoubleWrite (st : RmqPgState) : Prop :=
  (st.dbWrites.map Prod.fst).Nodup

/-- Exact commit-before-ACK ordering: every `rmqAck id` at position `j` in `log` is strictly
    preceded by a `pgCommit id _` at some earlier index `i < j`. -/
def CommitBeforeAck (log : List WorkerEffect) : Prop :=
  ∀ (j : Nat) (id : U64),
    log[j]? = some (.rmqAck id) →
    ∃ (i : Nat) (payload : U64), i < j ∧ log[i]? = some (.pgCommit id payload)

/-- Inductive invariant tying `processedIds`, `dbWrites`, and `emittedLog` together. -/
def RmqPgInv (st : RmqPgState) : Prop :=
  NoDoubleWrite st ∧
  CommitBeforeAck st.emittedLog ∧
  (∀ id, id ∈ st.processedIds ↔ id ∈ st.dbWrites.map Prod.fst) ∧
  (∀ id, id ∈ st.processedIds → ∃ (i : Nat) (p : U64),
    i < st.emittedLog.length ∧ st.emittedLog[i]? = some (.pgCommit id p))

private theorem getElem?_append_left_of_lt {α : Type} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) : (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_append_left hi]

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    refine ⟨fun hmem => ?_, ih hnd.2 (fun hy => hnot (List.Mem.tail y hy))⟩
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hy | heq
    · exact hnd.1 hy
    · subst heq; exact hnot (List.Mem.head ys)

private theorem commitBeforeAck_append_ack (log : List WorkerEffect) (id : U64)
    (hcba : CommitBeforeAck log)
    (hprior : ∃ i p, i < log.length ∧ log[i]? = some (.pgCommit id p)) :
    CommitBeforeAck (log ++ [.rmqAck id]) := by
  intro j id' hj
  by_cases hlt : j < log.length
  · rw [List.getElem?_append_left hlt] at hj
    obtain ⟨i, p, hij, hi⟩ := hcba j id' hj
    exact ⟨i, p, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
  · have hge : log.length ≤ j := by omega
    rw [List.getElem?_append_right hge] at hj
    have hjEq : j = log.length := by
      cases hk : j - log.length with
      | zero => omega
      | succ m =>
        rw [hk] at hj
        simp at hj
    subst hjEq
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
               WorkerEffect.rmqAck.injEq] at hj
    subst hj
    obtain ⟨i, p, hilt, hi⟩ := hprior
    exact ⟨i, p, hilt, by rw [List.getElem?_append_left hilt]; exact hi⟩

private theorem commitBeforeAck_append_commit (log : List WorkerEffect) (id payload : U64)
    (hcba : CommitBeforeAck log) :
    CommitBeforeAck (log ++ [.pgCommit id payload]) := by
  intro j id' hj
  by_cases hlt : j < log.length
  · rw [List.getElem?_append_left hlt] at hj
    obtain ⟨i, p, hij, hi⟩ := hcba j id' hj
    exact ⟨i, p, hij, by rw [List.getElem?_append_left (by omega)]; exact hi⟩
  · have hge : log.length ≤ j := by omega
    rw [List.getElem?_append_right hge] at hj
    cases hk : j - log.length with
    | zero =>
      rw [hk] at hj
      simp at hj
    | succ m =>
      rw [hk] at hj
      simp at hj

private theorem commitBeforeAck_append_commit_ack (log : List WorkerEffect) (id payload : U64)
    (hcba : CommitBeforeAck log) :
    CommitBeforeAck (log ++ [.pgCommit id payload, .rmqAck id]) := by
  have heq : log ++ [.pgCommit id payload, .rmqAck id] =
      (log ++ [.pgCommit id payload]) ++ [.rmqAck id] := by
    simp [List.append_assoc]
  rw [heq]
  apply commitBeforeAck_append_ack
  · exact commitBeforeAck_append_commit log id payload hcba
  · refine ⟨log.length, payload, by simp, ?_⟩
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp

private theorem rmqPgWorkerStep_preserves_inv (st : RmqPgState) (ev : DeliveryEvent)
    (hinv : RmqPgInv st) : RmqPgInv (rmqPgWorkerStep st ev) := by
  obtain ⟨hnd, hcba, hsync, hlog⟩ := hinv
  cases ev with
  | deliver msg | duplicate msg =>
    unfold rmqPgWorkerStep
    by_cases hmem : msg.msgId ∈ st.processedIds
    · simp only [hmem, ↓reduceIte]
      refine ⟨hnd, commitBeforeAck_append_ack st.emittedLog msg.msgId hcba (hlog msg.msgId hmem),
              hsync, fun id hid => ?_⟩
      obtain ⟨i, p, hilt, hi⟩ := hlog id hid
      exact ⟨i, p, by simp; omega, by rw [List.getElem?_append_left hilt]; exact hi⟩
    · simp only [hmem, ↓reduceIte]
      have hnotDb : msg.msgId ∉ st.dbWrites.map Prod.fst := fun hm => hmem ((hsync msg.msgId).mpr hm)
      refine ⟨?_, commitBeforeAck_append_commit_ack st.emittedLog msg.msgId msg.payload hcba,
              ?_, ?_⟩
      · unfold NoDoubleWrite
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact nodup_append_singleton hnd hnotDb
      · intro id
        simp only [List.mem_cons, List.map_append, List.map_cons, List.map_nil,
                   List.mem_append, List.not_mem_nil, or_false]
        rw [hsync id]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · intro id hid
        simp only [List.mem_cons] at hid
        rcases hid with rfl | hid'
        · refine ⟨st.emittedLog.length, msg.payload, by simp, ?_⟩
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp
        · obtain ⟨i, p, hilt, hi⟩ := hlog id hid'
          exact ⟨i, p, by simp; omega, by rw [List.getElem?_append_left hilt]; exact hi⟩
  | commitTimeout msg =>
    unfold rmqPgWorkerStep
    by_cases hmem : msg.msgId ∈ st.processedIds
    · simp only [hmem, ↓reduceIte]
      exact ⟨hnd, hcba, hsync, hlog⟩
    · simp only [hmem, ↓reduceIte]
      have hnotDb : msg.msgId ∉ st.dbWrites.map Prod.fst := fun hm => hmem ((hsync msg.msgId).mpr hm)
      refine ⟨?_, commitBeforeAck_append_commit st.emittedLog msg.msgId msg.payload hcba,
              ?_, ?_⟩
      · unfold NoDoubleWrite
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact nodup_append_singleton hnd hnotDb
      · intro id
        simp only [List.mem_cons, List.map_append, List.map_cons, List.map_nil,
                   List.mem_append, List.not_mem_nil, or_false]
        rw [hsync id]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · intro id hid
        simp only [List.mem_cons] at hid
        rcases hid with rfl | hid'
        · refine ⟨st.emittedLog.length, msg.payload, by simp, ?_⟩
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp
        · obtain ⟨i, p, hilt, hi⟩ := hlog id hid'
          exact ⟨i, p, by simp; omega, by rw [List.getElem?_append_left hilt]; exact hi⟩

private theorem rmqPgRunTrace_preserves_inv (trace : List DeliveryEvent) (st : RmqPgState)
    (hinv : RmqPgInv st) : RmqPgInv (rmqPgRunTrace st trace) := by
  induction trace generalizing st with
  | nil => exact hinv
  | cons ev rest ih =>
    unfold rmqPgRunTrace
    simp only [List.foldl_cons]
    exact ih (rmqPgWorkerStep st ev) (rmqPgWorkerStep_preserves_inv st ev hinv)

/-- Proved `[PROVED]` safety theorem under `[ASSUMED]` RabbitMQ at-least-once duplicates &
    ambiguous Postgres commit timeouts:
    for EVERY delivery trace, the worker guarantees ZERO duplicate DB writes (`NoDoubleWrite`)
    and STRICT commit-before-ACK effect ordering (`CommitBeforeAck`)! -/
theorem rmq_pg_worker_no_double_write (trace : List DeliveryEvent) :
    let finalSt := rmqPgRunTrace RmqPgState.init trace
    NoDoubleWrite finalSt ∧ CommitBeforeAck finalSt.emittedLog := by
  have hinit : RmqPgInv RmqPgState.init := by
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
    · intro j id hj; simp [RmqPgState.init] at hj
    · intro id; simp [RmqPgState.init]
    · intro id hid; simp [RmqPgState.init] at hid
  have hfin := rmqPgRunTrace_preserves_inv trace RmqPgState.init hinit
  exact ⟨hfin.1, hfin.2.1⟩

/-! ### `recover within K steps` Self-Stabilization -/

/-- Exact `n`-fold function iteration `step^[n] s`. -/
def iterStep {S : Type} (step : S → S) : Nat → S → S
  | 0,     s => s
  | n + 1, s => step (iterStep step n s)

/-- `n`-fold function iteration notation `step^[n] s`. -/
scoped notation:max f "^[" n "]" => iterStep f n

/-- Self-stabilization predicate (`recover within K steps`):
    starting from ANY arbitrary corrupted state `s : S`, iterating `step` at least `K` times
    enters and remains within the valid invariant subspace `Inv`. -/
def SelfStabilizing {S : Type} (K : Nat) (Inv : S → Prop) (step : S → S) : Prop :=
  ∀ (s : S) (n : Nat), n ≥ K → Inv (step^[n] s)

/-- General convergence-plus-closure criterion for `SelfStabilizing`. -/
theorem selfStabilizing_of_entry_and_closed {S : Type} (K : Nat) (Inv : S → Prop) (step : S → S)
    (hentry : ∀ s : S, Inv (step^[K] s))
    (hclosed : ∀ s : S, Inv s → Inv (step s)) :
    SelfStabilizing K Inv step := by
  intro s n hn
  have hm : ∃ m : Nat, n = m + K := ⟨n - K, by omega⟩
  obtain ⟨m, rfl⟩ := hm
  clear hn
  induction m with
  | zero =>
    simpa using hentry s
  | succ m ih =>
    have heq : m + 1 + K = (m + K) + 1 := by omega
    rw [heq]
    exact hclosed _ ih

/-- Concrete `recover within 1 steps` machine: sealed-auction invariant sanitizer ensuring
    that whenever `closed = false`, `winner = 0` (restored in 1 step from any bit-flipped state). -/
structure AuctionRecoverState where
  closed : Bool
  winner : U64
  deriving DecidableEq, BEq, Repr

def auctionRecoverInv (s : AuctionRecoverState) : Prop :=
  s.closed = false → s.winner = 0#64

def auctionRecoverStep (s : AuctionRecoverState) : AuctionRecoverState :=
  if s.closed then s else { s with winner := 0#64 }

/-- Proved `recover within 1 steps` self-stabilization theorem! -/
theorem auction_recover_within_1_step :
    SelfStabilizing 1 auctionRecoverInv auctionRecoverStep := by
  apply selfStabilizing_of_entry_and_closed
  · intro s hc
    change (auctionRecoverStep s).winner = 0#64
    change (auctionRecoverStep s).closed = false at hc
    unfold auctionRecoverStep at hc ⊢
    cases hcl : s.closed with
    | true => simp [hcl] at hc
    | false => simp
  · intro s _ hc
    unfold auctionRecoverStep at hc ⊢
    cases hcl : s.closed with
    | true => simp [hcl] at hc
    | false => simp

/-- Concrete `recover within 2 steps` machine: two-stage pipelined register sanitizer `(primary, shadow)`
    with invariant `primary ≤ 10 ∧ shadow = primary`. Step clamps `primary` to `≤ 10` and shifts
    previous `primary` into `shadow`, taking strictly 2 steps from corrupted states like `(50, 99)`. -/
def twoStageInv (s : Nat × Nat) : Prop :=
  s.1 ≤ 10 ∧ s.2 = s.1

def twoStageStep (s : Nat × Nat) : Nat × Nat :=
  (min s.1 10, s.1)

/-- Proved `recover within 2 steps` self-stabilization theorem! -/
theorem twoStage_recover_within_2_steps :
    SelfStabilizing 2 twoStageInv twoStageStep := by
  apply selfStabilizing_of_entry_and_closed
  · intro ⟨a, b⟩
    change twoStageInv (twoStageStep (twoStageStep (a, b)))
    simp only [twoStageStep, twoStageInv]
    omega
  · intro ⟨a, b⟩ ⟨hle, _⟩
    simp only [twoStageStep, twoStageInv]
    omega

/-- Tightness witness: `twoStageStep` genuinely requires 2 steps (fails `recover within 1 steps`). -/
theorem twoStage_not_1_step : ¬ SelfStabilizing 1 twoStageInv twoStageStep := by
  intro h1
  have hbad : twoStageInv (twoStageStep (50, 99)) := h1 (50, 99) 1 (Nat.le_refl 1)
  simp [twoStageStep, twoStageInv] at hbad

/-! ### `protocol` Multiparty Session Sugar Desugared into `MachineSpecDef` -/

/-- A declared session phase in a multiparty `protocol`. -/
structure StatePhase where
  phaseId    : Nat
  name       : String
  isTerminal : Bool := false
  deriving DecidableEq, BEq, Repr

/-- A phase-guarded transition in a multiparty `protocol`. -/
structure PhaseTransition where
  cmdId     : Nat
  fromPhase : Nat
  toPhase   : Nat
  emitTag   : Option Nat := none
  deriving DecidableEq, BEq, Repr

/-- Surface `protocol` specification sugar. -/
structure ProtocolSpec where
  phases      : List StatePhase
  initPhase   : Nat
  transitions : List PhaseTransition
  budget      : BudgetExpr
  deriving Repr

/-- Desugar a single `PhaseTransition` into a phase-guarded `HandlerDef` in `Wrela.Semantics`. -/
def PhaseTransition.toHandlerDef (t : PhaseTransition) : HandlerDef :=
  { cmdId    := t.cmdId
    argCount := 0
    requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit (BitVec.ofNat 64 t.fromPhase))]
    pick     := none
    postReqs := []
    updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit (BitVec.ofNat 64 t.toPhase) }]
    emits    := match t.emitTag with
                | none     => []
                | some tag => [{ tag := tag, args := [.lit (BitVec.ofNat 64 t.fromPhase),
                                                       .lit (BitVec.ofNat 64 t.toPhase)] }]
    reply    := .lit (BitVec.ofNat 64 t.toPhase) }

/-- Desugar a `ProtocolSpec` directly into a standard phase-guarded `MachineSpecDef`
    with state field 0 holding the current phase and invariant `phase < phases.length`. -/
def ProtocolSpec.toMachineSpec (p : ProtocolSpec) : MachineSpecDef :=
  { fields     := [{ wordCount := 1, durable := true, initWords := some [BitVec.ofNat 64 p.initPhase] }]
    invariants := [.cmp .lt (.state 0 (.lit 0#64)) (.lit (BitVec.ofNat 64 p.phases.length))]
    effects    := p.transitions.filterMap (fun t => t.emitTag.map (fun tag => { tag := tag, arity := 2 }))
    handlers   := p.transitions.map PhaseTransition.toHandlerDef
    maxEffects := 1
    budget     := p.budget }

/-- Structural well-formedness and deadlock-freedom predicate for a `ProtocolSpec`:
    - `phases.length < 2^64`, all `cmdId`s are unique and `< 2^64`,
    - every transition targets a valid phase `< phases.length`,
    - every non-terminal phase `ph < phases.length` has at least one enabled outgoing transition. -/
def ProtocolDeadlockFree (p : ProtocolSpec) : Prop :=
  p.phases.length < 2 ^ 64 ∧
  (∀ t ∈ p.transitions, t.cmdId < 2 ^ 64 ∧ t.fromPhase < p.phases.length ∧ t.toPhase < p.phases.length) ∧
  (p.transitions.map (·.cmdId)).Nodup ∧
  ∀ ph ∈ p.phases,
    ph.phaseId < p.phases.length →
    ph.isTerminal = false →
    ∃ t ∈ p.transitions, t.fromPhase = ph.phaseId

private theorem lookupHandler_map_eq_some {ts : List PhaseTransition} {t : PhaseTransition}
    (hmem : t ∈ ts) (hnodup : (ts.map (·.cmdId)).Nodup) :
    lookupHandler (ts.map PhaseTransition.toHandlerDef) t.cmdId = some t.toHandlerDef := by
  induction ts with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    unfold lookupHandler
    simp only [List.map_cons, List.find?_cons, PhaseTransition.toHandlerDef]
    cases hmem with
    | head _ =>
      simp
    | tail _ htl =>
      have hne : hd.cmdId ≠ t.cmdId := fun heq =>
        hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      have hbeq : (hd.cmdId == t.cmdId) = false := beq_false_of_ne hne
      simp only [hbeq]
      exact ih htl hnodup.2

/-- Desugared `ProtocolSpec` deadlock-freedom progress theorem:
    from any non-terminal valid phase `ph`, the desugared `MachineSpecDef` has an enabled
    command `cmd` that accepts (`status = 0#64`), emits at most 1 effect, and preserves
    `machineDomain p.toMachineSpec`! -/
theorem protocol_deadlock_free_progress (p : ProtocolSpec) (hdf : ProtocolDeadlockFree p)
    (ph : StatePhase) (hph : ph ∈ p.phases) (hphLt : ph.phaseId < p.phases.length)
    (hnonTerm : ph.isTerminal = false) :
    let st := [BitVec.ofNat 64 ph.phaseId]
    machineDomain p.toMachineSpec st ∧
    ∃ (cmd : U64) (out : MachineOutput),
      denoteMachineValid p.toMachineSpec st cmd 0#64 0#64 0#64 out ∧
      out.status = 0#64 ∧
      machineDomain p.toMachineSpec out.postState := by
  obtain ⟨hplen, htrans, hnodup, hprog⟩ := hdf
  have hph64 : ph.phaseId < 2 ^ 64 := by omega
  have hdomOf : ∀ id : Nat, id < p.phases.length →
      machineDomain p.toMachineSpec [BitVec.ofNat 64 id] := by
    intro id hid
    refine ⟨rfl, by simp [machineStateLen, ProtocolSpec.toMachineSpec, MAX_ARRAY_LEN],
                 by simp [ProtocolSpec.toMachineSpec, MAX_EFFECTS], ?_⟩
    intro inv hinv
    simp only [ProtocolSpec.toMachineSpec, List.mem_singleton] at hinv
    subst hinv
    simp only [evalPred, evalCmp, evalExpr, readStateField, fieldOffset, EvalEnv.ofMachine,
               ProtocolSpec.toMachineSpec, BitVec.ult]
    have h1 : (BitVec.ofNat 64 id).toNat = id := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (BitVec.ofNat 64 p.phases.length).toNat = p.phases.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hplen
    simp [h1, h2, hid]
  have hdomInit : machineDomain p.toMachineSpec [BitVec.ofNat 64 ph.phaseId] :=
    hdomOf ph.phaseId hphLt
  refine ⟨hdomInit, ?_⟩
  obtain ⟨t, htMem, htFrom⟩ := hprog ph hph hphLt hnonTerm
  obtain ⟨htCmd, _, htTo⟩ := htrans t htMem
  let cmd := BitVec.ofNat 64 t.cmdId
  let out := denoteMachineDetStep p.toMachineSpec [BitVec.ofNat 64 ph.phaseId] cmd 0#64 0#64 0#64
  have hcmdToNat : cmd.toNat = t.cmdId := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt htCmd
  have hlu : lookupHandler p.toMachineSpec.handlers cmd.toNat = some t.toHandlerDef := by
    rw [hcmdToNat]
    exact lookupHandler_map_eq_some htMem hnodup
  have hreqTrue : evalPredsBool
      (EvalEnv.ofMachine p.toMachineSpec.fields [BitVec.ofNat 64 ph.phaseId]
        [BitVec.ofNat 64 ph.phaseId] [0#64, 0#64, 0#64] [])
      t.toHandlerDef.requires = true := by
    simp [evalPredsBool, evalPredBool, evalCmp, evalExpr, readStateField, fieldOffset,
          EvalEnv.ofMachine, ProtocolSpec.toMachineSpec, PhaseTransition.toHandlerDef, htFrom]
  have hemitLe : t.toHandlerDef.emits.length ≤ p.toMachineSpec.maxEffects := by
    cases htag : t.emitTag <;> simp [PhaseTransition.toHandlerDef, ProtocolSpec.toMachineSpec, htag]
  have hguardFalse :
      (!evalPredsBool
          (EvalEnv.ofMachine p.toMachineSpec.fields [BitVec.ofNat 64 ph.phaseId]
            [BitVec.ofNat 64 ph.phaseId] [0#64, 0#64, 0#64] [])
          t.toHandlerDef.requires ||
        !(decide (t.toHandlerDef.emits.length ≤ p.toMachineSpec.maxEffects))) = false := by
    rw [hreqTrue, decide_eq_true hemitLe]; rfl
  have houtEq : out =
      { status    := 0#64
        reply     := BitVec.ofNat 64 t.toPhase
        postState := [BitVec.ofNat 64 t.toPhase]
        effects   := evalEmits p.toMachineSpec.fields [BitVec.ofNat 64 t.toPhase]
                       [BitVec.ofNat 64 ph.phaseId] [0#64, 0#64, 0#64] [] t.toHandlerDef.emits } := by
    unfold out denoteMachineDetStep
    rw [hlu]
    unfold denoteHandlerDetStep
    dsimp only
    rw [hguardFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpick : t.toHandlerDef.pick = none := rfl
    have hpostReqs : evalPredsBool
        (EvalEnv.ofMachine p.toMachineSpec.fields [BitVec.ofNat 64 ph.phaseId]
          [BitVec.ofNat 64 ph.phaseId] [0#64, 0#64, 0#64] [])
        t.toHandlerDef.postReqs = true := rfl
    rw [hpick]
    dsimp only
    rw [hpostReqs]
    simp only [↓reduceIte]
    have hupd : applyUpdates p.toMachineSpec.fields [BitVec.ofNat 64 ph.phaseId]
        [0#64, 0#64, 0#64] [] t.toHandlerDef.updates = [BitVec.ofNat 64 t.toPhase] := by
      simp [applyUpdates, applySingleUpdate, ProtocolSpec.toMachineSpec,
            PhaseTransition.toHandlerDef, evalExpr, fieldOffset, EvalEnv.ofMachine]
    rw [hupd]
    rfl
  refine ⟨cmd, out, denoteMachineDetStep_valid _ _ _ _ _ _, ?_, ?_⟩
  · rw [houtEq]
  · rw [houtEq]; exact hdomOf t.toPhase htTo

/-- Concrete 3-phase request/response handshake protocol (`Idle → InFlight → Committed`). -/
def handshakeProtocol : ProtocolSpec :=
  { phases :=
      [ { phaseId := 0, name := "Idle",      isTerminal := false }
      , { phaseId := 1, name := "InFlight",  isTerminal := false }
      , { phaseId := 2, name := "Committed", isTerminal := true  } ]
    initPhase := 0
    transitions :=
      [ { cmdId := 0, fromPhase := 0, toPhase := 1, emitTag := some 10 }
      , { cmdId := 1, fromPhase := 1, toPhase := 2, emitTag := some 11 }
      , { cmdId := 2, fromPhase := 1, toPhase := 0, emitTag := some 12 } ]
    budget := { constVal := 64 } }

/-- Proved deadlock-freedom for the concrete `handshakeProtocol`! -/
theorem handshakeProtocol_deadlock_free : ProtocolDeadlockFree handshakeProtocol := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro t ht
    simp only [handshakeProtocol, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  · intro ph hph _ hnt
    simp only [handshakeProtocol, List.mem_cons, List.not_mem_nil, or_false] at hph
    rcases hph with rfl | rfl | rfl
    · exact ⟨{ cmdId := 0, fromPhase := 0, toPhase := 1, emitTag := some 10 },
             by simp [handshakeProtocol], rfl⟩
    · exact ⟨{ cmdId := 1, fromPhase := 1, toPhase := 2, emitTag := some 11 },
             by simp [handshakeProtocol], rfl⟩
    · simp at hnt

end Wrela.Core.RelationsAndOwnership
