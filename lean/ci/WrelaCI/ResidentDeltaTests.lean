/-
  WrelaCI.ResidentDeltaTests: Live machine-checked positive & negative test suite for
  domain-independent resident state, validated delta/sequence log,
  compaction, crash recovery, bounded delta size, and secret isolation
  (`WrelaCore.Core.ResidentDelta`).

  Positive checked theorems:
  1. Two distinct concrete resident map implementations over `BoundedMap U64 U64 u64Order maxCap`
     (universal over all `maxCap < 2^32`, including 256, 4,096, and 65,536):
     - `sortedListImpl`: flat sorted entry list + cached `entryCount` (`"wrela.impl.sorted_list"`).
     - `hashedBucketImpl`: 16-bucket hash-partitioned index + incrementally maintained
       `totalCount` & `valueSum` summaries (`"wrela.impl.hashed_bucket_16"`).
     Both proved `ResidentDeltaRefines` against the identical `keyedMapLogicalMachine`.
  2. Two-way cross-implementation checkpoint migration:
     `sortedListImpl -> checkpoint -> hashedBucketImpl -> checkpoint -> sortedListImpl`
     (both universal theorem and concrete populated-state witness).
  3. Multi-delta replay, compaction (`compactStore`), and post-compaction continuation.
  4. Interrupted compaction safety: both pre-swap crash cut (with partial/corrupt staged
     checkpoint) and post-swap crash cut (empty log & trailing truncated delta) recover
     identically.
  5. Truncated trailing record recovery (`completeRecord = false` at tail discarded cleanly).
  6. Constant-size single-key replacement delta (`29` bytes) across `N = 256, 4096, 65536`
     establishing `DeltaSizeBounded` (ratio `1× ≤ 4×` over `256×` map growth).
  7. Secret isolation during compaction & transfer (`ResidentSecretSafe` with canary words).
  8. Direct lifting of BOTH `sortedListImpl` and `hashedBucketImpl` into
     `WrelaCore.Core.Refinement.CrashRecoveryRefines` via `residentDelta_to_crashRecoveryRefines`.

  Negative checked refutation theorems (`¬ ...`):
  1. `neg_reordered_delta_rejected`            — out-of-order `[seq=2, seq=1]` rejected.
  2. `neg_seq_gap_and_dup_rejected`            — sequence gap `[1, 3]` and duplicate `[1, 1]` rejected.
  3. `neg_stale_epoch_delta_rejected`          — stale epoch delta rejected.
  4. `neg_wrong_impl_resume_rejected`          — cross-implementation private resume & delta replay rejected.
  5. `neg_corrupt_mid_log_rejected`            — mid-log truncation & mid-log corrupt checksum fail closed.
  6. `neg_secret_leak_in_compaction_rejected`  — compaction frame leaking secret word violates `ResidentSecretSafe`.

  Zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`).
-/
import WrelaCore.Core.ResidentDelta

namespace WrelaCI.ResidentDeltaTests

open WrelaCore.Semantics
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues
open WrelaCore.Core.ResidentDelta

/-! ============================================================================
    0. Shared Keyed Map Logical Machine (Arbitrary `maxCap`: 256, 4096, 65536)
    ============================================================================ -/

def KEYED_MAP_SCHEMA_VERSION : Nat := 1
def KEYED_MAP_MAX_DELTA_BYTES : Nat := MAP_DELTA_HEADER_BYTES + u64WireCodec.maxBytes + u64WireCodec.maxBytes

/-- Logical effect emitted on each keyed map mutation (public key & op tag only). -/
inductive MapAuditEff where
  | wroteKey (k : U64)
  | deletedKey (k : U64)
  deriving DecidableEq, BEq, Repr

/-- Total logical step on `BoundedMap U64 U64 u64Order maxCap`:
    - `put k v` inserts/overwrites if space permits (leaving state unchanged if full on fresh key).
    - `del k` removes `k`. -/
def applyLogicalMapOp {maxCap : Nat}
    (m : BoundedMap U64 U64 u64Order maxCap) (op : MapDeltaOp U64 U64) :
    BoundedMap U64 U64 u64Order maxCap :=
  match op with
  | .put k v =>
    match m.insert k v with
    | .ok m' => m'
    | .error _ => m
  | .del k => m.remove k

def mapOpEffects (op : MapDeltaOp U64 U64) : List MapAuditEff :=
  match op with
  | .put k _ => [.wroteKey k]
  | .del k   => [.deletedKey k]

/-- Canonical interchange codec for `BoundedMap U64 U64 u64Order maxCap`. -/
def keyedMapCodec (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    LogicalCodec (BoundedMap U64 U64 u64Order maxCap) where
  schemaVersion := KEYED_MAP_SCHEMA_VERSION
  maxBytes      := 4 + maxCap * (u64WireCodec.maxBytes + u64WireCodec.maxBytes)
  encode        := BoundedMap.encodeMap u64WireCodec u64WireCodec
  decode        := fun bs =>
    match BoundedMap.decodeMap u64WireCodec u64WireCodec u64Order maxCap
        (4 + maxCap * (u64WireCodec.maxBytes + u64WireCodec.maxBytes)) bs with
    | .ok m    => some m
    | .error _ => none
  sizeBound     := fun m => BoundedMap.encodeMap_size_bound u64WireCodec u64WireCodec m
  roundTrip     := fun m => by
    have hwire := BoundedMap.encodeMap_size_bound u64WireCodec u64WireCodec m
    rw [BoundedMap.decodeMap_encodeMap u64WireCodec u64WireCodec m hcap32 hwire]

/-- Shared target-independent logical state machine for keyed maps of capacity `maxCap`. -/
def keyedMapLogicalMachine (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    LogicalMachine (BoundedMap U64 U64 u64Order maxCap) (MapDeltaOp U64 U64) MapAuditEff where
  initLog          := BoundedMap.empty
  logInv           := fun _ => True
  applyLogicalStep := applyLogicalMapOp
  stepEffects      := fun _ op => mapOpEffects op
  codec            := keyedMapCodec maxCap hcap32
  init_inv         := trivial
  step_inv         := fun _ _ _ => trivial

/-! ============================================================================
    1. Concrete Implementation #1: Sorted-List Resident State (`sortedListImpl`)
    ============================================================================ -/

def SORTED_LIST_IMPL_DIGEST : String := "wrela.impl.sorted_list"

/-- Resident implementation #1: sorted `BoundedMap` paired with an incrementally maintained
    `entryCount` cache. -/
structure SortedResState (maxCap : Nat) where
  map        : BoundedMap U64 U64 u64Order maxCap
  entryCount : Nat

def SortedResState.inv {maxCap : Nat} (st : SortedResState maxCap) : Prop :=
  st.entryCount = st.map.size

def sortedApplyOp {maxCap : Nat} (st : SortedResState maxCap) (op : MapDeltaOp U64 U64) :
    SortedResState maxCap :=
  let m' := applyLogicalMapOp st.map op
  { map := m', entryCount := m'.size }

def sortedListImpl (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ResidentImpl (BoundedMap U64 U64 u64Order maxCap) (SortedResState maxCap)
      (MapDeltaOp U64 U64) (MapDeltaOp U64 U64) MapAuditEff where
  implDigest       := SORTED_LIST_IMPL_DIGEST
  schemaVersion    := KEYED_MAP_SCHEMA_VERSION
  maxDeltaBytes    := KEYED_MAP_MAX_DELTA_BYTES
  initRes          := { map := BoundedMap.empty, entryCount := 0 }
  resInv           := SortedResState.inv
  abs              := SortedResState.map
  logicalOpOf      := id
  applyDelta       := fun st d => sortedApplyOp st d.deltaPayload
  exportCheckpoint := fun st epoch seq outbox =>
    { schemaVersion := KEYED_MAP_SCHEMA_VERSION
      epoch         := epoch
      seq           := seq
      payload       := (keyedMapCodec maxCap hcap32).encode st.map
      outbox        := outbox
      checksumOk    := true }
  importCheckpoint := fun cp =>
    if cp.schemaVersion == KEYED_MAP_SCHEMA_VERSION && cp.checksumOk then
      match (keyedMapCodec maxCap hcap32).decode cp.payload with
      | some m => some { map := m, entryCount := m.size }
      | none   => none
    else
      none

/-- Positive #1A: `sortedListImpl` satisfies `ResidentDeltaRefines` for ANY `maxCap < 2^32`
    (covering `256`, `4096`, `65536`). -/
theorem pos_sortedList_refines (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ResidentDeltaRefines (keyedMapLogicalMachine maxCap hcap32) (sortedListImpl maxCap hcap32) where
  schema_match            := rfl
  init_inv                := rfl
  init_abs                := rfl
  abs_inv                 := fun _ _ => trivial
  delta_inv               := fun _ _ _ _ _ _ => rfl
  delta_commutes_with_abs := fun _ _ _ _ _ _ => rfl
  export_spec             := fun _ _ _ _ _ => rfl
  import_spec             := fun cp hsch hck s hdec _ => by
    refine ⟨{ map := s, entryCount := s.size }, ?_, rfl, rfl⟩
    dsimp only [keyedMapLogicalMachine] at hsch hdec
    dsimp only [keyedMapCodec] at hsch
    unfold sortedListImpl
    simp only [hsch, beq_self_eq_true, hck, Bool.and_self, ↓reduceIte, hdec]
  import_rejects_bad      := fun cp hbad => by
    unfold sortedListImpl
    rcases hbad with hsch | hck | hdec
    · have hne : (cp.schemaVersion == KEYED_MAP_SCHEMA_VERSION) = false := beq_false_of_ne hsch
      simp [hne]
    · simp [hck]
    · dsimp only [keyedMapLogicalMachine] at hdec
      cases h1 : (cp.schemaVersion == KEYED_MAP_SCHEMA_VERSION && cp.checksumOk) with
      | false => simp [h1]
      | true  => simp [h1, hdec]

/-! ============================================================================
    2. Concrete Implementation #2: 16-Bucket Hashed Index (`hashedBucketImpl`)
    ============================================================================ -/

def HASHED_BUCKET_IMPL_DIGEST : String := "wrela.impl.hashed_bucket_16"

/-- Hash partition function mapping every `U64` key deterministically into one of 16 buckets. -/
def bucketIdx (k : U64) : Fin 16 :=
  ⟨k.toNat % 16, Nat.mod_lt _ (by decide)⟩

/-- Concrete 16-bucket indexed resident state with incrementally maintained `totalCount`
    and `valueSum` summaries. -/
structure HashedBucketState (maxCap : Nat) where
  buckets    : Fin 16 → BoundedMap U64 U64 u64Order maxCap
  totalCount : Nat
  valueSum   : Nat

def bucketEntriesValSum (xs : List (U64 × U64)) : Nat :=
  (xs.map (fun p => p.2.toNat)).sum

def allBucketsEntries {maxCap : Nat} (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap) :
    List (U64 × U64) :=
  (List.finRange 16).flatMap (fun b => (bs b).entries)

def sumBucketSizes {maxCap : Nat} (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap) : Nat :=
  (allBucketsEntries bs).length

def sumBucketValues {maxCap : Nat} (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap) : Nat :=
  bucketEntriesValSum (allBucketsEntries bs)

/-- Direct `O(1)`-bucket lookup in `HashedBucketState`. -/
def bucketLookup {maxCap : Nat} (st : HashedBucketState maxCap) (k : U64) : Option U64 :=
  (st.buckets (bucketIdx k)).lookup k

/-- Resident invariant for `HashedBucketState`:
    1. Every entry `(k, _)` stored in bucket `b` hashes to `bucketIdx k = b`.
    2. Total occupied count across all 16 buckets is `≤ maxCap`.
    3. Cached `totalCount` equals `sumBucketSizes st.buckets`.
    4. Cached `valueSum` equals `sumBucketValues st.buckets`. -/
def BucketInv {maxCap : Nat} (st : HashedBucketState maxCap) : Prop :=
  (∀ (b : Fin 16) (k v : U64), (st.buckets b).lookup k = some v → bucketIdx k = b) ∧
  sumBucketSizes st.buckets ≤ maxCap ∧
  st.totalCount = sumBucketSizes st.buckets ∧
  st.valueSum = sumBucketValues st.buckets

/-- Functional bucket array update modifying ONLY bucket `b`. -/
def setBucket {maxCap : Nat}
    (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap)
    (b : Fin 16) (m : BoundedMap U64 U64 u64Order maxCap) :
    Fin 16 → BoundedMap U64 U64 u64Order maxCap :=
  fun i => if i = b then m else bs i

/-- Helper: folding `BoundedMap.insert` over a list of `(U64, U64)` entries. -/
def foldInsertEntries {maxCap : Nat}
    (acc : BoundedMap U64 U64 u64Order maxCap) :
    List (U64 × U64) → BoundedMap U64 U64 u64Order maxCap
  | [] => acc
  | (k, v) :: rest =>
    match acc.insert k v with
    | .ok acc' => foldInsertEntries acc' rest
    | .error _ => foldInsertEntries acc rest

/-- Abstraction function mapping 16-bucket resident state to canonical sorted `BoundedMap`. -/
def absHashedBuckets {maxCap : Nat} (st : HashedBucketState maxCap) :
    BoundedMap U64 U64 u64Order maxCap :=
  foldInsertEntries BoundedMap.empty (allBucketsEntries st.buckets)

/-- Helper: inserting into a non-full `BoundedMap` always succeeds and increases size by at most 1. -/
private theorem insertEntries_length_le_succ (k v : U64) :
    ∀ xs : List (U64 × U64), (BoundedMap.insertEntries u64Order k v xs).1.length ≤ xs.length + 1
  | [] => by simp [BoundedMap.insertEntries]
  | (k1, v1) :: rest => by
    unfold BoundedMap.insertEntries
    cases u64Order.lt k k1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases u64Order.lt k1 k with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (insertEntries_length_le_succ k v rest)
      | false => simp

private theorem boundedMap_insert_of_lt_cap {maxCap : Nat}
    (m : BoundedMap U64 U64 u64Order maxCap) (k v : U64) (hlt : m.size < maxCap) :
    ∃ m', m.insert k v = .ok m' ∧ m'.size ≤ m.size + 1 := by
  unfold BoundedMap.insert
  by_cases hrep : (BoundedMap.insertEntries u64Order k v m.entries).2 = true
  · simp only [hrep, ↓reduceDIte]
    refine ⟨_, rfl, ?_⟩
    exact insertEntries_length_le_succ k v m.entries
  · have hlt' : m.entries.length < maxCap := hlt
    simp only [hrep, ↓reduceDIte, hlt']
    refine ⟨_, rfl, ?_⟩
    exact insertEntries_length_le_succ k v m.entries

/-- Lookup characterization of `foldInsertEntries` when capacity accommodates `acc.size + xs.length`
    and all keys in `xs` are duplicate-free. -/
private theorem foldInsertEntries_lookup {maxCap : Nat} :
    ∀ (xs : List (U64 × U64)) (acc : BoundedMap U64 U64 u64Order maxCap),
      acc.size + xs.length ≤ maxCap →
      (xs.map Prod.fst).Nodup →
      ∀ k,
        (foldInsertEntries acc xs).lookup k =
          match xs.find? (fun p => p.1 == k) with
          | some (_, v) => some v
          | none        => acc.lookup k
  | [], acc, _, _, k => by simp [foldInsertEntries]
  | (k0, v0) :: rest, acc, hcap, hnd, k => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hlt : acc.size < maxCap := by simp only [List.length_cons] at hcap; omega
    obtain ⟨acc', hins, hsize'⟩ := boundedMap_insert_of_lt_cap acc k0 v0 hlt
    simp only [foldInsertEntries, hins]
    have hcap' : acc'.size + rest.length ≤ maxCap := by
      simp only [List.length_cons] at hcap; omega
    rw [foldInsertEntries_lookup rest acc' hcap' hnd.2 k]
    by_cases hk : k0 = k
    · subst hk
      have hnone : rest.find? (fun p => p.1 == k0) = none := by
        rw [List.find?_eq_none]
        intro p hp
        have hne : p.1 ≠ k0 := fun heq => hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
        simp [hne]
      simp [hnone, BoundedMap.insert_lookup_self hins]
    · have hbeq : (k0 == k) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbeq]
      cases hfind : rest.find? (fun p => p.1 == k) with
      | some p => rfl
      | none => exact BoundedMap.insert_lookup_other hins (Ne.symm hk)

/-- Helper: `allBucketsEntries` has duplicate-free keys whenever every bucket holds only keys
    hashing to that bucket. -/
private theorem allBucketsEntries_nodup {maxCap : Nat}
    (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap)
    (hpart : ∀ (b : Fin 16) (k v : U64), (bs b).lookup k = some v → bucketIdx k = b) :
    ((allBucketsEntries bs).map Prod.fst).Nodup := by
  suffices ∀ (idxs : List (Fin 16)),
      idxs.Nodup →
      ((idxs.flatMap (fun b => (bs b).entries)).map Prod.fst).Nodup from
    this (List.finRange 16) (List.nodup_finRange 16)
  intro idxs hnd
  induction idxs with
  | nil => simp
  | cons b rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨(bs b).keys_nodup, ih hnd.2, ?_⟩
    intro k hk1 k2 hk2 hEq
    subst hEq
    obtain ⟨p1, hp1Mem, hp1Eq⟩ := List.mem_map.mp hk1
    obtain ⟨p2, hp2Mem, hp2Eq⟩ := List.mem_map.mp hk2
    obtain ⟨b2, hb2Mem, hp2B2⟩ := List.mem_flatMap.mp hp2Mem
    have hlu1 : (bs b).lookup p1.1 = some p1.2 := ((bs b).lookup_some_iff_mem p1.1 p1.2).mpr hp1Mem
    have hlu2 : (bs b2).lookup p2.1 = some p2.2 := ((bs b2).lookup_some_iff_mem p2.1 p2.2).mpr hp2B2
    have hb1Eq : bucketIdx p1.1 = b := hpart b p1.1 p1.2 hlu1
    have hb2Eq : bucketIdx p2.1 = b2 := hpart b2 p2.1 p2.2 hlu2
    have hkeq : p1.1 = p2.1 := hp1Eq.trans hp2Eq.symm
    have hbeq : b = b2 := by rw [← hb1Eq, hkeq, hb2Eq]
    subst hbeq
    exact hnd.1 hb2Mem

/-- Exact lookup equivalence between the canonical abstraction `absHashedBuckets st` and
    direct single-bucket `bucketLookup st`! -/
theorem absHashedBuckets_lookup {maxCap : Nat} (st : HashedBucketState maxCap)
    (hinv : BucketInv st) (k : U64) :
    (absHashedBuckets st).lookup k = bucketLookup st k := by
  obtain ⟨hpart, hcap, _, _⟩ := hinv
  unfold absHashedBuckets
  have hcap0 : (BoundedMap.empty : BoundedMap U64 U64 u64Order maxCap).size +
      (allBucketsEntries st.buckets).length ≤ maxCap := by
    simpa [BoundedMap.empty, BoundedMap.size, sumBucketSizes] using hcap
  rw [foldInsertEntries_lookup (allBucketsEntries st.buckets) BoundedMap.empty hcap0
        (allBucketsEntries_nodup st.buckets hpart) k]
  cases hfind : (allBucketsEntries st.buckets).find? (fun p => p.1 == k) with
  | some p =>
    rcases p with ⟨k1, v1⟩
    have hmem : (k1, v1) ∈ allBucketsEntries st.buckets := List.mem_of_find?_eq_some hfind
    have hkEq : k1 = k := by
      have hpred := List.find?_some hfind
      exact beq_iff_eq.mp hpred
    subst hkEq
    obtain ⟨b, _, hmemB⟩ := List.mem_flatMap.mp hmem
    have hluB : (st.buckets b).lookup k1 = some v1 :=
      ((st.buckets b).lookup_some_iff_mem k1 v1).mpr hmemB
    have hbEq : bucketIdx k1 = b := hpart b k1 v1 hluB
    unfold bucketLookup
    rw [hbEq, hluB]
  | none =>
    have hnoneAll := List.find?_eq_none.mp hfind
    have hempty : (BoundedMap.empty : BoundedMap U64 U64 u64Order maxCap).lookup k = none := rfl
    rw [hempty]
    cases hlu : bucketLookup st k with
    | none => rfl
    | some v =>
      have hmemB : (k, v) ∈ (st.buckets (bucketIdx k)).entries :=
        ((st.buckets (bucketIdx k)).lookup_some_iff_mem k v).mp hlu
      have hmemAll : (k, v) ∈ allBucketsEntries st.buckets :=
        List.mem_flatMap.mpr ⟨bucketIdx k, List.mem_finRange _, hmemB⟩
      have hne := hnoneAll (k, v) hmemAll
      simp at hne

/-- Helper: `sumBucketSizes` of a single-bucket replacement changes by `m.size - (bs b).size`. -/
private theorem sumBucketSizes_setBucket {maxCap : Nat}
    (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap)
    (b : Fin 16) (m : BoundedMap U64 U64 u64Order maxCap) :
    sumBucketSizes (setBucket bs b m) + (bs b).size = sumBucketSizes bs + m.size := by
  suffices ∀ (idxs : List (Fin 16)),
      idxs.Nodup →
      (b ∈ idxs →
        (idxs.flatMap (fun i => (setBucket bs b m i).entries)).length + (bs b).size =
        (idxs.flatMap (fun i => (bs i).entries)).length + m.size) ∧
      (b ∉ idxs →
        (idxs.flatMap (fun i => (setBucket bs b m i).entries)).length =
        (idxs.flatMap (fun i => (bs i).entries)).length) from
    (this (List.finRange 16) (List.nodup_finRange 16)).1 (List.mem_finRange b)
  intro idxs hnd
  induction idxs with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have ⟨ihIn, ihOut⟩ := ih hnd.2
    constructor
    · intro hmem
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hrestEq := ihOut hnd.1
        rw [hrestEq]
        have hhead : setBucket bs b m b = m := by simp [setBucket]
        rw [hhead]
        unfold BoundedMap.size
        omega
      · have hne : x ≠ b := fun heq => hnd.1 (heq ▸ hrest)
        have hrestEq := ihIn hrest
        have hhead : setBucket bs b m x = bs x := by simp [setBucket, hne]
        rw [hhead]
        omega
    · intro hnot
      have hne : x ≠ b := fun heq => hnot (heq ▸ List.Mem.head _)
      have hnotRest : b ∉ rest := fun hm => hnot (List.Mem.tail _ hm)
      have hhead : setBucket bs b m x = bs x := by simp [setBucket, hne]
      simp only [List.flatMap_cons, List.length_append, hhead, ihOut hnotRest]

/-- Helper: `sumBucketValues` of a single-bucket replacement changes by the bucket's value-sum delta. -/
private theorem sumBucketValues_setBucket {maxCap : Nat}
    (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap)
    (b : Fin 16) (m : BoundedMap U64 U64 u64Order maxCap) :
    sumBucketValues (setBucket bs b m) + bucketEntriesValSum (bs b).entries =
      sumBucketValues bs + bucketEntriesValSum m.entries := by
  suffices ∀ (idxs : List (Fin 16)),
      idxs.Nodup →
      (b ∈ idxs →
        bucketEntriesValSum (idxs.flatMap (fun i => (setBucket bs b m i).entries)) +
          bucketEntriesValSum (bs b).entries =
        bucketEntriesValSum (idxs.flatMap (fun i => (bs i).entries)) +
          bucketEntriesValSum m.entries) ∧
      (b ∉ idxs →
        bucketEntriesValSum (idxs.flatMap (fun i => (setBucket bs b m i).entries)) =
        bucketEntriesValSum (idxs.flatMap (fun i => (bs i).entries))) from
    (this (List.finRange 16) (List.nodup_finRange 16)).1 (List.mem_finRange b)
  intro idxs hnd
  induction idxs with
  | nil => simp [bucketEntriesValSum]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have ⟨ihIn, ihOut⟩ := ih hnd.2
    constructor
    · intro hmem
      simp only [List.flatMap_cons, bucketEntriesValSum, List.map_append, List.sum_append] at *
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hrestEq := ihOut hnd.1
        have hhead : setBucket bs b m b = m := by simp [setBucket]
        rw [hhead, hrestEq]
        omega
      · have hne : x ≠ b := fun heq => hnd.1 (heq ▸ hrest)
        have hrestEq := ihIn hrest
        have hhead : setBucket bs b m x = bs x := by simp [setBucket, hne]
        rw [hhead]
        omega
    · intro hnot
      have hne : x ≠ b := fun heq => hnot (heq ▸ List.Mem.head _)
      have hnotRest : b ∉ rest := fun hm => hnot (List.Mem.tail _ hm)
      have hhead : setBucket bs b m x = bs x := by simp [setBucket, hne]
      simp only [List.flatMap_cons, bucketEntriesValSum, List.map_append, List.sum_append, hhead] at *
      rw [ihOut hnotRest]

/-- Incremental bucket-local update touching ONLY `st.buckets (bucketIdx k)` (1 of 16 buckets),
    maintaining `totalCount` and `valueSum`! -/
def bucketApplyOp {maxCap : Nat} (st : HashedBucketState maxCap) (op : MapDeltaOp U64 U64) :
    HashedBucketState maxCap :=
  match op with
  | .put k v =>
    let b := bucketIdx k
    let bm := st.buckets b
    match bm.lookup k with
    | some _ =>
      match bm.insert k v with
      | .ok bm' =>
        let bs' := setBucket st.buckets b bm'
        { buckets    := bs'
          totalCount := st.totalCount
          valueSum   := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries }
      | .error _ => st
    | none =>
      if st.totalCount < maxCap then
        match bm.insert k v with
        | .ok bm' =>
          let bs' := setBucket st.buckets b bm'
          { buckets    := bs'
            totalCount := st.totalCount + 1
            valueSum   := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries }
        | .error _ => st
      else
        st
  | .del k =>
    let b := bucketIdx k
    let bm := st.buckets b
    match bm.lookup k with
    | some _ =>
      let bm' := bm.remove k
      let bs' := setBucket st.buckets b bm'
      { buckets    := bs'
        totalCount := st.totalCount - (bm.size - bm'.size)
        valueSum   := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries }
    | none => st

/-- Helper: inserting a fresh key into a `BoundedMap` with `m.size < maxCap` increases its
    `size` by exactly `1`. -/
private theorem insertEntries_fresh_length (k v : U64) :
    ∀ xs : List (U64 × U64),
      BoundedMap.lookupEntries u64Order k xs = none →
      (BoundedMap.insertEntries u64Order k v xs).1.length = xs.length + 1 ∧
      (BoundedMap.insertEntries u64Order k v xs).2 = false
  | [], _ => by simp [BoundedMap.insertEntries]
  | (k1, v1) :: rest, hlu => by
    unfold BoundedMap.lookupEntries at hlu
    unfold BoundedMap.insertEntries
    cases h1 : u64Order.lt k k1 with
    | true => simp
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hlu ⊢
      cases h2 : u64Order.lt k1 k with
      | true =>
        simp only [h2, ↓reduceIte] at hlu ⊢
        have ⟨hlen, hrep⟩ := insertEntries_fresh_length k v rest hlu
        exact ⟨congrArg Nat.succ hlen, hrep⟩
      | false =>
        simp [h2] at hlu

/-- Helper: removing an existing key from a `BoundedMap` decreases `size` by at most `bm.size`. -/
private theorem remove_size_le {maxCap : Nat} (m : BoundedMap U64 U64 u64Order maxCap) (k : U64) :
    (m.remove k).size ≤ m.size := by
  suffices ∀ xs : List (U64 × U64), (BoundedMap.removeEntries u64Order k xs).length ≤ xs.length from
    this m.entries
  intro xs
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    rcases p with ⟨k1, v1⟩
    unfold BoundedMap.removeEntries
    cases u64Order.lt k k1 with
    | true => exact Nat.le_refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases u64Order.lt k1 k with
      | true => simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih
      | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

/-- Helper: `bucketEntriesValSum (bs b).entries ≤ sumBucketValues bs`. -/
private theorem bucketValSum_le_total {maxCap : Nat}
    (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap) (b : Fin 16) :
    bucketEntriesValSum (bs b).entries ≤ sumBucketValues bs := by
  have h := sumBucketValues_setBucket bs b BoundedMap.empty
  have hempty : bucketEntriesValSum (BoundedMap.empty : BoundedMap U64 U64 u64Order maxCap).entries = 0 := rfl
  rw [hempty, Nat.add_zero] at h
  omega

/-- Helper: `(bs b).size ≤ sumBucketSizes bs`. -/
private theorem bucketSize_le_total {maxCap : Nat}
    (bs : Fin 16 → BoundedMap U64 U64 u64Order maxCap) (b : Fin 16) :
    (bs b).size ≤ sumBucketSizes bs := by
  have h := sumBucketSizes_setBucket bs b BoundedMap.empty
  have hempty : (BoundedMap.empty : BoundedMap U64 U64 u64Order maxCap).size = 0 := rfl
  rw [hempty, Nat.add_zero] at h
  omega

/-- Helper: `BucketInv` is preserved by `bucketApplyOp`, AND `bucketLookup` matches
    `applyLogicalMapOp (absHashedBuckets st) op` at every key! -/
private theorem bucketApplyOp_spec {maxCap : Nat}
    (st : HashedBucketState maxCap) (op : MapDeltaOp U64 U64) (hinv : BucketInv st) :
    BucketInv (bucketApplyOp st op) ∧
    absHashedBuckets (bucketApplyOp st op) = applyLogicalMapOp (absHashedBuckets st) op := by
  obtain ⟨hpart, hcap, hcnt, hvsum⟩ := hinv
  have hinvOrig : BucketInv st := ⟨hpart, hcap, hcnt, hvsum⟩
  cases op with
  | put k v =>
    unfold bucketApplyOp
    dsimp only
    let b := bucketIdx k
    let bm := st.buckets b
    cases hlu : (st.buckets (bucketIdx k)).lookup k with
    | some oldV =>
      obtain ⟨bm', hins, hsizeEq, hluSelf⟩ := BoundedMap.insert_overwrite_at_cap bm k oldV v hlu
      have hins' : (st.buckets (bucketIdx k)).insert k v = .ok bm' := hins
      rw [hins']
      dsimp only
      have hszSet := sumBucketSizes_setBucket st.buckets b bm'
      have hvsSet := sumBucketValues_setBucket st.buckets b bm'
      have hvLe := bucketValSum_le_total st.buckets b
      have hszEq : sumBucketSizes (setBucket st.buckets b bm') = sumBucketSizes st.buckets := by
        change sumBucketSizes (setBucket st.buckets b bm') + bm.size = sumBucketSizes st.buckets + bm'.size at hszSet
        omega
      have hpart' : ∀ (b1 : Fin 16) (k1 v1 : U64),
          (setBucket st.buckets b bm' b1).lookup k1 = some v1 → bucketIdx k1 = b1 := by
        intro b1 k1 v1 h1
        by_cases hb1 : b1 = b
        · subst hb1
          simp only [setBucket, ↓reduceIte] at h1
          by_cases hk1 : k1 = k
          · subst hk1; rfl
          · rw [BoundedMap.insert_lookup_other hins hk1] at h1
            exact hpart b k1 v1 h1
        · simp only [setBucket, hb1, ↓reduceIte] at h1
          exact hpart b1 k1 v1 h1
      have hinv' : BucketInv
          { buckets := setBucket st.buckets b bm'
            totalCount := st.totalCount
            valueSum := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries } := by
        refine ⟨hpart', ?_, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only
          change sumBucketValues (setBucket st.buckets b bm') + bucketEntriesValSum bm.entries =
            sumBucketValues st.buckets + bucketEntriesValSum bm'.entries at hvsSet
          change bucketEntriesValSum bm.entries ≤ sumBucketValues st.buckets at hvLe
          omega
      refine ⟨hinv', boundedMap_ext_of_lookup_eq fun k' => ?_⟩
      change (absHashedBuckets
          { buckets := setBucket st.buckets b bm'
            totalCount := st.totalCount
            valueSum := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries }).lookup k' = _
      rw [absHashedBuckets_lookup _ hinv' k']
      have habsOld : (absHashedBuckets st).lookup k = some oldV := by
        rw [absHashedBuckets_lookup st hinvOrig k]; exact hlu
      obtain ⟨mAbs', hinsAbs, _, hluAbsSelf⟩ :=
        BoundedMap.insert_overwrite_at_cap (absHashedBuckets st) k oldV v habsOld
      simp only [applyLogicalMapOp, hinsAbs]
      by_cases hk' : k' = k
      · subst hk'
        simp [bucketLookup, b, setBucket, hluSelf, hluAbsSelf]
      · rw [BoundedMap.insert_lookup_other hinsAbs hk', absHashedBuckets_lookup st hinvOrig k']
        unfold bucketLookup
        by_cases hb' : bucketIdx k' = b
        · simp only [setBucket, hb', ↓reduceIte]
          exact BoundedMap.insert_lookup_other hins hk'
        · simp [setBucket, hb']
    | none =>
      by_cases hlt : st.totalCount < maxCap
      · simp only [hlt, ↓reduceIte]
        have hbmLt : bm.size < maxCap := by
          have := bucketSize_le_total st.buckets b
          change bm.size ≤ sumBucketSizes st.buckets at this
          omega
        have ⟨hfreshLen, hfreshRep⟩ := insertEntries_fresh_length k v bm.entries hlu
        obtain ⟨bm', hins, _⟩ := boundedMap_insert_of_lt_cap bm k v hbmLt
        have hbm'Size : bm'.size = bm.size + 1 := by
          have hinsCopy := hins
          unfold BoundedMap.insert at hinsCopy
          have hlt' : bm.entries.length < maxCap := hbmLt
          simp only [hfreshRep, Bool.false_eq_true, ↓reduceDIte, hlt', Except.ok.injEq] at hinsCopy
          rw [← hinsCopy]
          exact hfreshLen
        have hins' : (st.buckets (bucketIdx k)).insert k v = .ok bm' := hins
        rw [hins']
        dsimp only
        have hszSet := sumBucketSizes_setBucket st.buckets b bm'
        have hvsSet := sumBucketValues_setBucket st.buckets b bm'
        have hvLe := bucketValSum_le_total st.buckets b
        have hszEq : sumBucketSizes (setBucket st.buckets b bm') = sumBucketSizes st.buckets + 1 := by
          change sumBucketSizes (setBucket st.buckets b bm') + bm.size = sumBucketSizes st.buckets + bm'.size at hszSet
          omega
        have hpart' : ∀ (b1 : Fin 16) (k1 v1 : U64),
            (setBucket st.buckets b bm' b1).lookup k1 = some v1 → bucketIdx k1 = b1 := by
          intro b1 k1 v1 h1
          by_cases hb1 : b1 = b
          · subst hb1
            simp only [setBucket, ↓reduceIte] at h1
            by_cases hk1 : k1 = k
            · subst hk1; rfl
            · rw [BoundedMap.insert_lookup_other hins hk1] at h1
              exact hpart b k1 v1 h1
          · simp only [setBucket, hb1, ↓reduceIte] at h1
            exact hpart b1 k1 v1 h1
        have hinv' : BucketInv
            { buckets := setBucket st.buckets b bm'
              totalCount := st.totalCount + 1
              valueSum := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries } := by
          refine ⟨hpart', ?_, ?_, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only
            change sumBucketValues (setBucket st.buckets b bm') + bucketEntriesValSum bm.entries =
              sumBucketValues st.buckets + bucketEntriesValSum bm'.entries at hvsSet
            change bucketEntriesValSum bm.entries ≤ sumBucketValues st.buckets at hvLe
            omega
        -- Abstract map size equals `sumBucketSizes st.buckets` (`< maxCap`)
        have habsSizeLe : (absHashedBuckets st).size ≤ sumBucketSizes st.buckets := by
          suffices ∀ (xs : List (U64 × U64)) (acc : BoundedMap U64 U64 u64Order maxCap),
              acc.size + xs.length ≤ maxCap →
              (foldInsertEntries acc xs).size ≤ acc.size + xs.length by
            have h0 := this (allBucketsEntries st.buckets) BoundedMap.empty (by
              simpa [BoundedMap.empty, BoundedMap.size, sumBucketSizes] using hcap)
            simpa [absHashedBuckets, BoundedMap.empty, BoundedMap.size, sumBucketSizes] using h0
          intro xs
          induction xs with
          | nil => intro acc _; exact Nat.le_refl _
          | cons p rest ih =>
            intro acc hle
            rcases p with ⟨kp, vp⟩
            have hltAcc : acc.size < maxCap := by simp only [List.length_cons] at hle; omega
            obtain ⟨acc', hinsAcc, hszAcc⟩ := boundedMap_insert_of_lt_cap acc kp vp hltAcc
            simp only [foldInsertEntries, hinsAcc]
            have hrec := ih acc' (by simp only [List.length_cons] at hle; omega)
            simp only [List.length_cons]
            omega
        have habsLt : (absHashedBuckets st).size < maxCap := by omega
        obtain ⟨mAbs', hinsAbs, _⟩ := boundedMap_insert_of_lt_cap (absHashedBuckets st) k v habsLt
        refine ⟨hinv', boundedMap_ext_of_lookup_eq fun k' => ?_⟩
        change (absHashedBuckets
            { buckets := setBucket st.buckets b bm'
              totalCount := st.totalCount + 1
              valueSum := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries }).lookup k' = _
        rw [absHashedBuckets_lookup _ hinv' k']
        simp only [applyLogicalMapOp, hinsAbs]
        by_cases hk' : k' = k
        · subst hk'
          simp [bucketLookup, b, setBucket, BoundedMap.insert_lookup_self hins,
                BoundedMap.insert_lookup_self hinsAbs]
        · rw [BoundedMap.insert_lookup_other hinsAbs hk', absHashedBuckets_lookup st hinvOrig k']
          unfold bucketLookup
          by_cases hb' : bucketIdx k' = b
          · simp only [setBucket, hb', ↓reduceIte]
            exact BoundedMap.insert_lookup_other hins hk'
          · simp [setBucket, hb']
      · -- Map is full on fresh key: both bucket impl and logical map leave state unchanged!
        simp only [hlt, ↓reduceIte]
        have hfullCount : sumBucketSizes st.buckets = maxCap := by omega
        -- Prove `(absHashedBuckets st).size = maxCap` via cardinality injection from `allBucketsEntries`
        have habsFull : (absHashedBuckets st).size = maxCap := by
          have hsub : ∀ p ∈ allBucketsEntries st.buckets, p ∈ (absHashedBuckets st).entries := by
            intro p hp
            rcases p with ⟨kp, vp⟩
            obtain ⟨b1, _, hmem1⟩ := List.mem_flatMap.mp hp
            have hlu1 : (st.buckets b1).lookup kp = some vp :=
              ((st.buckets b1).lookup_some_iff_mem kp vp).mpr hmem1
            have hb1 : bucketIdx kp = b1 := hpart b1 kp vp hlu1
            have hluAbs : (absHashedBuckets st).lookup kp = some vp := by
              rw [absHashedBuckets_lookup st hinvOrig kp]
              unfold bucketLookup; rw [hb1, hlu1]
            exact ((absHashedBuckets st).lookup_some_iff_mem kp vp).mp hluAbs
          have hlenLe : (allBucketsEntries st.buckets).length ≤ (absHashedBuckets st).entries.length := by
            have hsubK : ((allBucketsEntries st.buckets).map Prod.fst).Subset
                ((absHashedBuckets st).entries.map Prod.fst) := by
              intro k1 hk1
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk1
              exact List.mem_map.mpr ⟨p, hsub p hp, rfl⟩
            have hndK := allBucketsEntries_nodup st.buckets hpart
            have hcard : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
                l1.Nodup → l1.Subset l2 → l1.length ≤ l2.length := by
              intro α _ l1
              induction l1 with
              | nil => intro _ _ _; exact Nat.zero_le _
              | cons a t ih =>
                intro l2 hnd1 hsub1
                rw [List.nodup_cons] at hnd1
                have haIn : a ∈ l2 := hsub1 (List.Mem.head _)
                have htSub : t.Subset (l2.erase a) := by
                  intro x hx
                  have hne : x ≠ a := fun heq => hnd1.1 (heq ▸ hx)
                  exact (List.mem_erase_of_ne hne).mpr (hsub1 (List.Mem.tail _ hx))
                have hrec := ih (l2.erase a) hnd1.2 htSub
                have hlenErase : (l2.erase a).length + 1 = l2.length := by
                  rw [List.length_erase_of_mem haIn]
                  have hpos : 0 < l2.length := List.length_pos_of_mem haIn
                  omega
                simp only [List.length_cons]
                omega
            have hlenMaps := hcard _ _ hndK hsubK
            simpa only [List.length_map] using hlenMaps
          have hcapAbs := (absHashedBuckets st).capOk
          unfold BoundedMap.size sumBucketSizes at *
          omega
        have habsNone : (absHashedBuckets st).lookup k = none := by
          rw [absHashedBuckets_lookup st hinvOrig k]; exact hlu
        have hfullRej := BoundedMap.insert_full_rejects (absHashedBuckets st) k v habsFull habsNone
        exact ⟨hinvOrig, by simp [applyLogicalMapOp, hfullRej]⟩
  | del k =>
    unfold bucketApplyOp
    dsimp only
    let b := bucketIdx k
    let bm := st.buckets b
    cases hlu : (st.buckets (bucketIdx k)).lookup k with
    | none =>
      refine ⟨hinvOrig, boundedMap_ext_of_lookup_eq fun k' => ?_⟩
      simp only [applyLogicalMapOp]
      by_cases hk' : k' = k
      · subst k'
        rw [BoundedMap.remove_lookup_self, absHashedBuckets_lookup st hinvOrig k]
        exact hlu
      · rw [BoundedMap.remove_lookup_other _ _ _ hk']
    | some _ =>
      let bm' := bm.remove k
      have hszSet := sumBucketSizes_setBucket st.buckets b bm'
      have hvsSet := sumBucketValues_setBucket st.buckets b bm'
      have hvLe := bucketValSum_le_total st.buckets b
      have hbmLe := remove_size_le bm k
      have hszLe := bucketSize_le_total st.buckets b
      have hpart' : ∀ (b1 : Fin 16) (k1 v1 : U64),
          (setBucket st.buckets b bm' b1).lookup k1 = some v1 → bucketIdx k1 = b1 := by
        intro b1 k1 v1 h1
        by_cases hb1 : b1 = b
        · subst hb1
          simp only [setBucket, ↓reduceIte] at h1
          by_cases hk1 : k1 = k
          · subst k1
            simp [bm', BoundedMap.remove_lookup_self] at h1
          · rw [BoundedMap.remove_lookup_other bm k k1 hk1] at h1
            exact hpart b k1 v1 h1
        · simp only [setBucket, hb1, ↓reduceIte] at h1
          exact hpart b1 k1 v1 h1
      have hinv' : BucketInv
          { buckets := setBucket st.buckets b bm'
            totalCount := st.totalCount - (bm.size - bm'.size)
            valueSum := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries } := by
        refine ⟨hpart', ?_, ?_, ?_⟩
        · dsimp only
          change sumBucketSizes (setBucket st.buckets b bm') + bm.size = sumBucketSizes st.buckets + bm'.size at hszSet
          change bm'.size ≤ bm.size at hbmLe
          omega
        · dsimp only
          change sumBucketSizes (setBucket st.buckets b bm') + bm.size = sumBucketSizes st.buckets + bm'.size at hszSet
          change bm.size ≤ sumBucketSizes st.buckets at hszLe
          change bm'.size ≤ bm.size at hbmLe
          omega
        · dsimp only
          change sumBucketValues (setBucket st.buckets b bm') + bucketEntriesValSum bm.entries =
            sumBucketValues st.buckets + bucketEntriesValSum bm'.entries at hvsSet
          change bucketEntriesValSum bm.entries ≤ sumBucketValues st.buckets at hvLe
          omega
      refine ⟨hinv', boundedMap_ext_of_lookup_eq fun k' => ?_⟩
      change (absHashedBuckets
          { buckets := setBucket st.buckets b bm'
            totalCount := st.totalCount - (bm.size - bm'.size)
            valueSum := st.valueSum - bucketEntriesValSum bm.entries + bucketEntriesValSum bm'.entries }).lookup k' = _
      rw [absHashedBuckets_lookup _ hinv' k']
      simp only [applyLogicalMapOp]
      by_cases hk' : k' = k
      · subst k'
        simp [bucketLookup, b, setBucket, bm', BoundedMap.remove_lookup_self]
      · rw [BoundedMap.remove_lookup_other _ _ _ hk', absHashedBuckets_lookup st hinvOrig k']
        unfold bucketLookup
        by_cases hb' : bucketIdx k' = b
        · simp only [setBucket, hb', ↓reduceIte]
          exact BoundedMap.remove_lookup_other bm k k' hk'
        · simp [setBucket, hb']

/-- Empty 16-bucket resident state. -/
def initHashedBuckets (maxCap : Nat) : HashedBucketState maxCap where
  buckets    := fun _ => BoundedMap.empty
  totalCount := 0
  valueSum   := 0

theorem initHashedBuckets_inv (maxCap : Nat) : BucketInv (initHashedBuckets maxCap) := by
  refine ⟨fun _ _ _ h => (by cases h), ?_, rfl, rfl⟩
  have hnil : allBucketsEntries (initHashedBuckets maxCap).buckets = [] := rfl
  simp [sumBucketSizes, hnil]

/-- Rebuild a fresh 16-bucket indexed resident state from a canonical sorted `BoundedMap`
    during canonical checkpoint import! -/
def importIntoHashedBuckets {maxCap : Nat} (m : BoundedMap U64 U64 u64Order maxCap) :
    HashedBucketState maxCap :=
  m.entries.foldl (fun st p => bucketApplyOp st (.put p.1 p.2)) (initHashedBuckets maxCap)

private theorem foldl_bucketApplyOp_put_spec {maxCap : Nat}
    (xs : List (U64 × U64)) (st : HashedBucketState maxCap) (hinv : BucketInv st) :
    let st' := xs.foldl (fun acc p => bucketApplyOp acc (.put p.1 p.2)) st
    BucketInv st' ∧ absHashedBuckets st' = foldInsertEntries (absHashedBuckets st) xs := by
  induction xs generalizing st with
  | nil => exact ⟨hinv, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.foldl_cons, foldInsertEntries]
    have ⟨hinv1, habs1⟩ := bucketApplyOp_spec st (.put k v) hinv
    have ⟨hinv2, habs2⟩ := ih (bucketApplyOp st (.put k v)) hinv1
    refine ⟨hinv2, ?_⟩
    rw [habs2, habs1]
    cases hins : (absHashedBuckets st).insert k v with
    | ok m' => simp [applyLogicalMapOp, hins]
    | error e => simp [applyLogicalMapOp, hins]

theorem importIntoHashedBuckets_spec {maxCap : Nat} (m : BoundedMap U64 U64 u64Order maxCap) :
    BucketInv (importIntoHashedBuckets m) ∧ absHashedBuckets (importIntoHashedBuckets m) = m := by
  have ⟨hinv, habs⟩ := foldl_bucketApplyOp_put_spec m.entries (initHashedBuckets maxCap)
    (initHashedBuckets_inv maxCap)
  refine ⟨hinv, ?_⟩
  unfold importIntoHashedBuckets
  rw [habs]
  have hinitAbs : absHashedBuckets (initHashedBuckets maxCap) = BoundedMap.empty := rfl
  rw [hinitAbs]
  apply boundedMap_ext_of_lookup_eq
  intro k
  have hcap0 : (BoundedMap.empty : BoundedMap U64 U64 u64Order maxCap).size + m.entries.length ≤ maxCap := by
    simpa [BoundedMap.empty, BoundedMap.size] using m.capOk
  rw [foldInsertEntries_lookup m.entries BoundedMap.empty hcap0 m.keys_nodup k]
  cases hfind : m.entries.find? (fun p => p.1 == k) with
  | some p =>
    rcases p with ⟨k1, v1⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    have hkEq : k1 = k := beq_iff_eq.mp hpred
    subst hkEq
    exact ((m.lookup_some_iff_mem k1 v1).mpr hmem).symm
  | none =>
    have hnone := List.find?_eq_none.mp hfind
    have hempty : (BoundedMap.empty : BoundedMap U64 U64 u64Order maxCap).lookup k = none := rfl
    rw [hempty]
    cases hlu : m.lookup k with
    | none => rfl
    | some v =>
      have hmem := (m.lookup_some_iff_mem k v).mp hlu
      have hne := hnone (k, v) hmem
      simp at hne

def hashedBucketImpl (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ResidentImpl (BoundedMap U64 U64 u64Order maxCap) (HashedBucketState maxCap)
      (MapDeltaOp U64 U64) (MapDeltaOp U64 U64) MapAuditEff where
  implDigest       := HASHED_BUCKET_IMPL_DIGEST
  schemaVersion    := KEYED_MAP_SCHEMA_VERSION
  maxDeltaBytes    := KEYED_MAP_MAX_DELTA_BYTES
  initRes          := initHashedBuckets maxCap
  resInv           := BucketInv
  abs              := absHashedBuckets
  logicalOpOf      := id
  applyDelta       := fun st d => bucketApplyOp st d.deltaPayload
  exportCheckpoint := fun st epoch seq outbox =>
    { schemaVersion := KEYED_MAP_SCHEMA_VERSION
      epoch         := epoch
      seq           := seq
      payload       := (keyedMapCodec maxCap hcap32).encode (absHashedBuckets st)
      outbox        := outbox
      checksumOk    := true }
  importCheckpoint := fun cp =>
    if cp.schemaVersion == KEYED_MAP_SCHEMA_VERSION && cp.checksumOk then
      match (keyedMapCodec maxCap hcap32).decode cp.payload with
      | some m => some (importIntoHashedBuckets m)
      | none   => none
    else
      none

/-- Positive #1B: 16-bucket `hashedBucketImpl` satisfies `ResidentDeltaRefines` for ANY
    `maxCap < 2^32` (covering `256`, `4096`, `65536`) against the IDENTICAL logical machine! -/
theorem pos_hashedBucket_refines (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ResidentDeltaRefines (keyedMapLogicalMachine maxCap hcap32) (hashedBucketImpl maxCap hcap32) where
  schema_match            := rfl
  init_inv                := initHashedBuckets_inv maxCap
  init_abs                := rfl
  abs_inv                 := fun _ _ => trivial
  delta_inv               := fun st _ _ d hinv _ => (bucketApplyOp_spec st d.deltaPayload hinv).1
  delta_commutes_with_abs := fun st _ _ d hinv _ => (bucketApplyOp_spec st d.deltaPayload hinv).2
  export_spec             := fun _ _ _ _ _ => rfl
  import_spec             := fun cp hsch hck s hdec _ => by
    have ⟨hinv, habs⟩ := importIntoHashedBuckets_spec s
    refine ⟨importIntoHashedBuckets s, ?_, hinv, habs⟩
    dsimp only [keyedMapLogicalMachine] at hsch hdec
    dsimp only [keyedMapCodec] at hsch
    unfold hashedBucketImpl
    simp only [hsch, beq_self_eq_true, hck, Bool.and_self, ↓reduceIte, hdec]
  import_rejects_bad      := fun cp hbad => by
    unfold hashedBucketImpl
    rcases hbad with hsch | hck | hdec
    · have hne : (cp.schemaVersion == KEYED_MAP_SCHEMA_VERSION) = false := beq_false_of_ne hsch
      simp [hne]
    · simp [hck]
    · dsimp only [keyedMapLogicalMachine] at hdec
      cases h1 : (cp.schemaVersion == KEYED_MAP_SCHEMA_VERSION && cp.checksumOk) with
      | false => simp [h1]
      | true  => simp [h1, hdec]

/-! ============================================================================
    3. Positive Tests: Cross-Impl Migration, Replay, Compaction, Cuts, Scaling,
       Secret Isolation, and `CrashRecoveryRefines` Bridge
    ============================================================================ -/

/-- Validated delta constructor for any keyed map `ResidentImpl`. -/
def mkKeyedDelta (implDigest : String) (epoch curSeq : Nat) (op : MapDeltaOp U64 U64) :
    DeltaRecord (MapDeltaOp U64 U64) MapAuditEff where
  schemaVersion  := KEYED_MAP_SCHEMA_VERSION
  implDigest     := implDigest
  epoch          := epoch
  seq            := curSeq + 1
  deltaPayload   := op
  payloadBytes   := encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch (curSeq + 1) op
  outboxEffects  := mapOpEffects op
  checksumOk     := true
  completeRecord := true

theorem mkKeyedDelta_valid (implDigest : String) (epoch curSeq : Nat) (op : MapDeltaOp U64 U64) :
    DeltaValid KEYED_MAP_SCHEMA_VERSION implDigest epoch curSeq KEYED_MAP_MAX_DELTA_BYTES
      (mkKeyedDelta implDigest epoch curSeq op) :=
  ⟨rfl, rfl, rfl, rfl,
   mapDelta_size_bound u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch (curSeq + 1) op,
   rfl, rfl⟩

/-- Concrete delta sequence: `put(7, 100)`, `put(23, 200)` (same hash bucket as 7!),
    `put(42, 300)`, overwrite `put(7, 150)`, `del(23)`. -/
def sampleOps : List (MapDeltaOp U64 U64) :=
  [.put 7#64 100#64, .put 23#64 200#64, .put 42#64 300#64, .put 7#64 150#64, .del 23#64]

def sampleDeltas (implDigest : String) (epoch : Nat) :
    List (DeltaRecord (MapDeltaOp U64 U64) MapAuditEff) :=
  [ mkKeyedDelta implDigest epoch 0 (.put 7#64 100#64)
  , mkKeyedDelta implDigest epoch 1 (.put 23#64 200#64)
  , mkKeyedDelta implDigest epoch 2 (.put 42#64 300#64)
  , mkKeyedDelta implDigest epoch 3 (.put 7#64 150#64)
  , mkKeyedDelta implDigest epoch 4 (.del 23#64) ]

def truncatedTrailingDelta (implDigest : String) (epoch seq : Nat) :
    DeltaRecord (MapDeltaOp U64 U64) MapAuditEff :=
  { mkKeyedDelta implDigest epoch seq (.put 99#64 999#64) with
    completeRecord := false }

/-- Positive #2: Two-way cross-implementation checkpoint migration
    `sortedListImpl -> checkpoint -> hashedBucketImpl -> checkpoint -> sortedListImpl`
    for ANY `maxCap < 2^32` (distinct implementations `SORTED_LIST_IMPL_DIGEST ≠ HASHED_BUCKET_IMPL_DIGEST`). -/
theorem pos_cross_impl_two_way_migration (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32)
    (res1 : SortedResState maxCap) (hinv1 : SortedResState.inv res1)
    (epoch seq : Nat) (outbox : List MapAuditEff) :
    SORTED_LIST_IMPL_DIGEST ≠ HASHED_BUCKET_IMPL_DIGEST ∧
    ∃ res2 res1',
      (hashedBucketImpl maxCap hcap32).importCheckpoint
        ((sortedListImpl maxCap hcap32).exportCheckpoint res1 epoch seq outbox) = some res2 ∧
      (sortedListImpl maxCap hcap32).importCheckpoint
        ((hashedBucketImpl maxCap hcap32).exportCheckpoint res2 epoch seq outbox) = some res1' ∧
      BucketInv res2 ∧
      SortedResState.inv res1' ∧
      absHashedBuckets res2 = res1.map ∧
      res1'.map = res1.map :=
  ⟨by decide,
   ResidentDeltaRefines.cross_impl_two_way_migration
     (pos_sortedList_refines maxCap hcap32)
     (pos_hashedBucket_refines maxCap hcap32)
     res1 hinv1 epoch seq outbox⟩

/-- Positive #3: Concrete delta replay, compaction, and post-compaction continuation on
    `hashedBucketImpl 256` (including hash collision keys `7` and `23` in bucket 7). -/
theorem pos_delta_replay_and_compaction :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := hashedBucketImpl 256 h256
    let lm := keyedMapLogicalMachine 256 h256
    let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
    let store0 : DurableLogStore (MapDeltaOp U64 U64) MapAuditEff :=
      { checkpoint := cp0, deltas := sampleDeltas HASHED_BUCKET_IMPL_DIGEST 1 }
    let postOp := MapDeltaOp.put 100#64 555#64
    let postDeltas := [mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp]
    ∃ rec0 compacted recComp recPostUncomp recPostComp,
      recoverStore ri store0 = .ok rec0 ∧
      compactStore ri store0 = .ok compacted ∧
      recoverStore ri compacted = .ok recComp ∧
      ri.abs recComp.state = ri.abs rec0.state ∧
      recComp.seq = 5 ∧
      (ri.abs rec0.state).lookup 7#64 = some 150#64 ∧
      (ri.abs rec0.state).lookup 23#64 = none ∧
      (ri.abs rec0.state).lookup 42#64 = some 300#64 ∧
      recoverStore ri { checkpoint := store0.checkpoint, deltas := store0.deltas ++ postDeltas } =
        .ok recPostUncomp ∧
      recoverStore ri { checkpoint := compacted.checkpoint, deltas := postDeltas } =
        .ok recPostComp ∧
      ri.abs recPostComp.state = ri.abs recPostUncomp.state ∧
      ri.abs recPostComp.state = applyLogicalOps lm lm.initLog (sampleOps ++ [postOp]) ∧
      recPostComp.seq = 6 := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := hashedBucketImpl 256 h256
  let lm := keyedMapLogicalMachine 256 h256
  let href := pos_hashedBucket_refines 256 h256
  let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
  let store0 : DurableLogStore (MapDeltaOp U64 U64) MapAuditEff :=
    { checkpoint := cp0, deltas := sampleDeltas HASHED_BUCKET_IMPL_DIGEST 1 }
  let postOp := MapDeltaOp.put 100#64 555#64
  let postDeltas := [mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp]
  have hrec0 : ∃ rec0, recoverStore ri store0 = .ok rec0 := by
    cases h : recoverStore ri store0 with
    | ok rec0 => exact ⟨rec0, rfl⟩
    | error e =>
      -- unreachable by evaluation on concrete sampleDeltas
      exfalso
      have hbad : (recoverStore ri store0).isOk = true := by decide
      rw [h] at hbad; cases hbad
  obtain ⟨rec0, hrec0⟩ := hrec0
  obtain ⟨compacted, recComp, hcompOk, hrecComp, _, habsComp, hseqComp, _⟩ :=
    href.compaction_preserves_abs store0 (fun _ _ => trivial) rec0 hrec0
  have hseq0 : rec0.seq = 5 := by
    have hcomm := href.replay_commutes_with_abs store0.deltas
    unfold recoverStore at hrec0
    cases himp : ri.importCheckpoint cp0 with
    | none => rw [himp] at hrec0; cases hrec0
    | some baseRes =>
      rw [himp] at hrec0
      have hinvB : ri.resInv baseRes := by
        obtain ⟨res', himp', hinv', _⟩ := href.checkpoint_roundtrip_abs ri.initRes href.init_inv 1 0 []
        rw [himp] at himp'; cases himp'; exact hinv'
      have ⟨_, _, hseq, _⟩ := hcomm baseRes 1 0 [] rec0 hinvB hrec0
      simpa [store0, sampleDeltas, mkKeyedDelta, stripTruncatedTail] using hseq
  have hlu7 : (ri.abs rec0.state).lookup 7#64 = some 150#64 := by
    have hcomm := href.replay_commutes_with_abs store0.deltas
    unfold recoverStore at hrec0
    cases himp : ri.importCheckpoint cp0 with
    | none => rw [himp] at hrec0; cases hrec0
    | some baseRes =>
      rw [himp] at hrec0
      obtain ⟨res', himp', hinv', habs'⟩ := href.checkpoint_roundtrip_abs ri.initRes href.init_inv 1 0 []
      rw [himp] at himp'; cases himp'
      have ⟨_, habsR, _, _⟩ := hcomm baseRes 1 0 [] rec0 hinv' hrec0
      rw [habsR, habs', href.init_abs]
      decide
  have hlu23 : (ri.abs rec0.state).lookup 23#64 = none := by
    have hcomm := href.replay_commutes_with_abs store0.deltas
    unfold recoverStore at hrec0
    cases himp : ri.importCheckpoint cp0 with
    | none => rw [himp] at hrec0; cases hrec0
    | some baseRes =>
      rw [himp] at hrec0
      obtain ⟨res', himp', hinv', habs'⟩ := href.checkpoint_roundtrip_abs ri.initRes href.init_inv 1 0 []
      rw [himp] at himp'; cases himp'
      have ⟨_, habsR, _, _⟩ := hcomm baseRes 1 0 [] rec0 hinv' hrec0
      rw [habsR, habs', href.init_abs]
      decide
  have hlu42 : (ri.abs rec0.state).lookup 42#64 = some 300#64 := by
    have hcomm := href.replay_commutes_with_abs store0.deltas
    unfold recoverStore at hrec0
    cases himp : ri.importCheckpoint cp0 with
    | none => rw [himp] at hrec0; cases hrec0
    | some baseRes =>
      rw [himp] at hrec0
      obtain ⟨res', himp', hinv', habs'⟩ := href.checkpoint_roundtrip_abs ri.initRes href.init_inv 1 0 []
      rw [himp] at himp'; cases himp'
      have ⟨_, habsR, _, _⟩ := hcomm baseRes 1 0 [] rec0 hinv' hrec0
      rw [habsR, habs', href.init_abs]
      decide
  have hStoreComp : ∀ d ∈ store0.deltas, d.completeRecord = true := by
    intro d hd
    simp only [store0, sampleDeltas, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hPostUncomp : ∃ recPostUncomp,
      recoverStore ri { checkpoint := store0.checkpoint, deltas := store0.deltas ++ postDeltas } =
        .ok recPostUncomp := by
    cases h : recoverStore ri { checkpoint := store0.checkpoint, deltas := store0.deltas ++ postDeltas } with
    | ok r => exact ⟨r, rfl⟩
    | error _ =>
      exfalso
      have hok : (recoverStore ri { checkpoint := store0.checkpoint, deltas := store0.deltas ++ postDeltas }).isOk = true := by
        decide
      rw [h] at hok; cases hok
  obtain ⟨recPostUncomp, hrecPostUncomp⟩ := hPostUncomp
  have hPostComp : ∃ recPostComp,
      recoverStore ri { checkpoint := compacted.checkpoint, deltas := postDeltas } = .ok recPostComp := by
    have hcompEq : compacted =
        { checkpoint := ri.exportCheckpoint rec0.state 1 rec0.seq rec0.outbox, deltas := [] } := by
      have hc := hcompOk
      unfold compactStore at hc
      have hrec0' : recoverStore (hashedBucketImpl 256 h256) store0 = Except.ok rec0 := hrec0
      rw [hrec0'] at hc
      cases hc
      rfl
    have hinv0 := href.recoverStore_inv store0 (fun _ _ => trivial) rec0 hrec0
    obtain ⟨resC, himpC, _, _⟩ := href.checkpoint_roundtrip_abs rec0.state hinv0 1 rec0.seq rec0.outbox
    have hcpExp := href.export_spec rec0.state 1 rec0.seq rec0.outbox hinv0
    have hdv : DeltaValid KEYED_MAP_SCHEMA_VERSION HASHED_BUCKET_IMPL_DIGEST 1 5 KEYED_MAP_MAX_DELTA_BYTES
        (mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp) :=
      mkKeyedDelta_valid HASHED_BUCKET_IMPL_DIGEST 1 5 postOp
    have hvalOk : validateDelta ri.schemaVersion ri.implDigest 1 5 ri.maxDeltaBytes
        (mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp) = .ok () :=
      (validateDelta_ok_iff _ _ _ _ _ _).mpr hdv
    refine ⟨{ state := ri.applyDelta resC (mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp)
              seq := 6
              outbox := rec0.outbox ++ mapOpEffects postOp }, ?_⟩
    unfold recoverStore
    rw [hcompEq]
    dsimp only
    rw [himpC, hcpExp]
    dsimp only [keyedMapLogicalMachine, keyedMapCodec]
    rw [hseq0]
    unfold replayDeltas replayDeltasAux
    have hcompP : (mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp).completeRecord = true := rfl
    rw [hcompP]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hvalOk]
    rfl
  obtain ⟨recPostComp, hrecPostComp⟩ := hPostComp
  have hcommPost := href.compaction_then_post_deltas_commutes store0 (fun _ _ => trivial)
    hStoreComp rec0 hrec0 postDeltas recPostUncomp recPostComp hrecPostUncomp
    (fun c hc => by rw [hcompOk] at hc; cases hc; exact hrecPostComp)
  have hPostAbsEq : ri.abs recPostUncomp.state = applyLogicalOps lm lm.initLog (sampleOps ++ [postOp]) := by
    unfold recoverStore at hrecPostUncomp
    cases himp : ri.importCheckpoint cp0 with
    | none => rw [himp] at hrecPostUncomp; cases hrecPostUncomp
    | some baseRes =>
      rw [himp] at hrecPostUncomp
      obtain ⟨res', himp', hinv', habs'⟩ := href.checkpoint_roundtrip_abs ri.initRes href.init_inv 1 0 []
      rw [himp] at himp'; cases himp'
      have ⟨_, habsR, _, _⟩ :=
        href.replay_commutes_with_abs (store0.deltas ++ postDeltas) baseRes 1 0 [] recPostUncomp hinv' hrecPostUncomp
      rw [habsR, habs', href.init_abs]
      rfl
  have hPostSeq : recPostUncomp.seq = 6 := by
    unfold recoverStore at hrecPostUncomp
    cases himp : ri.importCheckpoint cp0 with
    | none => rw [himp] at hrecPostUncomp; cases hrecPostUncomp
    | some baseRes =>
      rw [himp] at hrecPostUncomp
      obtain ⟨res', himp', hinv', _⟩ := href.checkpoint_roundtrip_abs ri.initRes href.init_inv 1 0 []
      rw [himp] at himp'; cases himp'
      have ⟨_, _, hseqR, _⟩ :=
        href.replay_commutes_with_abs (store0.deltas ++ postDeltas) baseRes 1 0 [] recPostUncomp hinv' hrecPostUncomp
      simpa [store0, sampleDeltas, postDeltas, mkKeyedDelta, stripTruncatedTail] using hseqR
  exact ⟨rec0, compacted, recComp, recPostUncomp, recPostComp,
    hrec0, hcompOk, hrecComp, habsComp, hseqComp.trans hseq0,
    hlu7, hlu23, hlu42, hrecPostUncomp, hrecPostComp,
    hcommPost.2.2.1, hcommPost.2.2.1.trans hPostAbsEq, hcommPost.2.2.2.1.trans hPostSeq⟩

/-- Positive #4: Interrupted compaction safety (BOTH pre-swap crash with corrupt partial
    staged checkpoint AND post-swap crash with empty log or trailing truncated delta). -/
theorem pos_interrupted_compaction_pre_and_post_swap :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := hashedBucketImpl 256 h256
    let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
    let oldStore : DurableLogStore (MapDeltaOp U64 U64) MapAuditEff :=
      { checkpoint := cp0, deltas := sampleDeltas HASHED_BUCKET_IMPL_DIGEST 1 }
    let corruptStagedCp : LogicalCheckpoint MapAuditEff :=
      { schemaVersion := KEYED_MAP_SCHEMA_VERSION, epoch := 1, seq := 5,
        payload := [0xFF, 0x00], outbox := [], checksumOk := false }
    let truncTail := truncatedTrailingDelta HASHED_BUCKET_IMPL_DIGEST 1 5
    ∃ rec0 compacted recPostEmpty recPostTrunc,
      recoverStore ri oldStore = .ok rec0 ∧
      recoverCompactionCut ri (.preSwap oldStore none) = .ok rec0 ∧
      recoverCompactionCut ri (.preSwap oldStore (some corruptStagedCp)) = .ok rec0 ∧
      compactStore ri oldStore = .ok compacted ∧
      recoverCompactionCut ri (.postSwap compacted.checkpoint []) = .ok recPostEmpty ∧
      recoverCompactionCut ri (.postSwap compacted.checkpoint [truncTail]) = .ok recPostTrunc ∧
      ri.abs recPostEmpty.state = ri.abs rec0.state ∧
      ri.abs recPostTrunc.state = ri.abs rec0.state ∧
      recPostEmpty.seq = rec0.seq ∧
      recPostTrunc.seq = rec0.seq ∧
      recPostEmpty.outbox = rec0.outbox ∧
      recPostTrunc.outbox = rec0.outbox := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := hashedBucketImpl 256 h256
  let href := pos_hashedBucket_refines 256 h256
  let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
  let oldStore : DurableLogStore (MapDeltaOp U64 U64) MapAuditEff :=
    { checkpoint := cp0, deltas := sampleDeltas HASHED_BUCKET_IMPL_DIGEST 1 }
  let corruptStagedCp : LogicalCheckpoint MapAuditEff :=
    { schemaVersion := KEYED_MAP_SCHEMA_VERSION, epoch := 1, seq := 5,
      payload := [0xFF, 0x00], outbox := [], checksumOk := false }
  let truncTail := truncatedTrailingDelta HASHED_BUCKET_IMPL_DIGEST 1 5
  have hrec0 : ∃ rec0, recoverStore ri oldStore = .ok rec0 := by
    cases h : recoverStore ri oldStore with
    | ok r => exact ⟨r, rfl⟩
    | error _ =>
      exfalso
      have hok : (recoverStore ri oldStore).isOk = true := by decide
      rw [h] at hok; cases hok
  obtain ⟨rec0, hrec0⟩ := hrec0
  obtain ⟨hpre, compacted, hcompOk, hpost⟩ :=
    href.interrupted_compaction_safe oldStore (fun _ _ => trivial) rec0 hrec0
  obtain ⟨recPostEmpty, hrecEmpty, _, habsE, hseqE, houtE⟩ := hpost [] (Or.inl rfl)
  obtain ⟨recPostTrunc, hrecTrunc, _, habsT, hseqT, houtT⟩ :=
    hpost [truncTail] (Or.inr ⟨truncTail, rfl, rfl⟩)
  exact ⟨rec0, compacted, recPostEmpty, recPostTrunc,
    hrec0, hpre none, hpre (some corruptStagedCp), hcompOk,
    hrecEmpty, hrecTrunc, habsE, habsT, hseqE, hseqT, houtE, houtT⟩

/-- Positive #5: Truncated final trailing record on crash cut is cleanly discarded while
    recovering the exact committed prefix. -/
theorem pos_truncated_trailing_record_recovery :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := sortedListImpl 256 h256
    let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
    let ds := sampleDeltas SORTED_LIST_IMPL_DIGEST 1
    let truncTail := truncatedTrailingDelta SORTED_LIST_IMPL_DIGEST 1 5
    ∃ rec0,
      recoverStore ri { checkpoint := cp0, deltas := ds } = .ok rec0 ∧
      recoverStore ri { checkpoint := cp0, deltas := ds ++ [truncTail] } = .ok rec0 := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := sortedListImpl 256 h256
  let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
  let ds := sampleDeltas SORTED_LIST_IMPL_DIGEST 1
  let truncTail := truncatedTrailingDelta SORTED_LIST_IMPL_DIGEST 1 5
  have hrec0 : ∃ rec0, recoverStore ri { checkpoint := cp0, deltas := ds } = .ok rec0 := by
    cases h : recoverStore ri { checkpoint := cp0, deltas := ds } with
    | ok r => exact ⟨r, rfl⟩
    | error _ =>
      exfalso
      have hok : (recoverStore ri { checkpoint := cp0, deltas := ds }).isOk = true := by decide
      rw [h] at hok; cases hok
  obtain ⟨rec0, hrec0⟩ := hrec0
  refine ⟨rec0, hrec0, ?_⟩
  have hcomp : ∀ d ∈ ds, d.completeRecord = true := by
    intro d hd
    simp only [ds, sampleDeltas, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold recoverStore at hrec0 ⊢
  cases himp : ri.importCheckpoint cp0 with
  | none => rw [himp] at hrec0; cases hrec0
  | some baseRes =>
    rw [himp] at hrec0
    exact replayDeltasAux_discards_truncated_tail ri.schemaVersion ri.implDigest
      cp0.epoch ri.maxDeltaBytes ri.applyDelta ds hcomp truncTail rfl
      baseRes cp0.seq cp0.outbox rec0 hrec0

/-- Positive #6: Constant-size single-key replacement delta (`29` bytes) across
    `N = 256, 4096, 65536` keys, establishing `DeltaSizeBounded` (scaling ratio `1× ≤ 4×`
    over `256×` map growth) + lossless delta codec round-trip. -/
theorem pos_constant_size_delta_scaling :
    -- 1. Universal `DeltaSizeBounded` with constant 29 B across all three scale capacities
    (∀ epoch seq : Nat,
      DeltaSizeBounded
        (fun (_ : BoundedMap U64 U64 u64Order 256) (op : MapDeltaOp U64 U64) =>
          encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq op) 29 ∧
      DeltaSizeBounded
        (fun (_ : BoundedMap U64 U64 u64Order 4096) (op : MapDeltaOp U64 U64) =>
          encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq op) 29 ∧
      DeltaSizeBounded
        (fun (_ : BoundedMap U64 U64 u64Order 65536) (op : MapDeltaOp U64 U64) =>
          encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq op) 29) ∧
    -- 2. Exact width 29 B for every `U64 → U64` single-key replacement, independent of N
    (∀ epoch seq (k v : U64),
      (encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq (.put k v)).length = 29) ∧
    -- 3. Lossless delta round-trip
    (∀ epoch seq (k v : U64), epoch < 2 ^ 32 → seq < 2 ^ 32 →
      decodeMapDeltaBytes u64WireCodec u64WireCodec
        (encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq (.put k v)) =
        some (KEYED_MAP_SCHEMA_VERSION, epoch, seq, .put k v)) ∧
    -- 4. Full checkpoint byte growth vs constant 29 B delta (256x map growth: 4,100 -> 65,540 -> 1,048,580 B)
    (4 + 16 * 256 = 4100 ∧ 4 + 16 * 4096 = 65540 ∧ 4 + 16 * 65536 = 1048580 ∧ 29 ≤ 4 * 29) := by
  refine ⟨fun epoch seq => ⟨?_, ?_, ?_⟩, ?_, ?_, by decide⟩
  · exact boundedMap_deltaSizeBounded u64WireCodec u64WireCodec u64Order 256 KEYED_MAP_SCHEMA_VERSION epoch seq
  · exact boundedMap_deltaSizeBounded u64WireCodec u64WireCodec u64Order 4096 KEYED_MAP_SCHEMA_VERSION epoch seq
  · exact boundedMap_deltaSizeBounded u64WireCodec u64WireCodec u64Order 65536 KEYED_MAP_SCHEMA_VERSION epoch seq
  · intro epoch seq k v
    exact mapDelta_u64_put_exact_bytes KEYED_MAP_SCHEMA_VERSION epoch seq k v
  · intro epoch seq k v hep hseq
    exact decodeMapDeltaBytes_encode u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq
      (by decide) hep hseq (.put k v)

/-- Positive #7: Secret-partitioned resident service with `0600`-isolated secret canary
    (`U64`), proved `ResidentSecretSafe`: public replies, outbox, deltas, checkpoints, and
    compaction frames are byte-for-byte invariant under arbitrary secret state changes! -/
def SECRET_CANARY_A : U64 := 0xDEADBEEFCAFEBABE#64
def SECRET_CANARY_B : U64 := 0x1111222233334444#64

def cleanPartitionedOps (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    PartitionedResidentOps
      (SortedResState maxCap) U64 (MapDeltaOp U64 U64) U64 (MapDeltaOp U64 U64) MapAuditEff :=
  ResidentSecretSafe.ofPubOnly
    (pubReply   := fun p op =>
      match op with
      | .put k _ => (p.map.lookup k).getD 0#64
      | .del k   => (p.map.lookup k).getD 0#64)
    (pubOutbox  := fun _ op => mapOpEffects op)
    (pubDelta   := fun _ op epoch seq => mkKeyedDelta SORTED_LIST_IMPL_DIGEST epoch seq op)
    (pubCp      := fun p epoch seq outbox =>
      (sortedListImpl maxCap hcap32).exportCheckpoint p epoch seq outbox)
    (pubCompact := fun p ds epoch seq outbox =>
      let ri := sortedListImpl maxCap hcap32
      let cp := ri.exportCheckpoint p epoch seq outbox
      match compactStore ri { checkpoint := cp, deltas := ds } with
      | .ok c    => .ok c.checkpoint
      | .error e => .error e)

theorem pos_resident_secret_safe (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ResidentSecretSafe (SortedResState.inv (maxCap := maxCap)) (cleanPartitionedOps maxCap hcap32) ∧
    (cleanPartitionedOps maxCap hcap32).compactPubFrame
      ⟨(sortedListImpl maxCap hcap32).initRes, SECRET_CANARY_A⟩
      (sampleDeltas SORTED_LIST_IMPL_DIGEST 1) 1 0 [] =
    (cleanPartitionedOps maxCap hcap32).compactPubFrame
      ⟨(sortedListImpl maxCap hcap32).initRes, SECRET_CANARY_B⟩
      (sampleDeltas SORTED_LIST_IMPL_DIGEST 1) 1 0 [] :=
  ⟨ResidentSecretSafe.ofPubOnly_safe _ _ _ _ _ _, rfl⟩

/-- Validated delta builders for BOTH `sortedListImpl` and `hashedBucketImpl`. -/
def sortedDeltaBuilder (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ValidDeltaBuilder (keyedMapLogicalMachine maxCap hcap32) (sortedListImpl maxCap hcap32) where
  mkDelta       := fun epoch curSeq _ op => mkKeyedDelta SORTED_LIST_IMPL_DIGEST epoch curSeq op
  mkDelta_valid := fun epoch curSeq _ op _ => mkKeyedDelta_valid SORTED_LIST_IMPL_DIGEST epoch curSeq op
  mkDelta_op    := fun _ _ _ _ => rfl
  mkDelta_eff   := fun _ _ _ _ _ => rfl

def hashedBucketDeltaBuilder (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    ValidDeltaBuilder (keyedMapLogicalMachine maxCap hcap32) (hashedBucketImpl maxCap hcap32) where
  mkDelta       := fun epoch curSeq _ op => mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST epoch curSeq op
  mkDelta_valid := fun epoch curSeq _ op _ => mkKeyedDelta_valid HASHED_BUCKET_IMPL_DIGEST epoch curSeq op
  mkDelta_op    := fun _ _ _ _ => rfl
  mkDelta_eff   := fun _ _ _ _ _ => rfl

/-- Positive #8: Direct lifting of BOTH `sortedListImpl` and `hashedBucketImpl` into
    `WrelaCore.Core.Refinement.CrashRecoveryRefines` (covering clean cuts, truncated trailing
    delta cuts, post-compaction cuts, and post-compaction truncated cuts)! -/
theorem pos_crash_recovery_refines_bridge (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32)
    (initEpoch : Nat) :
    CrashRecoveryRefines
      (residentRuntimeRel (sortedListImpl maxCap hcap32))
      (residentRuntimeContract (keyedMapLogicalMachine maxCap hcap32)
        (sortedListImpl maxCap hcap32) (sortedDeltaBuilder maxCap hcap32) initEpoch)
      (logicalRuntimeContract (keyedMapLogicalMachine maxCap hcap32) initEpoch)
      (residentDurableSystem (sortedListImpl maxCap hcap32))
      logicalDurableSystem ∧
    CrashRecoveryRefines
      (residentRuntimeRel (hashedBucketImpl maxCap hcap32))
      (residentRuntimeContract (keyedMapLogicalMachine maxCap hcap32)
        (hashedBucketImpl maxCap hcap32) (hashedBucketDeltaBuilder maxCap hcap32) initEpoch)
      (logicalRuntimeContract (keyedMapLogicalMachine maxCap hcap32) initEpoch)
      (residentDurableSystem (hashedBucketImpl maxCap hcap32))
      logicalDurableSystem :=
  ⟨residentDelta_to_crashRecoveryRefines (pos_sortedList_refines maxCap hcap32)
     (sortedDeltaBuilder maxCap hcap32) initEpoch,
   residentDelta_to_crashRecoveryRefines (pos_hashedBucket_refines maxCap hcap32)
     (hashedBucketDeltaBuilder maxCap hcap32) initEpoch⟩

/-! ============================================================================
    4. Negative Refutation Tests (`¬ ...`)
    ============================================================================ -/

/-- Negative #1: Reordered deltas `[seq=2, seq=1]` starting at `baseSeq = 0` are strictly
    rejected (`badSequence 1 2`). -/
theorem neg_reordered_delta_rejected :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := sortedListImpl 256 h256
    let d1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) -- seq = 1
    let d2 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 1 (.put 2#64 20#64) -- seq = 2
    (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d2, d1] = .ok r) ∧
    replayDeltas ri ri.initRes 1 0 [] [d2, d1] = .error (.badSequence 1 2) := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := sortedListImpl 256 h256
  let d1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64)
  let d2 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 1 (.put 2#64 20#64)
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hok⟩
    exact replayDeltasAux_rejects_bad_seq ri.schemaVersion ri.implDigest 1 0 ri.maxDeltaBytes
      ri.applyDelta ri.initRes [] d2 [d1] rfl (by decide) r hok
  · rfl

/-- Negative #2: Sequence gap `[seq=1, seq=3]` AND duplicate sequence `[seq=1, seq=1]`
    are strictly rejected. -/
theorem neg_seq_gap_and_dup_rejected :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := sortedListImpl 256 h256
    let d1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) -- seq = 1
    let d3 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 2 (.put 3#64 30#64) -- seq = 3
    (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1, d3] = .ok r) ∧
    (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1, d1] = .ok r) := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := sortedListImpl 256 h256
  let d1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64)
  let d3 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 2 (.put 3#64 30#64)
  constructor
  · rintro ⟨r, hok⟩
    have herr : replayDeltas ri ri.initRes 1 0 [] [d1, d3] = .error (.badSequence 2 3) := rfl
    rw [herr] at hok; cases hok
  · rintro ⟨r, hok⟩
    have herr : replayDeltas ri ri.initRes 1 0 [] [d1, d1] = .error (.badSequence 2 1) := rfl
    rw [herr] at hok; cases hok

/-- Negative #3: Delta from stale epoch `0` when active epoch is `1` is strictly rejected
    (`staleOrWrongEpoch 1 0`). -/
theorem neg_stale_epoch_delta_rejected :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := sortedListImpl 256 h256
    let dStale := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 0 0 (.put 1#64 10#64) -- epoch = 0
    (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [dStale] = .ok r) ∧
    replayDeltas ri ri.initRes 1 0 [] [dStale] = .error (.staleOrWrongEpoch 1 0) := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := sortedListImpl 256 h256
  let dStale := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 0 0 (.put 1#64 10#64)
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hok⟩
    exact replayDeltasAux_rejects_wrong_epoch ri.schemaVersion ri.implDigest 1 0 ri.maxDeltaBytes
      ri.applyDelta ri.initRes [] dStale [] rfl (by decide) r hok
  · rfl

/-- Negative #4: Loading private resume state produced by `sortedListImpl` (`impl1`) into
    `hashedBucketImpl` (`impl2`) is strictly rejected, AND replaying `impl1`'s deltas into
    `impl2` is strictly rejected! -/
theorem neg_wrong_impl_resume_rejected :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri1 := sortedListImpl 256 h256
    let ri2 := hashedBucketImpl 256 h256
    let privArt : PrivateResumeArtifact (SortedResState 256) :=
      { implDigest    := ri1.implDigest
        schemaVersion := ri1.schemaVersion
        epoch         := 1
        seq           := 0
        resident      := ri1.initRes }
    let dFromImpl1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 5#64 50#64)
    (¬ ∃ res, loadPrivateResume ri2.implDigest ri2.schemaVersion 1 privArt = .ok res) ∧
    loadPrivateResume ri2.implDigest ri2.schemaVersion 1 privArt =
      .error (.implMismatch HASHED_BUCKET_IMPL_DIGEST SORTED_LIST_IMPL_DIGEST) ∧
    (¬ ∃ r, replayDeltas ri2 ri2.initRes 1 0 [] [dFromImpl1] = .ok r) := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri1 := sortedListImpl 256 h256
  let ri2 := hashedBucketImpl 256 h256
  let privArt : PrivateResumeArtifact (SortedResState 256) :=
    { implDigest    := ri1.implDigest
      schemaVersion := ri1.schemaVersion
      epoch         := 1
      seq           := 0
      resident      := ri1.initRes }
  let dFromImpl1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 5#64 50#64)
  have hne : SORTED_LIST_IMPL_DIGEST ≠ HASHED_BUCKET_IMPL_DIGEST := by decide
  have herr := loadPrivateResume_rejects_wrong_impl ri2.implDigest ri2.schemaVersion 1 privArt hne
  refine ⟨?_, herr, ?_⟩
  · rintro ⟨res, hok⟩
    rw [herr] at hok; cases hok
  · rintro ⟨r, hok⟩
    exact replayDeltasAux_rejects_wrong_impl ri2.schemaVersion ri2.implDigest 1 0 ri2.maxDeltaBytes
      ri2.applyDelta ri2.initRes [] dFromImpl1 [] rfl hne r hok

/-- Negative #5: Mid-log corruption fails closed (BOTH a non-trailing truncated delta
    `[d1_trunc, d2]` AND a non-trailing corrupt-checksum delta `[d1_bad_cksum, d2]`) —
    proving ONLY a trailing truncated partial record is safely discarded on crash cut! -/
theorem neg_corrupt_mid_log_rejected :
    let h256 : 256 < 2 ^ 32 := by decide
    let ri := sortedListImpl 256 h256
    let d1Trunc : DeltaRecord (MapDeltaOp U64 U64) MapAuditEff :=
      { mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) with completeRecord := false }
    let d1BadCksum : DeltaRecord (MapDeltaOp U64 U64) MapAuditEff :=
      { mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) with checksumOk := false }
    let d2 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 1 (.put 2#64 20#64)
    (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1Trunc, d2] = .ok r) ∧
    replayDeltas ri ri.initRes 1 0 [] [d1Trunc, d2] = .error .truncatedMidLog ∧
    (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1BadCksum, d2] = .ok r) ∧
    replayDeltas ri ri.initRes 1 0 [] [d1BadCksum, d2] = .error .corruptChecksum := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := sortedListImpl 256 h256
  let d1Trunc : DeltaRecord (MapDeltaOp U64 U64) MapAuditEff :=
    { mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) with completeRecord := false }
  let d1BadCksum : DeltaRecord (MapDeltaOp U64 U64) MapAuditEff :=
    { mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) with checksumOk := false }
  let d2 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 1 (.put 2#64 20#64)
  refine ⟨?_, rfl, ?_, rfl⟩
  · rintro ⟨r, hok⟩
    exact replayDeltasAux_rejects_mid_log_truncated ri.schemaVersion ri.implDigest 1 0 ri.maxDeltaBytes
      ri.applyDelta ri.initRes [] d1Trunc d2 [] rfl r hok
  · rintro ⟨r, hok⟩
    exact replayDeltasAux_rejects_corrupt_checksum ri.schemaVersion ri.implDigest 1 0 ri.maxDeltaBytes
      ri.applyDelta ri.initRes [] d1BadCksum [d2] rfl rfl r hok

/-- Adversarial compaction operator that leaks the `0600`-isolated secret word into the
    public compaction checkpoint payload! -/
def leakyCompactionOps (maxCap : Nat) (hcap32 : maxCap < 2 ^ 32) :
    PartitionedResidentOps
      (SortedResState maxCap) U64 (MapDeltaOp U64 U64) U64 (MapDeltaOp U64 U64) MapAuditEff :=
  { cleanPartitionedOps maxCap hcap32 with
    compactPubFrame := fun st ds epoch seq outbox =>
      match (cleanPartitionedOps maxCap hcap32).compactPubFrame st ds epoch seq outbox with
      | .ok cp => .ok { cp with payload := cp.payload ++ u64WireCodec.encode st.secState }
      | .error e => .error e }

/-- Negative #6: Compaction frame leaking a secret word strictly violates `ResidentSecretSafe`! -/
theorem neg_secret_leak_in_compaction_rejected :
    let h256 : 256 < 2 ^ 32 := by decide
    ¬ ResidentSecretSafe (SortedResState.inv (maxCap := 256)) (leakyCompactionOps 256 h256) := by
  let h256 : 256 < 2 ^ 32 := by decide
  let ri := sortedListImpl 256 h256
  have hinv0 : SortedResState.inv (maxCap := 256) ri.initRes := rfl
  apply ResidentSecretSafe.forbids_compaction_leak
    (pubInv := SortedResState.inv (maxCap := 256))
    (ops := leakyCompactionOps 256 h256)
    (p := ri.initRes) (sec1 := SECRET_CANARY_A) (sec2 := SECRET_CANARY_B)
    (deltas := []) (epoch := 1) (seq := 0) (outbox := []) hinv0
  intro heq
  have hpay := congrArg (fun x => match x with | Except.ok cp => cp.payload | Except.error _ => []) heq
  exact absurd hpay (by decide)

/-! ============================================================================
    5. Unified Resident-Delta Sanity Bundle (Wired into `WrelaCI.All.wrela_all_sanity_check`)
    ============================================================================ -/

def ResidentDeltaSanityProp : Prop :=
  -- Positive checks
  (∀ maxCap (hcap32 : maxCap < 2 ^ 32),
    ResidentDeltaRefines (keyedMapLogicalMachine maxCap hcap32) (sortedListImpl maxCap hcap32) ∧
    ResidentDeltaRefines (keyedMapLogicalMachine maxCap hcap32) (hashedBucketImpl maxCap hcap32)) ∧
  (∀ maxCap (hcap32 : maxCap < 2 ^ 32) (res1 : SortedResState maxCap),
    SortedResState.inv res1 →
    ∀ epoch seq outbox,
      SORTED_LIST_IMPL_DIGEST ≠ HASHED_BUCKET_IMPL_DIGEST ∧
      ∃ res2 res1',
        (hashedBucketImpl maxCap hcap32).importCheckpoint
          ((sortedListImpl maxCap hcap32).exportCheckpoint res1 epoch seq outbox) = some res2 ∧
        (sortedListImpl maxCap hcap32).importCheckpoint
          ((hashedBucketImpl maxCap hcap32).exportCheckpoint res2 epoch seq outbox) = some res1' ∧
        BucketInv res2 ∧ SortedResState.inv res1' ∧
        absHashedBuckets res2 = res1.map ∧ res1'.map = res1.map) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := hashedBucketImpl 256 h256
   let lm := keyedMapLogicalMachine 256 h256
   let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
   let store0 : DurableLogStore (MapDeltaOp U64 U64) MapAuditEff :=
     { checkpoint := cp0, deltas := sampleDeltas HASHED_BUCKET_IMPL_DIGEST 1 }
   let postOp := MapDeltaOp.put 100#64 555#64
   let postDeltas := [mkKeyedDelta HASHED_BUCKET_IMPL_DIGEST 1 5 postOp]
   ∃ rec0 compacted recComp recPostUncomp recPostComp,
     recoverStore ri store0 = .ok rec0 ∧
     compactStore ri store0 = .ok compacted ∧
     recoverStore ri compacted = .ok recComp ∧
     ri.abs recComp.state = ri.abs rec0.state ∧
     recComp.seq = 5 ∧
     (ri.abs rec0.state).lookup 7#64 = some 150#64 ∧
     (ri.abs rec0.state).lookup 23#64 = none ∧
     (ri.abs rec0.state).lookup 42#64 = some 300#64 ∧
     recoverStore ri { checkpoint := store0.checkpoint, deltas := store0.deltas ++ postDeltas } =
       .ok recPostUncomp ∧
     recoverStore ri { checkpoint := compacted.checkpoint, deltas := postDeltas } =
       .ok recPostComp ∧
     ri.abs recPostComp.state = ri.abs recPostUncomp.state ∧
     ri.abs recPostComp.state = applyLogicalOps lm lm.initLog (sampleOps ++ [postOp]) ∧
     recPostComp.seq = 6) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := hashedBucketImpl 256 h256
   let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
   let oldStore : DurableLogStore (MapDeltaOp U64 U64) MapAuditEff :=
     { checkpoint := cp0, deltas := sampleDeltas HASHED_BUCKET_IMPL_DIGEST 1 }
   let corruptStagedCp : LogicalCheckpoint MapAuditEff :=
     { schemaVersion := KEYED_MAP_SCHEMA_VERSION, epoch := 1, seq := 5,
       payload := [0xFF, 0x00], outbox := [], checksumOk := false }
   let truncTail := truncatedTrailingDelta HASHED_BUCKET_IMPL_DIGEST 1 5
   ∃ rec0 compacted recPostEmpty recPostTrunc,
     recoverStore ri oldStore = .ok rec0 ∧
     recoverCompactionCut ri (.preSwap oldStore none) = .ok rec0 ∧
     recoverCompactionCut ri (.preSwap oldStore (some corruptStagedCp)) = .ok rec0 ∧
     compactStore ri oldStore = .ok compacted ∧
     recoverCompactionCut ri (.postSwap compacted.checkpoint []) = .ok recPostEmpty ∧
     recoverCompactionCut ri (.postSwap compacted.checkpoint [truncTail]) = .ok recPostTrunc ∧
     ri.abs recPostEmpty.state = ri.abs rec0.state ∧
     ri.abs recPostTrunc.state = ri.abs rec0.state ∧
     recPostEmpty.seq = rec0.seq ∧
     recPostTrunc.seq = rec0.seq ∧
     recPostEmpty.outbox = rec0.outbox ∧
     recPostTrunc.outbox = rec0.outbox) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := sortedListImpl 256 h256
   let cp0 := ri.exportCheckpoint ri.initRes 1 0 []
   let ds := sampleDeltas SORTED_LIST_IMPL_DIGEST 1
   let truncTail := truncatedTrailingDelta SORTED_LIST_IMPL_DIGEST 1 5
   ∃ rec0,
     recoverStore ri { checkpoint := cp0, deltas := ds } = .ok rec0 ∧
     recoverStore ri { checkpoint := cp0, deltas := ds ++ [truncTail] } = .ok rec0) ∧
  (∀ epoch seq : Nat,
    DeltaSizeBounded
      (fun (_ : BoundedMap U64 U64 u64Order 256) (op : MapDeltaOp U64 U64) =>
        encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq op) 29 ∧
    DeltaSizeBounded
      (fun (_ : BoundedMap U64 U64 u64Order 4096) (op : MapDeltaOp U64 U64) =>
        encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq op) 29 ∧
    DeltaSizeBounded
      (fun (_ : BoundedMap U64 U64 u64Order 65536) (op : MapDeltaOp U64 U64) =>
        encodeMapDeltaBytes u64WireCodec u64WireCodec KEYED_MAP_SCHEMA_VERSION epoch seq op) 29) ∧
  (∀ maxCap (hcap32 : maxCap < 2 ^ 32),
    ResidentSecretSafe (SortedResState.inv (maxCap := maxCap)) (cleanPartitionedOps maxCap hcap32)) ∧
  (∀ maxCap (hcap32 : maxCap < 2 ^ 32) initEpoch,
    CrashRecoveryRefines
      (residentRuntimeRel (sortedListImpl maxCap hcap32))
      (residentRuntimeContract (keyedMapLogicalMachine maxCap hcap32)
        (sortedListImpl maxCap hcap32) (sortedDeltaBuilder maxCap hcap32) initEpoch)
      (logicalRuntimeContract (keyedMapLogicalMachine maxCap hcap32) initEpoch)
      (residentDurableSystem (sortedListImpl maxCap hcap32))
      logicalDurableSystem ∧
    CrashRecoveryRefines
      (residentRuntimeRel (hashedBucketImpl maxCap hcap32))
      (residentRuntimeContract (keyedMapLogicalMachine maxCap hcap32)
        (hashedBucketImpl maxCap hcap32) (hashedBucketDeltaBuilder maxCap hcap32) initEpoch)
      (logicalRuntimeContract (keyedMapLogicalMachine maxCap hcap32) initEpoch)
      (residentDurableSystem (hashedBucketImpl maxCap hcap32))
      logicalDurableSystem) ∧
  -- Negative refutation checks
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := sortedListImpl 256 h256
   let d1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64)
   let d2 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 1 (.put 2#64 20#64)
   ¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d2, d1] = .ok r) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := sortedListImpl 256 h256
   let d1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64)
   let d3 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 2 (.put 3#64 30#64)
   (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1, d3] = .ok r) ∧
   (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1, d1] = .ok r)) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := sortedListImpl 256 h256
   let dStale := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 0 0 (.put 1#64 10#64)
   ¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [dStale] = .ok r) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri1 := sortedListImpl 256 h256
   let ri2 := hashedBucketImpl 256 h256
   let privArt : PrivateResumeArtifact (SortedResState 256) :=
     { implDigest := ri1.implDigest, schemaVersion := ri1.schemaVersion,
       epoch := 1, seq := 0, resident := ri1.initRes }
   let dFromImpl1 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 5#64 50#64)
   (¬ ∃ res, loadPrivateResume ri2.implDigest ri2.schemaVersion 1 privArt = .ok res) ∧
   (¬ ∃ r, replayDeltas ri2 ri2.initRes 1 0 [] [dFromImpl1] = .ok r)) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   let ri := sortedListImpl 256 h256
   let d1Trunc := { mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) with completeRecord := false }
   let d1BadCksum := { mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 0 (.put 1#64 10#64) with checksumOk := false }
   let d2 := mkKeyedDelta SORTED_LIST_IMPL_DIGEST 1 1 (.put 2#64 20#64)
   (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1Trunc, d2] = .ok r) ∧
   (¬ ∃ r, replayDeltas ri ri.initRes 1 0 [] [d1BadCksum, d2] = .ok r)) ∧
  (let h256 : 256 < 2 ^ 32 := by decide
   ¬ ResidentSecretSafe (SortedResState.inv (maxCap := 256)) (leakyCompactionOps 256 h256))

/-- Bundles every positive and negative resident-delta theorem so a single `#print axioms` query
    over `WrelaCI.All.wrela_all_sanity_check` audits all transitive axioms. -/
theorem resident_delta_sanity_check : ResidentDeltaSanityProp :=
  ⟨ fun maxCap hcap32 =>
      ⟨pos_sortedList_refines maxCap hcap32, pos_hashedBucket_refines maxCap hcap32⟩
  , fun maxCap hcap32 res1 hinv1 epoch seq outbox =>
      pos_cross_impl_two_way_migration maxCap hcap32 res1 hinv1 epoch seq outbox
  , pos_delta_replay_and_compaction
  , pos_interrupted_compaction_pre_and_post_swap
  , pos_truncated_trailing_record_recovery
  , pos_constant_size_delta_scaling.1
  , fun maxCap hcap32 => (pos_resident_secret_safe maxCap hcap32).1
  , fun maxCap hcap32 initEpoch => pos_crash_recovery_refines_bridge maxCap hcap32 initEpoch
  , neg_reordered_delta_rejected.1
  , neg_seq_gap_and_dup_rejected
  , neg_stale_epoch_delta_rejected.1
  , ⟨neg_wrong_impl_resume_rejected.1, neg_wrong_impl_resume_rejected.2.2⟩
  , ⟨neg_corrupt_mid_log_rejected.1, neg_corrupt_mid_log_rejected.2.2.1⟩
  , neg_secret_leak_in_compaction_rejected
  ⟩

end WrelaCI.ResidentDeltaTests
