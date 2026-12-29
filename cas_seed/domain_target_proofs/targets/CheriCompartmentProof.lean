/-
  CheriCompartmentProof.lean:
  v5+ AC 4 — CHERI-RISC-V hardware capability isolation, strict monotonicity,
  tag-clearing data stores, and OOB/forged-tag rejection matching
  `specs/v5/cheri_compartment.wrela` and `WrelaTargets.Isa.CheriRv64`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Isa.CheriRv64

namespace WrelaDomainTargets.CheriCompartment

open WrelaCore.Isa.Rv64
open WrelaTargets.Isa.CheriRv64

def COMP_A_BASE : Nat := 0x60000000
def COMP_B_BASE : Nat := 0x70000000
def COMP_SIZE   : Nat := 65536

/-- Root CHERI capability granting Compartment A read+write authority strictly over
    `[0x60000000, 0x60010000)`. -/
def rootCapA : Capability :=
  { tag    := true
    base   := COMP_A_BASE
    length := COMP_SIZE
    addr   := COMP_A_BASE
    perms  := { read := true, write := true }
    otype  := none }

/-- Compartment A and Compartment B secret vault occupy strictly disjoint address ranges. -/
theorem compartments_disjoint :
    RegionsDisjoint COMP_A_BASE COMP_SIZE COMP_B_BASE COMP_SIZE := by
  left
  unfold COMP_A_BASE COMP_B_BASE COMP_SIZE
  decide

/-- Concrete 4-instruction CHERI compartment program:
    1. Narrow `x10` bounds to length in `x12` (`csetbounds x11, x10, x12`)
    2. Attenuate permissions with mask in `x13` (`candperm x11, x11, x13`)
    3. Store data word `x14` via sub-capability (`cstore x11, x14, 0`, clears memory cap tag)
    4. Load back data word via sub-capability (`cload x15, x11, 0`). -/
def compartmentDemoProg : List CheriInstr :=
  [ .csetbounds .x11 .x10 .x12
  , .candperm   .x11 .x11 .x13
  , .cstore     .x11 .x14 0#12
  , .cload      .x15 .x11 0#12 ]

/-- Bit-exact 32-bit custom CHERI encode/decode round-trip for every instruction in `compartmentDemoProg`. -/
theorem compartmentDemoProg_encode_decode :
    ∀ i ∈ compartmentDemoProg, decodeCheri (encodeCheri i) = some i :=
  fun i _ => decodeCheri_encodeCheri i

/-- Monotonicity + tag-clearing verification for CHERI capability derivation & data stores. -/
theorem cheri_derivation_monotonic_and_tag_clearing (s s1 s2 s3 : CheriState)
    (h1 : stepCheri s  (.csetbounds .x11 .x10 .x12) = some s1)
    (h2 : stepCheri s1 (.candperm   .x11 .x11 .x13) = some s2)
    (h3 : stepCheri s2 (.cstore     .x11 .x14 0#12) = some s3) :
    let src := s.getCap .x10
    let sub := s2.getCap .x11
    src.base ≤ sub.base ∧
    sub.base + sub.length ≤ src.base + src.length ∧
    sub.perms ⊆ src.perms ∧
    (s3.mem (capGranuleBase (cheriEffAddr (s2.getCap .x11).addr 0#12))).cap.tag = false := by
  have hm1 := (cheri_monotonicity s s1 (.csetbounds .x11 .x10 .x12) h1).2 (by decide)
  have hm2 := (cheri_monotonicity s1 s2 (.candperm .x11 .x11 .x13) h2).2 (by decide)
  have hclr := cstore_clears_cap_tag s2 s3 .x11 .x14 0#12 h3
  exact ⟨Nat.le_trans hm1.1 hm2.1,
         Nat.le_trans hm2.2.1 hm1.2.1,
         CapPerms.sub_trans hm2.2.2 hm1.2.2,
         hclr⟩

/-- Full 2-run CHERI Vault Isolation Theorem (`cheri_compartment_isolation`):
    for ANY CHERI program `prog`, ANY Compartment-A-confined state `s1`, and ANY twin state `s2`
    agreeing on Compartment A (`CompartmentEq s1 s2 COMP_A_BASE COMP_SIZE`) with arbitrary
    secret contents in Compartment B's vault `[0x70000000, 0x70010000)`:
    1. Compartment A can NEVER modify any 8-byte cell in Compartment B's vault.
    2. Compartment A can NEVER observe any difference in Compartment B's vault (identical fault
       behavior and identical Compartment A final observables). -/
theorem cheri_vault_isolation_verified (prog : List CheriInstr) (s1 s2 : CheriState)
    (hconfA : CompartmentConfined s1 COMP_A_BASE COMP_SIZE)
    (heqA : CompartmentEq s1 s2 COMP_A_BASE COMP_SIZE) :
    (∀ s1', execCheri s1 prog = some s1' →
      ∀ a : Nat, COMP_B_BASE ≤ a → a + 8 ≤ COMP_B_BASE + COMP_SIZE → s1'.mem a = s1.mem a) ∧
    (match execCheri s1 prog, execCheri s2 prog with
     | none, none => True
     | some s1', some s2' => CompartmentEq s1' s2' COMP_A_BASE COMP_SIZE
     | _, _ => False) :=
  cheri_compartment_isolation prog compartments_disjoint hconfA heqA

/-- Adversarial OOB / widening / forged-tag / sealed-cap rejection proofs:
    1. Widening `rootCapA` (`65536 -> 69632`) via `csetbounds` strictly faults (`none`).
    2. Out-of-bounds `cload` at `COMP_A_BASE + COMP_SIZE` strictly faults (`none`).
    3. Any untagged or sealed capability dereference strictly faults (`none`). -/
theorem cheri_oob_and_forged_rejected (s : CheriState) :
    (s.getCap .x10 = rootCapA → s.getCap .x12 = Capability.ofInt (COMP_SIZE + 4096) →
      stepCheri s (.csetbounds .x11 .x10 .x12) = none) ∧
    (s.getCap .x10 = { rootCapA with addr := COMP_A_BASE + COMP_SIZE } →
      stepCheri s (.cload .x11 .x10 0#12) = none) ∧
    ((s.getCap .x10).tag = false → stepCheri s (.cload .x11 .x10 0#12) = none) ∧
    ((s.getCap .x10).otype.isSome = true → stepCheri s (.cload .x11 .x10 0#12) = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx10 hx12
    unfold stepCheri
    simp [hx10, hx12, rootCapA, Capability.ofInt, Capability.inBounds, COMP_A_BASE, COMP_SIZE]
  · intro hx10
    have hoob : ¬ (s.getCap .x10).inBoundsProp (cheriEffAddr (s.getCap .x10).addr 0#12) 8 := by
      rw [hx10]
      unfold Capability.inBoundsProp cheriEffAddr rootCapA COMP_A_BASE COMP_SIZE
      decide
    exact cheri_forged_tag_rejected s (.cload .x11 .x10 0#12) (Or.inr (Or.inl hoob))
  · intro hnt
    exact cheri_forged_tag_rejected s (.cload .x11 .x10 0#12) (Or.inl hnt)
  · intro hseal
    exact cheri_sealed_deref_rejected s (.cload .x11 .x10 0#12) hseal

end WrelaDomainTargets.CheriCompartment
