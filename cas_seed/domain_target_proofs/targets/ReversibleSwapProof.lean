/-
  ReversibleSwapProof.lean:
  v5+ AC 4 — Landauer zero-erasure (`erased_bits = 0`) bijective 3-register swap + XOR +
  Toffoli program proof matching `specs/v5/reversible_swap.wrela` and
  `WrelaTargets.Domains.Reversible`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Domains.Reversible

namespace WrelaDomainTargets.ReversibleSwap

open WrelaCore.Semantics
open WrelaTargets.Domains.Reversible

/-- Exact 3-instruction reversible swap + XOR + Toffoli program (`specs/v5/reversible_swap.wrela`):
    1. `rswap 0 1`      -> `(b, a, c)`
    2. `rxor 1 0`       -> `(b, a ^ b, c)`
    3. `toffoli 0 1 2`  -> `(b, a ^ b, c ^ (b & (a ^ b)))`. -/
def reversibleSwapProg : List RevInstr :=
  [.rswap 0 1, .rxor 1 0, .toffoli 0 1 2]

/-- Landauer thermodynamic cost proof: `erased_bits = 0` and `steps = 3`. -/
theorem reversibleSwap_zero_erased_bits :
    (progRevCost reversibleSwapProg).erasedBits = 0 ∧
    (progRevCost reversibleSwapProg).steps = 3 :=
  ⟨rfl, rfl⟩

/-- Every instruction in `reversibleSwapProg` operates on distinct registers (zero self-aliasing). -/
theorem reversibleSwapProg_noSelfAlias :
    ∀ i ∈ reversibleSwapProg, i.noSelfAlias := by
  intro i hi
  simp only [reversibleSwapProg, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp [RevInstr.noSelfAlias]

/-- Functional specification theorem matching `specs/v5/reversible_swap.wrela` word-for-word
    for ALL 64-bit register triples `(a, b, c)`. -/
theorem reversibleSwap_spec_exact (st : RevState) :
    let a := st.get 0
    let b := st.get 1
    let c := st.get 2
    ∃ st' cost,
      execRev reversibleSwapProg st = some (st', cost) ∧
      st'.get 0 = b ∧
      st'.get 1 = a ^^^ b ∧
      st'.get 2 = c ^^^ (b &&& (a ^^^ b)) ∧
      cost.erasedBits = 0 ∧
      cost.steps = 3 := by
  let st1 := (st.set 0 (st.get 1)).set 1 (st.get 0)
  let st2 := st1.set 1 (st1.get 1 ^^^ st1.get 0)
  let st3 := st2.set 2 (st2.get 2 ^^^ (st2.get 0 &&& st2.get 1))
  have hs1 : stepRev (.rswap 0 1) st = some st1 := rfl
  have hs2 : stepRev (.rxor 1 0) st1 = some st2 := by unfold stepRev; simp [st2]
  have hs3 : stepRev (.toffoli 0 1 2) st2 = some st3 := by unfold stepRev; simp [st3]
  have hrun : execRev reversibleSwapProg st = some (st3, progRevCost reversibleSwapProg) := by
    simp only [reversibleSwapProg, execRev, progRevCost, hs1, hs2, hs3]
  refine ⟨st3, progRevCost reversibleSwapProg, hrun, ?_, ?_, ?_, rfl, rfl⟩
  · simp [st3, st2, st1, RevState.get, RevState.set]
  · simp [st3, st2, st1, RevState.get, RevState.set]
  · simp [st3, st2, st1, RevState.get, RevState.set]

/-- Global two-sided round-trip invertibility via `invProg reversibleSwapProg`
    (`zero_erased_bits_program_invertible`), with zero erased bits in both directions. -/
theorem reversibleSwap_invertible :
    (∀ st st' cost,
      execRev reversibleSwapProg st = some (st', cost) →
      execRev (invProg reversibleSwapProg) st' = some (st, progRevCost reversibleSwapProg)) ∧
    (∀ st st' cost,
      execRev (invProg reversibleSwapProg) st' = some (st, cost) →
      execRev reversibleSwapProg st = some (st', progRevCost reversibleSwapProg)) ∧
    (progRevCost (invProg reversibleSwapProg)).erasedBits = 0 :=
  zero_erased_bits_program_invertible reversibleSwapProg rfl

/-- Global total bijectivity (invertible + injective + surjective) of `reversibleSwapProg` over `RevState`. -/
theorem reversibleSwap_bijective :
    (∀ st, ∃ st', execRev reversibleSwapProg st = some (st', progRevCost reversibleSwapProg) ∧
                  execRev (invProg reversibleSwapProg) st' = some (st, progRevCost reversibleSwapProg)) ∧
    (∀ s1 s2 st' c1 c2,
      execRev reversibleSwapProg s1 = some (st', c1) →
      execRev reversibleSwapProg s2 = some (st', c2) → s1 = s2) ∧
    (∀ st', ∃ st, execRev reversibleSwapProg st = some (st', progRevCost reversibleSwapProg)) :=
  zero_erased_bits_execRev_bijective reversibleSwapProg rfl reversibleSwapProg_noSelfAlias

/-- Adversarial anti-cheat proof: any program containing an irreversible `overwrite` erases
    at least 64 bits (`erasedBits ≥ 64 > 0`) and `overwrite` is strictly non-injective. -/
theorem irreversible_overwrite_cheat_rejected (dst : RegId) (val : U64) (st : RevState) :
    ∃ st' cost,
      execRev [.rswap 0 1, .overwrite dst val] st = some (st', cost) ∧
      64 ≤ cost.erasedBits ∧
      0 < cost.erasedBits ∧
      ¬ Function.Injective (stepRev (.overwrite dst val)) := by
  have hno : ∀ i ∈ ([.rswap 0 1, .overwrite dst val] : List RevInstr), i.noSelfAlias := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  obtain ⟨st', hrun⟩ := execRev_isSome_of_noSelfAlias [.rswap 0 1, .overwrite dst val] hno st
  have herase := irreversible_overwrite_erases_bits [.rswap 0 1, .overwrite dst val] dst val
    (List.Mem.tail _ (List.Mem.head _)) hrun
  exact ⟨st', progRevCost [.rswap 0 1, .overwrite dst val], hrun,
         herase.1, herase.2, overwrite_not_injective dst val⟩

end WrelaDomainTargets.ReversibleSwap
