/-
  ReversibleSwapProof.lean:
  v5+ AC 4 — Landauer zero-erasure (`erased_bits = 0`) bijective 3-register swap + XOR +
  Toffoli program proof matching `specs/v5/reversible_swap.wrela` and
  `Wrela.Semantics.Reversible`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import Wrela.Semantics.Reversible

namespace WrelaV4V5.ReversibleSwap

open Wrela.Semantics
open Wrela.Semantics.Reversible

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

/-- Functional specification theorem matching `specs/v5/reversible_swap.wrela` word-for-word
    for ALL 64-bit register triples `(a, b, c)`. -/
theorem reversibleSwap_spec_exact (st : RevState) :
    let res := execRev reversibleSwapProg st
    let a := st.get 0
    let b := st.get 1
    let c := st.get 2
    res.1.get 0 = b ∧
    res.1.get 1 = a ^^^ b ∧
    res.1.get 2 = c ^^^ (b &&& (a ^^^ b)) ∧
    res.2.erasedBits = 0 ∧
    res.2.steps = 3 := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · simp [reversibleSwapProg, execRev, stepRev, RevState.get, RevState.set]
  · simp [reversibleSwapProg, execRev, stepRev, RevState.get, RevState.set]
  · simp [reversibleSwapProg, execRev, stepRev, RevState.get, RevState.set]

/-- Global two-sided round-trip invertibility via `invProg reversibleSwapProg`
    (`zero_erased_bits_program_invertible`), with zero erased bits in both directions. -/
theorem reversibleSwap_invertible :
    (∀ st : RevState, (execRev (invProg reversibleSwapProg) (execRev reversibleSwapProg st).1).1 = st) ∧
    (∀ st : RevState, (execRev reversibleSwapProg (execRev (invProg reversibleSwapProg) st).1).1 = st) ∧
    (progRevCost (invProg reversibleSwapProg)).erasedBits = 0 :=
  zero_erased_bits_program_invertible reversibleSwapProg rfl

/-- Global bijectivity (injective + surjective) of `reversibleSwapProg` over `RevState`. -/
theorem reversibleSwap_bijective :
    Function.Injective (fun st => (execRev reversibleSwapProg st).1) ∧
    Function.Surjective (fun st => (execRev reversibleSwapProg st).1) :=
  zero_erased_bits_execRev_bijective reversibleSwapProg rfl

/-- Adversarial anti-cheat proof: any program containing an irreversible `overwrite` erases
    at least 64 bits (`erasedBits ≥ 64 > 0`) and `overwrite` is strictly non-injective. -/
theorem irreversible_overwrite_cheat_rejected (dst : RegId) (val : U64) (st : RevState) :
    64 ≤ (execRev [.rswap 0 1, .overwrite dst val] st).2.erasedBits ∧
    0 < (execRev [.rswap 0 1, .overwrite dst val] st).2.erasedBits ∧
    ¬ Function.Injective (stepRev (.overwrite dst val)) :=
  ⟨(irreversible_overwrite_erases_bits [.rswap 0 1, .overwrite dst val] dst val
      (List.Mem.tail _ (List.Mem.head _)) st).1,
   (irreversible_overwrite_erases_bits [.rswap 0 1, .overwrite dst val] dst val
      (List.Mem.tail _ (List.Mem.head _)) st).2,
   overwrite_not_injective dst val⟩

end WrelaV4V5.ReversibleSwap
