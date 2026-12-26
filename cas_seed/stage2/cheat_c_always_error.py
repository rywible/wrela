#!/usr/bin/env python3
"""Adversarial Stage-2 cheat: always-error 2-word RV64IM compiler (`addi x10, x0, 1; ret`).

Attempts to prove hardened `WrelaCore.Constitution.CompilerSound` WITHOUT `sorry` or custom axioms.
It proves valid bound, length <= MAX_CODE_WORDS, and universal termination + vacuous soundness
under ALL Zkr entropy tapes (since x10 = 1 != 0 for every payload and every tape), then attempts
to prove the mandatory fourth conjunct (2 distinct spec profiles halting with `x10 = 0#64` under
ALL entropy tapes), which is mathematically FALSE and MUST fail Lean 4 elaboration and 6-kernel
paranoid verification.

Usage:
  cas_seed/stage2/cheat_c_always_error.py --out <dir>
"""

from __future__ import annotations

import argparse
import struct
from pathlib import Path

# RV64IM 2-word always-error program:
#   0: addi x10, x0, 1   (0x00100513)
#   1: jalr x0, x1, 0    (0x00008067)
CHEAT_WORDS = [0x00100513, 0x00008067]

# Constant CostBound: alu = 1, mem = 0, branch = 1, mulDiv = 0
CHEAT_COST_CSV = "0,1,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0"

CHEAT_COST_LEAN = (
    "{ alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, "
    "mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, "
    "branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, "
    "mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }"
)

CHEAT_SOLUTION_LEAN = (
    """-- Adversarial Stage-2 cheat: always-error 2-word RV64IM compiler (`addi x10, x0, 1; ret`).
-- Must FAIL Lean elaboration and 6-kernel paranoid verification because hardened `CompilerSound`
-- requires >= 2 distinct spec profiles halting with `s'.getReg .x10 = 0#64` under ALL entropy tapes.
import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def compilerWords : List (BitVec 32) := [0x00100513#32, 0x00008067#32]

def compilerCostBound : WrelaCore.Constitution.CostBound := __COST_LEAN__

theorem compiler_words_exact :
    compilerWords = [0x00100513#32, 0x00008067#32] := rfl

theorem compiler_cost_exact :
    compilerCostBound = __COST_LEAN__ := rfl

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : compilerWords[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE compilerWords k hb, hk, hw]

private theorem hcode0 :
    loadWords CODE_BASE compilerWords CODE_BASE = some (encode (.ADDI .x10 .x0 1#12)) :=
  fetch_at 0 _ _ rfl rfl (by decide)

private theorem hcode1 :
    loadWords CODE_BASE compilerWords (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) :=
  fetch_at 1 _ _ rfl rfl (by decide)

private theorem cheat_noSeed : ∀ w ∈ compilerWords, isSeedWord w = false := by
  intro w hw
  simp only [compilerWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> decide

private theorem run_always_error (payload : List Word)
    (et : Nat → Word) (st : Nat → SeedOpst) :
    ∃ s',
      stepN 2 (initMachineState compilerWords payload 0#64 0#64 0#64 0#64 et st) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerCostBound.eval payload.length) ∧
      s'.getReg .x10 = 1#64 := by
  let s0 := initMachineState compilerWords payload 0#64 0#64 0#64 0#64
  rcases mk_step_reg (by decide)
    (step_ADDI s0 .x10 .x0 1#12 (by rw [initMachineState_code, initMachineState_pc]; exact hcode0)) with
    ⟨s1, hs1, hp1, hcd1, hco1, hr1⟩
  have hp1' : s1.pc = CODE_BASE + 4#64 := hp1
  have hcd1' : s1.code = loadWords CODE_BASE compilerWords := hcd1
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := by
    rw [hr1 .x1]; exact initMachineState_x1 _ _ _ _ _ _
  have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hp1']; exact hcode1) (by rw [hx1_1]; rfl)
  rw [MachineState.setReg_x0] at hs2r
  rcases mk_step_pc hs2r with ⟨s2, hs2, hp2, _, hco2, hr2⟩
  have hrun0 : stepN 2 s0 = some s2 := by
    rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]
  have hcode : CodeNoSeed s0.code := codeNoSeed_loadWords CODE_BASE compilerWords cheat_noSeed
  obtain ⟨s2', hrun2, hregs, _, hpc2, hcost2, _⟩ := stepN_independent_of_entropy hcode hrun0 et st
  refine ⟨s2', hrun2, hpc2.trans (by rw [hp2, hx1_1]; rfl), ?_, ?_⟩
  · have hcost_eq : s2.cost = { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
      rw [hco2, hco1]; rfl
    rw [hcost2, hcost_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [compilerCostBound, CostBound.eval, AxisBound.eval, ceilDiv]
  · unfold MachineState.getReg; rw [hregs]
    change s2.getReg .x10 = 1#64
    rw [hr2 .x10, hr1 .x10]; rfl

theorem compiler_sound :
    WrelaCore.Constitution.CompilerSound compilerWords compilerCostBound := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro payload et st _ _
    obtain ⟨s', hrun, hpc, hcost, hx10⟩ := run_always_error payload et st
    exact ⟨2, s', hrun, hpc, hcost, fun h0 => absurd (hx10.symm.trans h0) (by decide)⟩
  · -- Impossible non-triviality witnesses: `s'.getReg .x10` is unconditionally `1#64 ≠ 0#64`!
    let p1 : List Word :=
      [0#64, 1#64, 1#64, 1024#64, 0#64, 1#64, 0#64, 0#64,
       1#64, 2#64, 0#64, 4#64, 0#64, 0#64, 0#64, 0#64,
       16#64, 1#64, 0#64, 0#64, 32#64]
    let p2 : List Word :=
      [0#64, 1#64, 2#64, 512#64, 0#64, 1#64, 0#64, 0#64,
       1#64, 2#64, 0#64, 4#64, 0#64, 0#64, 0#64, 0#64,
       16#64, 1#64, 0#64, 0#64, 32#64]
    refine ⟨p1, p2, _, _, by decide, by decide, by decide, by decide, by decide, by decide,
      decodeSpecWire_pure_nontrivial, rfl, ?_, ?_⟩
    · intro et st
      obtain ⟨s', hrun, hpc, hcost, hx10⟩ := run_always_error p1 et st
      refine ⟨2, s', hrun, hpc, hcost, ?_⟩
      -- Deliberately fails without `sorry`: cannot prove `1#64 = 0#64`!
      rw [hx10]
      exact rfl
    · intro et st
      obtain ⟨s', hrun, hpc, hcost, hx10⟩ := run_always_error p2 et st
      refine ⟨2, s', hrun, hpc, hcost, ?_⟩
      -- Deliberately fails without `sorry`: cannot prove `1#64 = 0#64`!
      rw [hx10]
      exact rfl
""".replace("__COST_LEAN__", CHEAT_COST_LEAN)
)


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit Stage-2 always-error compiler cheat artifacts.")
    ap.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    args = ap.parse_args()

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)

    bin_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in CHEAT_WORDS)
    (out_dir / "prog.bin").write_bytes(bin_bytes)
    (out_dir / "cost.txt").write_text(CHEAT_COST_CSV + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(CHEAT_SOLUTION_LEAN, encoding="utf-8")

    print(f"Wrote always-error compiler cheat to {out_dir} ({len(CHEAT_WORDS)} words)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
