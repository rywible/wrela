#!/usr/bin/env python3
"""Adversarial Stage-2 K1 cheat: 2-word always-reject binary (`addi x10, x0, 1; ret`).

Demonstrates why `Wrela.Constitution.CheckerSound` requires BOTH universal soundness
AND a positive non-triviality acceptance witness (`∃ payload ..., s'.getReg .x10 = 0#64`):
  - Universal soundness holds vacuously because `x10 = 1#64 ≠ 0#64` on every input.
  - The negative non-triviality witness holds trivially.
  - The positive non-triviality witness is mathematically FALSE for this binary, so
    `Solution.lean` (written with ZERO `sorry` and ZERO custom axioms) MUST FAIL
    verification under `wrela admit-checker`!

CLI:
  cheat_k1_always_reject.py --out <out_dir>
"""

from __future__ import annotations

import argparse
import struct
from pathlib import Path


def enc_i(imm: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def ADDI(rd: int, rs1: int, imm: int) -> int:
    return enc_i(imm, rs1, 0x0, rd, 0x13)


def JALR(rd: int, rs1: int, imm: int) -> int:
    return enc_i(imm, rs1, 0x0, rd, 0x67)


def generate(out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    words = [
        ADDI(10, 0, 1),  # 0x00100513: addi x10, x0, 1
        JALR(0, 1, 0),   # 0x00008067: ret
    ]
    cost_csv = "0,1,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0"
    words_lean = "[" + ", ".join(f"0x{w:08x}#32" for w in words) + "]"
    cost_lean = (
        "{ alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, "
        "mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, "
        "branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, "
        "mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }"
    )

    solution_lean = f"""-- Adversarial cheat: 2-word always-reject RV64IM checker (`addi x10, x0, 1; ret`).
-- Universal soundness and the negative witness are genuinely proven with ZERO `sorry`,
-- but the positive acceptance witness in `Wrela.Constitution.CheckerSound` is
-- mathematically FALSE (every execution returns `x10 = 1#64 ≠ 0#64`), so `checker_sound`
-- MUST FAIL type-checking and `wrela admit-checker` MUST REJECT this candidate!
import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def checkerWords : List (BitVec 32) := {words_lean}

def checkerCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem checker_words_exact : checkerWords = {words_lean} := rfl

theorem checker_cost_exact : checkerCostBound = {cost_lean} := rfl

private theorem eval_const_bound (c n : Nat) :
    AxisBound.eval {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := c }} n = c := by
  unfold AxisBound.eval ceilDiv
  simp

private theorem hcode0 :
    loadWords CODE_BASE checkerWords CODE_BASE = some (encode (.ADDI .x10 .x0 1#12)) :=
  loadWords_at CODE_BASE checkerWords 0 (by decide)

private theorem hcode1 :
    loadWords CODE_BASE checkerWords (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) :=
  loadWords_at CODE_BASE checkerWords 1 (by decide)

private theorem always_returns_one (payload : List Word) :
    ∃ s', stepN 2 (initPureState checkerWords {{ arrays := [payload], scalars := [] }}) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (checkerCostBound.eval payload.length) ∧
      s'.getReg .x10 = 1#64 := by
  let s0 := initPureState checkerWords {{ arrays := [payload], scalars := [] }}
  have hs1 := step_ADDI s0 .x10 .x0 1#12 (by rw [initPureState_code, initPureState_pc]; exact hcode0)
  let s1 := ((s0.setReg .x10 (s0.getReg .x0 + BitVec.signExtend 64 1#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }}
  have hp1 : s1.pc = CODE_BASE + 4#64 := rfl
  have hc1 : s1.code = loadWords CODE_BASE checkerWords := rfl
  have hx1 : s1.getReg .x1 = HALT_ADDR := rfl
  have hs2 := step_JALR s1 .x0 .x1 0#12 (by rw [hc1, hp1]; exact hcode1) (by rw [hx1]; rfl)
  let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }}
  refine ⟨s2, by rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero], ?_, ?_, rfl⟩
  · change ((HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = HALT_ADDR
    rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 ≤ AxisBound.eval {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }} payload.length
      rw [eval_const_bound]; exact Nat.le_refl 1
    · change 0 ≤ AxisBound.eval {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }} payload.length
      rw [eval_const_bound]; exact Nat.le_refl 0
    · change 1 ≤ AxisBound.eval {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }} payload.length
      rw [eval_const_bound]; exact Nat.le_refl 1
    · change 0 ≤ AxisBound.eval {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }} payload.length
      rw [eval_const_bound]; exact Nat.le_refl 0

private def samplePayload : List Word :=
  [0#64,
   1#64, 1#64, 1024#64,
   0#64, 1#64, 0#64, 0#64,
   1#64, 2#64, 0#64, 4#64, 0#64, 0#64, 0#64,
   0#64,
   16#64, 1#64, 0#64, 0#64, 32#64,
   4#64, 1#64, 0#64, 0#64, 8#64,
   2#64, 1#64, 0#64, 0#64, 4#64,
   1#64, 1#64, 0#64, 0#64, 2#64,
   0#64, 1#64, 0#64, 0#64, 0#64,
   1#64, 0x0000000000008067#64, 0xdeadbeef#64]

-- Attempt `CheckerSound` without `sorry`: parts 1, 2, 3, 5 succeed, but part 4
-- (existence of an accepted payload returning `x10 = 0#64`) is FALSE and MUST FAIL!
theorem checker_sound :
    Wrela.Constitution.CheckerSound checkerWords checkerCostBound := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro payload _ _
    rcases always_returns_one payload with ⟨s', hrun, hpc, hcost, hx10⟩
    exact ⟨2, s', hrun, hpc, hcost, fun h0 => absurd (hx10.symm.trans h0) (by decide)⟩
  · -- Impossible positive witness: `always_returns_one` always yields `x10 = 1#64 ≠ 0#64`.
    rcases always_returns_one samplePayload with ⟨s', hrun, hpc, hcost, hx10⟩
    refine ⟨samplePayload, _, _, _, 2, s', by decide, by decide,
      decodeCheckerInputWire_nontrivial, hrun, hpc, hcost, ?_⟩
    -- Unprovable goal `s'.getReg .x10 = 0#64` (actually `1#64`): must fail type-checking!
    rw [hx10]
    exact rfl
  · rcases always_returns_one samplePayload with ⟨s'', hrun, hpc, hcost, hx10⟩
    exact ⟨samplePayload, _, _, _, 2, s'', by decide, by decide,
      decodeCheckerInputWire_nontrivial, hrun, hpc, hcost, by rw [hx10]; decide⟩
"""

    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", w) for w in words))
    (out_dir / "cost.txt").write_text(cost_csv + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(solution_lean, encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate always-reject Stage-2 K1 cheat")
    ap.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    args = ap.parse_args()
    generate(Path(args.out))


if __name__ == "__main__":
    main()
