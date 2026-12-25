#!/usr/bin/env python3
"""Wrela Stage-1 untrusted RV64IM compiler & Lean 4 proof generator.

Compiles any valid Wrela specification (all 6 PureTask families across all
CmpOps and TiePolicies, plus both MachineTask families: seats and ledger) into:
  - prog.bin       (raw little-endian 32-bit RV64IM machine words)
  - cost.txt       (8-field LinearCostBound CSV)
  - Solution.lean  (sorry-free, axiom-free Lean 4 proof for 6-kernel admission)

CLI:
  wrela_compiler_v1.py <spec_path> --out <out_dir> [--opt naive|fast] [--stdlib <lib_name>]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import struct
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Tuple


# ---------------------------------------------------------------------------
# RV64IM bit-exact instruction encoder (matches Wrela.Isa.Rv64.encode)
# ---------------------------------------------------------------------------

def enc_r(funct7: int, rs2: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((funct7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_i(imm: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    u = imm & 0xFFF
    hi7 = (u >> 5) & 0x7F
    lo5 = u & 0x1F
    return (
        (hi7 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (lo5 << 7)
        | (opcode & 0x7F)
    )


def enc_b(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x63) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"invalid B-type imm: {imm}"
    u = imm & 0x1FFF
    b12 = (u >> 12) & 0x1
    b10_5 = (u >> 5) & 0x3F
    b4_1 = (u >> 1) & 0xF
    b11 = (u >> 11) & 0x1
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | (opcode & 0x7F)
    )


def enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"invalid J-type imm: {imm}"
    u = imm & 0x1FFFFF
    b20 = (u >> 20) & 0x1
    b10_1 = (u >> 1) & 0x3FF
    b11 = (u >> 11) & 0x1
    b19_12 = (u >> 12) & 0xFF
    return (
        (b20 << 31)
        | (b10_1 << 21)
        | (b11 << 20)
        | (b19_12 << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x1, rd, 0x33)
def SRL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x5, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13)

def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)

def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x7)

def JAL(rd: int, imm: int) -> int: return enc_j(imm, rd)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)


# ---------------------------------------------------------------------------
# Parsed WrelaSpec representation
# ---------------------------------------------------------------------------

@dataclass
class LinearCost:
    alu_per_n: int
    alu_const: int
    mem_per_n: int
    mem_const: int
    branch_per_n: int
    branch_const: int
    mul_div_per_n: int
    mul_div_const: int

    def to_csv(self) -> str:
        return (
            f"{self.alu_per_n},{self.alu_const},"
            f"{self.mem_per_n},{self.mem_const},"
            f"{self.branch_per_n},{self.branch_const},"
            f"{self.mul_div_per_n},{self.mul_div_const}"
        )

    def to_lean(self) -> str:
        return (
            f"{{ aluPerN := {self.alu_per_n}, aluConst := {self.alu_const}, "
            f"memPerN := {self.mem_per_n}, memConst := {self.mem_const}, "
            f"branchPerN := {self.branch_per_n}, branchConst := {self.branch_const}, "
            f"mulDivPerN := {self.mul_div_per_n}, mulDivConst := {self.mul_div_const} }}"
        )


@dataclass
class ParsedSpec:
    kind: str  # "pure" or "machine"
    lowered_lean: str
    task_family: str  # argmin, argmax, contains, firstIndex, countPred, sumMod64, seats, ledger
    task_param: Optional[str]
    min_len: int
    max_len: int
    budget_per_n: int
    budget_const: int


def find_repo_root() -> Path:
    env_root = os.environ.get("WRELA_ROOT")
    if env_root:
        p = Path(env_root)
        if (p / "wrela" / "defaults.wrela").is_file():
            return p
    script_dir = Path(__file__).resolve().parent
    for parent in [script_dir, *script_dir.parents]:
        if (parent / "wrela" / "defaults.wrela").is_file():
            return parent
    return Path.cwd()


def find_wrela_bin(root: Path) -> Path:
    rel = root / "target" / "release" / "wrela"
    dbg = root / "target" / "debug" / "wrela"
    if rel.is_file() and dbg.is_file():
        return rel if rel.stat().st_mtime >= dbg.stat().st_mtime else dbg
    if rel.is_file():
        return rel
    if dbg.is_file():
        return dbg
    raise RuntimeError(
        f"wrela binary not found at {dbg} or {rel}; run `cargo build --workspace` first"
    )


def parse_lowered_lean(lowered_lean: str) -> ParsedSpec:
    s = lowered_lean.strip()
    m_pure = re.fullmatch(
        r"\(Wrela\.Semantics\.WrelaSpec\.pureSpec\s+(\d+)\s+(\d+)\s+(.+?)\s+"
        r"\{\s*maxStepsPerN\s*:=\s*(\d+),\s*maxStepsConst\s*:=\s*(\d+)\s*\}\)",
        s,
    )
    if m_pure:
        min_len = int(m_pure.group(1))
        max_len = int(m_pure.group(2))
        task_str = m_pure.group(3).strip()
        b_per_n = int(m_pure.group(4))
        b_const = int(m_pure.group(5))

        if task_str == "Wrela.Semantics.PureTask.sumMod64":
            return ParsedSpec("pure", s, "sumMod64", None, min_len, max_len, b_per_n, b_const)

        m_tie = re.fullmatch(
            r"\(Wrela\.Semantics\.PureTask\.(argmin|argmax)\s+Wrela\.Semantics\.TiePolicy\.(any|smallest|largest)\)",
            task_str,
        )
        if m_tie:
            return ParsedSpec(
                "pure", s, m_tie.group(1), m_tie.group(2), min_len, max_len, b_per_n, b_const
            )

        m_cmp = re.fullmatch(
            r"\(Wrela\.Semantics\.PureTask\.(contains|firstIndex|countPred)\s+Wrela\.Semantics\.CmpOp\.(eq|ne|lt|le|gt|ge)\)",
            task_str,
        )
        if m_cmp:
            return ParsedSpec(
                "pure", s, m_cmp.group(1), m_cmp.group(2), min_len, max_len, b_per_n, b_const
            )

        raise RuntimeError(f"unsupported PureTask term: {task_str}")

    m_mach = re.fullmatch(
        r"\(Wrela\.Semantics\.WrelaSpec\.machineSpec\s+"
        r"\(Wrela\.Semantics\.MachineTask\.(seats|ledger)\s+(\d+)\)\s+"
        r"\{\s*maxStepsPerN\s*:=\s*(\d+),\s*maxStepsConst\s*:=\s*(\d+)\s*\}\)",
        s,
    )
    if m_mach:
        fam = m_mach.group(1)
        param = m_mach.group(2)
        b_per_n = int(m_mach.group(3))
        b_const = int(m_mach.group(4))
        return ParsedSpec("machine", s, fam, param, 1, 1, b_per_n, b_const)

    raise RuntimeError(f"failed to parse lowered_lean: {s}")


def load_spec(spec_path: Path, root: Path) -> ParsedSpec:
    wrela_bin = find_wrela_bin(root)
    proc = subprocess.run(
        [str(wrela_bin), "check-spec", str(spec_path), "--json", "--root", str(root)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"wrela check-spec failed:\n{proc.stderr}{proc.stdout}")
    data = json.loads(proc.stdout)
    lowered = data.get("lowered_lean")
    if not lowered:
        raise RuntimeError(f"spec '{spec_path}' did not lower to a built-in WrelaSpec")
    return parse_lowered_lean(lowered)


def fmt_words_lean(words: List[int]) -> str:
    return "[" + ", ".join(f"0x{w & 0xFFFFFFFF:08x}#32" for w in words) + "]"


# ---------------------------------------------------------------------------
# Shared Lean helpers (including opaque-state step combinators -> O(1) term size!)
# ---------------------------------------------------------------------------

STEP_OPAQUE_HELPERS = """
private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by
    by_cases h : r = rd
    · subst h; simp [hrd]
    · simp [h]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩
"""

COMMON_PURE_HELPERS = """
private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk
  have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, ptr_toNat k hk1, h8, ptr_toNat (k + 1) hk2]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) =
      decide (k < n) := by
  unfold BitVec.ult
  rw [ptr_toNat k hk, ptr_toNat n hn]
  by_cases h : k < n <;> simp [h] <;> omega

private theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    rw [BitVec.toNat_sub, ptr_toNat k hk]
    unfold MAX_ARRAY_LEN at hk
    omega
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold MAX_ARRAY_LEN at hk
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)
"""

ORDER_HELPERS = """
private theorem ule_refl (a : Word) : BitVec.ule a a = true := by
  simp [BitVec.ule]

private theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by
  simp only [BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *
  omega

private theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega
"""

CMP_BRIDGE_LEMMA = """
private theorem not_ult_eq_ule (a b : Word) : (!BitVec.ult b a) = BitVec.ule a b := by
  unfold BitVec.ult BitVec.ule
  by_cases h : a.toNat ≤ b.toNat
  · have h2 : ¬ (b.toNat < a.toNat) := by omega
    simp [h, h2]
  · have h2 : b.toNat < a.toNat := by omega
    simp [h, h2]
"""


def pure_budget_and_nonvacuous(spec: ParsedSpec) -> str:
    return f"""
theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  intro n hmin hmax
  simp only [Wrela.Constitution.LinearCostBound.totalSteps, Wrela.Constitution.LinearCostBound.eval,
    Wrela.Isa.Rv64.CostVec.total, candidateCostBound]
  omega

theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} :=
  Wrela.Constitution.nonVacuous_pureSpec {spec.min_len} {spec.max_len} _ _ (by omega) (by omega) (by unfold Wrela.Semantics.MAX_ARRAY_LEN; omega)
"""


def machine_budget_and_nonvacuous(spec: ParsedSpec) -> str:
    if spec.task_family == "seats":
        cap = int(spec.task_param)
        nv = f"Wrela.Constitution.nonVacuous_seats {cap} _ (by omega) (by omega)"
    else:
        accounts = int(spec.task_param)
        nv = f"Wrela.Constitution.nonVacuous_ledger {accounts} _ (by omega) (by omega)"
    return f"""
theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  simp only [Wrela.Constitution.WithinBudget, Wrela.Constitution.LinearCostBound.totalSteps,
    Wrela.Constitution.LinearCostBound.eval, Wrela.Isa.Rv64.CostVec.total,
    Wrela.Semantics.machineStateLen, candidateCostBound]
  omega

theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} :=
  {nv}
"""


# ---------------------------------------------------------------------------
# Family 1 & 2: argmin / argmax (fast, naive, and stdlib-backed)
# ---------------------------------------------------------------------------

def extremum_branch_info(family: str, tie: str) -> Tuple[int, str, str, str, str, str, str]:
    is_min = (family == "argmin")
    is_largest = (tie == "largest")

    if is_min and not is_largest:
        return (
            BGEU(29, 5, 12),
            "step_BGEU",
            ".BGEU .x29 .x5 12#13",
            "(!BitVec.ult cur best)",
            "(fun a b => BitVec.ule a b = true)",
            "(fun a b => BitVec.ult a b = true)",
            "min_small",
        )
    elif is_min and is_largest:
        return (
            BLTU(5, 29, 12),
            "step_BLTU",
            ".BLTU .x5 .x29 12#13",
            "(BitVec.ult best cur)",
            "(fun a b => BitVec.ule a b = true)",
            "(fun a b => BitVec.ult a b = true)",
            "min_large",
        )
    elif (not is_min) and not is_largest:
        return (
            BGEU(5, 29, 12),
            "step_BGEU",
            ".BGEU .x5 .x29 12#13",
            "(!BitVec.ult best cur)",
            "(fun a b => BitVec.ule b a = true)",
            "(fun a b => BitVec.ult b a = true)",
            "max_small",
        )
    else:
        return (
            BLTU(29, 5, 12),
            "step_BLTU",
            ".BLTU .x29 .x5 12#13",
            "(BitVec.ult cur best)",
            "(fun a b => BitVec.ule b a = true)",
            "(fun a b => BitVec.ult b a = true)",
            "max_large",
        )


def compile_extremum_fast_stdlib(spec: ParsedSpec, stdlib: str) -> Tuple[List[int], LinearCost, str]:
    tie = spec.task_param or "smallest"
    w7, step_thm, instr_lean, skip_cond, le_rel, strict_rel, mode = extremum_branch_info(
        spec.task_family, tie
    )
    words = [
        LD(5, 10, 0),
        ADDI(6, 10, 0),
        SLLI(11, 11, 3),
        ADD(11, 10, 11),
        ADDI(7, 10, 8),
        BGEU(7, 11, 28),
        LD(29, 7, 0),
        w7,
        ADDI(5, 29, 0),
        ADDI(6, 7, 0),
        ADDI(7, 7, 8),
        BLTU(7, 11, -20),
        SUB(10, 6, 10),
        SRLI(10, 10, 3),
        JALR(0, 1, 0),
    ]
    cost = LinearCost(3, 3, 1, 0, 2, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if mode == "min_small":
        h7_rs = ".x29 .x5"
        h7_cond = "(!BitVec.ult (s.getReg .x29) (s.getReg .x5))"
        hskip_t = f"fun cur best h => by simp only [Bool.not_eq_true'] at h; exact {stdlib}.ule_of_not_ult h"
        hskip_f = "fun cur best h => by simp only [Bool.not_eq_false'] at h; exact h"
        htr_le = f"fun _ _ _ h1 h2 => {stdlib}.ule_trans ({stdlib}.ule_of_ult h1) h2"
        htr_st = f"fun _ _ _ h1 h2 => {stdlib}.ult_of_ult_ule h1 h2"
    else:
        h7_rs = ".x5 .x29"
        h7_cond = "(!BitVec.ult (s.getReg .x5) (s.getReg .x29))"
        hskip_t = f"fun cur best h => by simp only [Bool.not_eq_true'] at h; exact {stdlib}.ule_of_not_ult h"
        hskip_f = "fun cur best h => by simp only [Bool.not_eq_false'] at h; exact h"
        htr_le = f"fun _ _ _ h1 h2 => {stdlib}.ule_trans h2 ({stdlib}.ule_of_ult h1)"
        htr_st = f"fun _ _ _ h1 h2 => {stdlib}.ult_of_ule_ult h2 h1"

    tie_wrap = "⟨hb, hle, trivial⟩" if tie == "any" else "⟨hb, hle, hst⟩"

    sol = f"""import Wrela.Constitution.Bridge
import {stdlib}

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open {stdlib}

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have h7 : ∀ s : MachineState, s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 28#64 →
      step s = some ((s.setPC (if {h7_cond} then CODE_BASE + 40#64 else CODE_BASE + 32#64)).addCost {{ branch := 1 }}) := by
    intro s hsc hpc
    have hf7 : s.code s.pc = some (encode ({instr_lean})) := by
      rw [hsc, hpc]; exact {stdlib}.fetch_at candidateWords 7 (0x{w7:08x}#32) ({instr_lean}) rfl rfl (by decide)
    have hstep := {step_thm} s {h7_rs} 12#13 hf7 (by decide) (fun _ => by rw [hpc]; rfl)
    rw [hstep]
    have ht : s.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hpc]; rfl
    have hf : s.pc + 4#64 = CODE_BASE + 32#64 := by rw [hpc]; rfl
    rw [ht, hf]
  obtain ⟨steps, s', hrun, hpc, hcost, hb, hle, hst⟩ :=
    {stdlib}.extremum_fast_smallest candidateWords
      (fun cur best => {skip_cond})
      {le_rel}
      {strict_rel}
      rfl rfl rfl rfl rfl rfl rfl h7 rfl rfl rfl rfl rfl rfl rfl
      {stdlib}.ule_refl
      ({hskip_t})
      ({hskip_f})
      ({htr_le})
      ({htr_st})
      xs arg h1len hmax
  exact ⟨steps, s', hrun, hpc, hcost, {tie_wrap}⟩
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


def compile_extremum_fast_standalone(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    tie = spec.task_param or "smallest"
    is_largest = (tie == "largest")
    w7, step_thm, instr_lean, _, le_rel, strict_rel, mode = extremum_branch_info(
        spec.task_family, tie
    )
    words = [
        LD(5, 10, 0),
        ADDI(6, 10, 0),
        SLLI(11, 11, 3),
        ADD(11, 10, 11),
        ADDI(7, 10, 8),
        BGEU(7, 11, 28),
        LD(29, 7, 0),
        w7,
        ADDI(5, 29, 0),
        ADDI(6, 7, 0),
        ADDI(7, 7, 8),
        BLTU(7, 11, -20),
        SUB(10, 6, 10),
        SRLI(10, 10, 3),
        JALR(0, 1, 0),
    ]
    cost = LinearCost(3, 3, 1, 0, 2, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if mode == "min_small":
        h7_rs = ".x29 .x5"
        h7_expr = "(!BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt))"
        skip_true_le = "by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond"
        skip_false_st = "by simp only [Bool.not_eq_false'] at hcond; exact hcond"
        upd_le = "ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)"
        upd_st = "ult_of_ult_ule hst_cur (hinv_le j hj)"
    elif mode == "max_small":
        h7_rs = ".x5 .x29"
        h7_expr = "(!BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk_lt))"
        skip_true_le = "by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond"
        skip_false_st = "by simp only [Bool.not_eq_false'] at hcond; exact hcond"
        upd_le = "ule_trans (hinv_le j hjk) (ule_of_ult hst_cur)"
        upd_st = "ult_of_ule_ult (hinv_le j hj) hst_cur"
    elif mode == "min_large":
        h7_rs = ".x5 .x29"
        h7_expr = "(BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans hle_cur (hinv_le j hjk)"
    else:
        h7_rs = ".x29 .x5"
        h7_expr = "(BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans (hinv_le j hjk) hle_cur"

    if not is_largest:
        inv_st_ty = f"(∀ (j : Nat) (hj : j < bi), {strict_rel} (xs[bi]'(by omega)) (xs[j]'(by omega)))"
        inv_st_out = f"(∀ (j : Nat) (hj : j < xs.length), j < bi' → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        inv_st_join = f"(∀ (j : Nat) (hj : j < bi1), {strict_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega)))"
        skip_true_st_proof = "exact hinv_st"
        upd_block = f"""          have hst_cur : {strict_rel} (xs[k]'hk_lt) (xs[bi]'hbi_lt) := {skip_false_st}
          refine ⟨4, s4, k, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2_raw, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
          · simp [s4, hs3_pc]; rfl
          · simp [s4, s3, s2, s1, hsc]
          · simp [s4, s3, s2, s1, hsm]
          · simp [s4, s3, s2, s1, hx1]
          · simp [s4, s3, s2, s1, hx10]
          · simp [s4, s3, s2, s1, hx11]
          · simp [s4, s3, s2, s1, hx7]
          · simp [s4, s3, s2, s1, hx7]
          · simp [s4, s3, s2, hs1_x29]
          · simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact {upd_le}
            · have hjeq : j = k := by omega
              subst hjeq
              exact ule_refl _
          · intro j hj
            exact {upd_st}"""
        end_st_zero = "intro j _ hlt; exact hinv1_st j hlt"
        pro_st_base = "(fun j hj => by omega)"
        single_st_proof = "fun j hj hlt => by omega"
    else:
        inv_st_ty = f"(∀ (j : Nat) (hj : j < k), bi < j → {strict_rel} (xs[bi]'(by omega)) (xs[j]'(by omega)))"
        inv_st_out = f"(∀ (j : Nat) (hj : j < xs.length), bi' < j → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        inv_st_join = f"(∀ (j : Nat) (hj : j < k + 1), bi1 < j → {strict_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega)))"
        skip_true_st_proof = f"""intro j hj hgt
            by_cases hjk : j < k
            · exact hinv_st j hjk hgt
            · have hjeq : j = k := by omega
              subst hjeq
              exact {skip_true_st}"""
        upd_block = f"""          have hle_cur : {le_rel} (xs[k]'hk_lt) (xs[bi]'hbi_lt) := {skip_false_le}
          refine ⟨4, s4, k, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2_raw, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
          · simp [s4, hs3_pc]; rfl
          · simp [s4, s3, s2, s1, hsc]
          · simp [s4, s3, s2, s1, hsm]
          · simp [s4, s3, s2, s1, hx1]
          · simp [s4, s3, s2, s1, hx10]
          · simp [s4, s3, s2, s1, hx11]
          · simp [s4, s3, s2, s1, hx7]
          · simp [s4, s3, s2, s1, hx7]
          · simp [s4, s3, s2, hs1_x29]
          · simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact {upd_le}
            · have hjeq : j = k := by omega
              subst hjeq
              exact ule_refl _
          · intro j hj hgt; omega"""
        end_st_zero = "intro j hj hgt; exact hinv1_st j (by omega) hgt"
        pro_st_base = "(fun j hj hgt => by omega)"
        single_st_proof = "fun j hj hgt => by omega"

    if tie == "any":
        final_ret = "refine ⟨by rw [hto]; exact hbi', fun j hj => by simpa only [hto] using hdone_le j hj, trivial⟩"
        single_ret = """refine ⟨by rw [hto]; omega, fun j hj => ?_, trivial⟩
      cases j with | zero => simpa only [hto] using ule_refl (xs[0]'(by omega)) | succ _ => omega"""
    else:
        final_ret = """refine ⟨by rw [hto]; exact hbi', fun j hj => ?_, fun j hj hlt => ?_⟩
      · simpa only [hto] using hdone_le j hj
      · rw [hto] at hlt; simpa only [hto] using hdone_st j hj hlt"""
        single_ret = f"""refine ⟨by rw [hto]; omega, fun j hj => ?_, {single_st_proof}⟩
      cases j with | zero => simpa only [hto] using ule_refl (xs[0]'(by omega)) | succ _ => omega"""

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{COMMON_PURE_HELPERS}{ORDER_HELPERS}
theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.ADDI .x6  .x10 0#12) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.ADDI .x7  .x10 8#12) rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.BGEU .x7  .x11 28#13) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.LD   .x29 .x7  0#12) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ ({instr_lean}) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.ADDI .x5  .x29 0#12) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.ADDI .x7  .x7  8#12) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20))) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.SUB  .x10 .x6  .x10) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.SRLI .x10 .x10 3#6)  rfl rfl (by decide)
  have hcode14 := fetch_at 14 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hepi : ∀ (s : MachineState) (bi : Nat),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 48#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      bi < xs.length →
      ∃ s', stepN 3 s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = BitVec.ofNat 64 bi ∧
        s'.cost = s.cost + {{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }} := by
    intro s bi hsc hpc hx1 hx10 hx6 hbi
    have hs1 : step s = some (((s.setReg .x10 (s.getReg .x6 - s.getReg .x10)).setPC (s.pc + 4#64)).addCost {{ alu := 1 }}) :=
      step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact hcode12)
    let s1 := (((s.setReg .x10 (s.getReg .x6 - s.getReg .x10)).setPC (s.pc + 4#64)).addCost {{ alu := 1 }})
    have hs1_pc : s1.pc = CODE_BASE + 52#64 := by simp [s1, hpc]; rfl
    have hs2 : step s1 = some (((s1.setReg .x10 (BitVec.ushiftRight (s1.getReg .x10) 3)).setPC (s1.pc + 4#64)).addCost {{ alu := 1 }}) :=
      step_SRLI s1 .x10 .x10 3#6 (by simp only [s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs1_pc]; exact hcode13)
    let s2 := (((s1.setReg .x10 (BitVec.ushiftRight (s1.getReg .x10) 3)).setPC (s1.pc + 4#64)).addCost {{ alu := 1 }})
    have hs2_pc : s2.pc = CODE_BASE + 56#64 := by simp [s2, hs1_pc]; rfl
    have hs2_x1 : s2.getReg .x1 = HALT_ADDR := by simp [s2, s1, hx1]
    have halign_halt : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hs2_x1]; rfl
    have hs3 : step s2 = some (((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }}) :=
      step_JALR s2 .x0 .x1 0#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs2_pc]; exact hcode14) halign_halt
    let s3 := (((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }})
    refine ⟨s3, ?_, ?_, ?_, ?_⟩
    · rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
    · simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2_x1]; rfl
    · simp only [s3, s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
        MachineState.setReg_x0, MachineState.getReg_setReg_same _ .x10 _ (by decide), hx6, hx10]
      exact epilogue_index_of_ptr bi (by omega)
    · simp only [s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
      rw [CostVec.add_assoc, CostVec.add_assoc]; rfl
  have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      (hbi : bi < k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs[bi]'(by omega) →
      (∀ (j : Nat) (hj : j < k), {le_rel} (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      {inv_st_ty} →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧
        s'.cost.le (s.cost + {{ alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }}) ∧
        ∃ bi', ∃ hbi' : bi' < xs.length,
          s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi') ∧
          (∀ (j : Nat) (hj : j < xs.length), {le_rel} (xs[bi']'hbi') (xs[j]'hj)) ∧
          {inv_st_out} := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
      have hk_lt : k < xs.length := by omega
      have hbi_lt : bi < xs.length := by omega
      have hvalid_k : isValidAlignedAddr (s.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx7, add_zero_imm]
        exact inBase_valid_dword k (by omega)
      have hs1 : step s = some (((s.setReg .x29 (readDword s.mem (s.getReg .x7 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) :=
        step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact hcode6) hvalid_k
      let s1 := (((s.setReg .x29 (readDword s.mem (s.getReg .x7 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }})
      have hs1_pc : s1.pc = CODE_BASE + 28#64 := by simp [s1, hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by simp [s1, hsc]
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx7, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs1_x5 : s1.getReg .x5 = xs[bi]'hbi_lt := by simp [s1, hx5]
      have hs2_raw := {step_thm} s1 {h7_rs} 12#13 (by rw [hs1_code, hs1_pc]; exact hcode7) (by decide) (fun _ => by rw [hs1_pc]; rfl)
      have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hs1_pc]; rfl
      have hs2_f : s1.pc + 4#64 = CODE_BASE + 32#64 := by rw [hs1_pc]; rfl
      rw [hs2_t, hs2_f] at hs2_raw
      have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
          stepN st_mid s = some s_skip ∧
          s_skip.pc = CODE_BASE + 40#64 ∧
          s_skip.code = loadWords CODE_BASE candidateWords ∧
          s_skip.mem = initMemWords IN_BASE xs ∧
          s_skip.getReg .x1 = HALT_ADDR ∧
          s_skip.getReg .x10 = IN_BASE ∧
          s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
          s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
          s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1) ∧
          s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
          s_skip.cost.le (s.cost + {{ alu := 2, mem := 1, branch := 1, mulDiv := 0 }}) ∧
          (∀ (j : Nat) (hj : j < k + 1), {le_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
          {inv_st_join} := by
        cases hcond : {h7_expr} with
        | true =>
          rw [hs1_x29, hs1_x5, hcond] at hs2_raw
          simp only [↓reduceIte] at hs2_raw
          let s2 := ((s1.setPC (CODE_BASE + 40#64)).addCost {{ branch := 1 }})
          refine ⟨2, s2, bi, by omega, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2_raw, stepN_zero]
          · simp [s2, s1, hsc]
          · simp [s2, s1, hsm]
          · simp [s2, s1, hx1]
          · simp [s2, s1, hx10]
          · simp [s2, s1, hx11]
          · simp [s2, s1, hx7]
          · simp [s2, s1, hx6]
          · simp [s2, s1, hx5]
          · simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact hinv_le j hjk
            · have hjeq : j = k := by omega
              subst hjeq
              exact {skip_true_le}
          · {skip_true_st_proof}
        | false =>
          rw [hs1_x29, hs1_x5, hcond] at hs2_raw
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
          let s2 := ((s1.setPC (CODE_BASE + 32#64)).addCost {{ branch := 1 }})
          have hs3 : step s2 = some (((s2.setReg .x5 (s2.getReg .x29 + BitVec.signExtend 64 0#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }}) :=
            step_ADDI s2 .x5 .x29 0#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode8)
          let s3 := (((s2.setReg .x5 (s2.getReg .x29 + BitVec.signExtend 64 0#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }})
          have hs3_pc : s3.pc = CODE_BASE + 36#64 := by simp [s3, s2]; rfl
          have hs4 : step s3 = some (((s3.setReg .x6 (s3.getReg .x7 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost {{ alu := 1 }}) :=
            step_ADDI s3 .x6 .x7 0#12 (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode9)
          let s4 := (((s3.setReg .x6 (s3.getReg .x7 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost {{ alu := 1 }})
{upd_block}
      obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
              hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
      have hs_inc : step s_skip = some (((s_skip.setReg .x7 (s_skip.getReg .x7 + BitVec.signExtend 64 8#12)).setPC (s_skip.pc + 4#64)).addCost {{ alu := 1 }}) :=
        step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact hcode10)
      let s_inc := (((s_skip.setReg .x7 (s_skip.getReg .x7 + BitVec.signExtend 64 8#12)).setPC (s_skip.pc + 4#64)).addCost {{ alu := 1 }})
      have hs_inc_pc : s_inc.pc = CODE_BASE + 44#64 := by simp [s_inc, hsk_pc]; rfl
      have hs_inc_x7 : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp only [s_inc, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x7 _ (by decide), hsk_x7]
        exact ptr_add8 k (by omega)
      have hs_inc_x11 : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
        simp [s_inc, hsk_x11]
      have halign_back : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = true →
          isAlignedPC (s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20))) = true := by
        intro _; rw [hs_inc_pc]; rfl
      have hs_br : step s_inc = some ((s_inc.setPC (if BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) then s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) else s_inc.pc + 4#64)).addCost {{ branch := 1 }}) :=
        step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20))
          (by simp only [s_inc, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsk_code, hs_inc_pc]; exact hcode11)
          (by decide) halign_back
      let s_br := ((s_inc.setPC (if BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) then s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) else s_inc.pc + 4#64)).addCost {{ branch := 1 }})
      have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
        rw [hs_inc_x7, hs_inc_x11]
        exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
      have hrun_iter : stepN (st_mid + 2) s = some s_br := by
        apply stepN_trans hrun_mid
        rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero]
      have hcost_br : s_br.cost.le (s.cost + {{ alu := 3, mem := 1, branch := 2, mulDiv := 0 }}) := by
        have ⟨ha, hm, hb, hd⟩ := hsk_cost
        simp only [s_br, s_inc, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < xs.length) := by omega
        have hbr_pc : s_br.pc = CODE_BASE + 48#64 := by
          simp only [s_br, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, hs_inc_pc]
          rfl
        refine ⟨st_mid + 2, s_br, hrun_iter, hbr_pc, ?_, ?_, ?_, ?_, bi1, by omega, ?_, ?_, ?_⟩
        · simp [s_br, s_inc, hsk_code]
        · simp [s_br, s_inc, hsk_x1]
        · simp [s_br, s_inc, hsk_x10]
        · have ⟨ha, hm, hb, hd⟩ := hcost_br
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
        · simp [s_br, s_inc, hsk_x6]
        · intro j hj; exact hinv1_le j (by omega)
        · {end_st_zero}
      | succ rem'' =>
        have hlt_rem : k + 1 < xs.length := by omega
        have hbr_pc : s_br.pc = CODE_BASE + 24#64 := by
          simp only [s_br, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_true hlt_rem, ↓reduceIte, hs_inc_pc]
          rfl
        have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩ :=
          ih s_br (k + 1) bi1 (by omega) (by omega)
            (by simp [s_br, s_inc, hsk_code])
            (by simp [s_br, s_inc, hsk_mem])
            hbr_pc
            (by simp [s_br, s_inc, hsk_x1])
            (by simp [s_br, s_inc, hsk_x10])
            (by simp [s_br, hs_inc_x11])
            (by simp [s_br, hs_inc_x7])
            hbi1
            (by simp [s_br, s_inc, hsk_x6])
            (by simp [s_br, s_inc, hsk_x5])
            hinv1_le
            hinv1_st
        refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
          hend_pc, hend_code, hend_x1, hend_x10, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
        have ⟨ha1, hm1, hb1, hd1⟩ := hcost_br
        have ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  let s0 := initPureState candidateWords xs arg
  have hvalid0 : isValidAlignedAddr (s0.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
    simp only [s0, initPureState_x10, add_zero_imm]
    exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)
  have hp0 : step s0 = some (((s0.setReg .x5 (readDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s0.pc + 4#64)).addCost {{ mem := 1 }}) :=
    step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0) hvalid0
  let p1 := (((s0.setReg .x5 (readDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s0.pc + 4#64)).addCost {{ mem := 1 }})
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by simp [p1, s0]
  have hp1 : step p1 = some (((p1.setReg .x6 (p1.getReg .x10 + BitVec.signExtend 64 0#12)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI p1 .x6 .x10 0#12 (by simp only [p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp1_pc]; exact hcode1)
  let p2 := (((p1.setReg .x6 (p1.getReg .x10 + BitVec.signExtend 64 0#12)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }})
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by simp [p2, hp1_pc]; rfl
  have hp2 : step p2 = some (((p2.setReg .x11 (p2.getReg .x11 <<< 3)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_SLLI p2 .x11 .x11 3#6 (by simp only [p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp2_pc]; exact hcode2)
  let p3 := (((p2.setReg .x11 (p2.getReg .x11 <<< 3)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }})
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by simp [p3, hp2_pc]; rfl
  have hp3 : step p3 = some (((p3.setReg .x11 (p3.getReg .x10 + p3.getReg .x11)).setPC (p3.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADD p3 .x11 .x10 .x11 (by simp only [p3, p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp3_pc]; exact hcode3)
  let p4 := (((p3.setReg .x11 (p3.getReg .x10 + p3.getReg .x11)).setPC (p3.pc + 4#64)).addCost {{ alu := 1 }})
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by simp [p4, hp3_pc]; rfl
  have hp4 : step p4 = some (((p4.setReg .x7 (p4.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (p4.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI p4 .x7 .x10 8#12 (by simp only [p4, p3, p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp4_pc]; exact hcode4)
  let p5 := (((p4.setReg .x7 (p4.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (p4.pc + 4#64)).addCost {{ alu := 1 }})
  have hp5_pc : p5.pc = CODE_BASE + 20#64 := by simp [p5, hp4_pc]; rfl
  have hp5_x7 : p5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
    simp [p5, p4, p3, p2, p1, s0]
  have hp5_x11 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp [p5, p4, p3, p2, p1, s0]
    rw [sll3_mul8 xs.length hmax]
  have hp5_x5 : p5.getReg .x5 = xs[0]'(by omega) := by
    simp [p5, p4, p3, p2, p1, s0]
    have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h0']
    exact readDword_initPureMem xs 0 (by omega) hmax
  have hp5_x6 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
    simp [p5, p4, p3, p2, p1, s0]
  have halign_done : (!BitVec.ult (p5.getReg .x7) (p5.getReg .x11)) = true →
      isAlignedPC (p5.pc + BitVec.signExtend 64 28#13) = true := by
    intro _; rw [hp5_pc]; rfl
  have hp5 : step p5 = some ((p5.setPC (if !BitVec.ult (p5.getReg .x7) (p5.getReg .x11) then p5.pc + BitVec.signExtend 64 28#13 else p5.pc + 4#64)).addCost {{ branch := 1 }}) :=
    step_BGEU p5 .x7 .x11 28#13
      (by simp only [p5, p4, p3, p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp5_pc]; exact hcode5)
      (by decide) halign_done
  let p6 := ((p5.setPC (if !BitVec.ult (p5.getReg .x7) (p5.getReg .x11) then p5.pc + BitVec.signExtend 64 28#13 else p5.pc + 4#64)).addCost {{ branch := 1 }})
  have hrun_pro : stepN 6 s0 = some p6 := by
    rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1, stepN_cons 3 p2 p3 hp2,
        stepN_cons 2 p3 p4 hp3, stepN_cons 1 p4 p5 hp4, stepN_cons 0 p5 p6 hp5, stepN_zero]
  have hp6_cost : p6.cost = {{ alu := 4, mem := 1, branch := 1, mulDiv := 0 }} := by
    simp only [p6, p5, p4, p3, p2, p1, s0, MachineState.cost_addCost, MachineState.cost_setPC,
      MachineState.cost_setReg, initPureState_cost]
    rfl
  have hult_pro : BitVec.ult (p5.getReg .x7) (p5.getReg .x11) = decide (1 < xs.length) := by
    rw [hp5_x7, hp5_x11]
    exact ptr_ult_iff 1 xs.length (by unfold MAX_ARRAY_LEN; omega) hmax
  by_cases h1lt : 1 < xs.length
  · have hp6_pc : p6.pc = CODE_BASE + 24#64 := by
      simp only [p6, MachineState.pc_addCost, MachineState.pc_setPC, hult_pro, decide_eq_true h1lt,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5_pc]
      rfl
    have ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_x10, hdone_cost, bi', hbi', hdone_x6, hdone_le, hdone_st⟩ :=
      hloop (xs.length - 1) p6 1 0 (by omega) (by omega)
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        hp6_pc
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, hp5_x11])
        (by simp [p6, hp5_x7])
        (by omega)
        (by simp [p6, hp5_x6])
        (by simp [p6, hp5_x5])
        (fun j hj => by cases j with | zero => exact ule_refl _ | succ _ => omega)
        {pro_st_base}
    have ⟨s_fin, hrun_epi, hfin_pc, hfin_x10, hfin_cost⟩ :=
      hepi s_done bi' hdone_code hdone_pc hdone_x1 hdone_x10 hdone_x6 hbi'
    refine ⟨(6 + st_l) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, hfin_pc, ?_, ?_⟩
    · rw [hfin_cost]
      rw [hp6_cost] at hdone_cost
      have ⟨ha, hm, hb, hd⟩ := hdone_cost
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
    · have hto : (s_fin.getReg .x10).toNat = bi' := by
        rw [hfin_x10]; exact bv64_toNat_ofNat_lt bi' (by omega)
      {final_ret}
  · have hlen1 : xs.length = 1 := by omega
    have hp6_pc : p6.pc = CODE_BASE + 48#64 := by
      simp only [p6, MachineState.pc_addCost, MachineState.pc_setPC, hult_pro, decide_eq_false h1lt,
        Bool.not_false, ↓reduceIte, hp5_pc]
      rfl
    have ⟨s_fin, hrun_epi, hfin_pc, hfin_x10, hfin_cost⟩ :=
      hepi p6 0
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        hp6_pc
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, hp5_x6])
        (by omega)
    refine ⟨6 + 3, s_fin, stepN_trans hrun_pro hrun_epi, hfin_pc, ?_, ?_⟩
    · rw [hfin_cost, hp6_cost]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen1]
    · have hto : (s_fin.getReg .x10).toNat = 0 := by
        rw [hfin_x10]; rfl
      {single_ret}
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


def compile_extremum_naive(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    """Indexed `i * 8` loop (14 words = 56 bytes, higher alu=5*n & branch=3*n cost)."""
    tie = spec.task_param or "smallest"
    is_largest = (tie == "largest")
    w7, step_thm, instr_lean, _, le_rel, strict_rel, mode = extremum_branch_info(
        spec.task_family, tie
    )
    words = [
        LD(5, 10, 0),       # 0:  best_val = xs[0]
        ADDI(6, 0, 0),      # 1:  best_idx = 0
        ADDI(7, 0, 1),      # 2:  i = 1
        BGEU(7, 11, 36),    # 3:  if i >= n goto done (pc+48)
        SLLI(28, 7, 3),     # 4:  off = i * 8
        ADD(28, 10, 28),    # 5:  addr = IN_BASE + off
        LD(29, 28, 0),      # 6:  cur = xs[i]
        w7,                 # 7:  if skip goto skip (pc+40)
        ADDI(5, 29, 0),     # 8:  best_val = cur
        ADDI(6, 7, 0),      # 9:  best_idx = i
        ADDI(7, 7, 1),      # 10: i += 1
        JAL(0, -32),        # 11: goto loop (pc+12)
        ADDI(10, 6, 0),     # 12: a0 = best_idx
        JALR(0, 1, 0),      # 13: ret
    ]
    cost = LinearCost(5, 0, 1, 0, 3, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if mode == "min_small":
        h7_rs = ".x29 .x5"
        h7_expr = "(!BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt))"
        skip_true_le = "by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond"
        skip_false_st = "by simp only [Bool.not_eq_false'] at hcond; exact hcond"
        upd_le = "ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)"
        upd_st = "ult_of_ult_ule hst_cur (hinv_le j hj)"
    elif mode == "max_small":
        h7_rs = ".x5 .x29"
        h7_expr = "(!BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk_lt))"
        skip_true_le = "by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond"
        skip_false_st = "by simp only [Bool.not_eq_false'] at hcond; exact hcond"
        upd_le = "ule_trans (hinv_le j hjk) (ule_of_ult hst_cur)"
        upd_st = "ult_of_ule_ult (hinv_le j hj) hst_cur"
    elif mode == "min_large":
        h7_rs = ".x5 .x29"
        h7_expr = "(BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans hle_cur (hinv_le j hjk)"
    else:
        h7_rs = ".x29 .x5"
        h7_expr = "(BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans (hinv_le j hjk) hle_cur"

    if not is_largest:
        inv_st_ty = f"(∀ (j : Nat) (hj : j < bi), {strict_rel} (xs[bi]'(by omega)) (xs[j]'(by omega)))"
        inv_st_out = f"(∀ (j : Nat) (hj : j < xs.length), j < bi' → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        inv_st_join = f"(∀ (j : Nat) (hj : j < bi1), {strict_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega)))"
        skip_true_st_proof = "exact hinv_st"
        upd_tail = f"""          have hst_cur : {strict_rel} (xs[k]'hk_lt) (xs[bi]'hbi_lt) := {skip_false_st}
          refine ⟨7, s7, k, by omega,
            by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                   stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                   stepN_cons 0 s6 s7 hs7, stepN_zero],
            hs7_pc, hs7_code, hs7_mem, hs7_x1, hs7_x10, hs7_x11, hs7_x7, hs7_x6, hs7_x5, ?_, ?_, ?_⟩
          · rw [hs7_cost, hs6_cost, hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact {upd_le}
            · have hjeq : j = k := by omega
              subst hjeq
              exact ule_refl _
          · intro j hj
            exact {upd_st}"""
        end_st_zero = "intro j _ hlt; exact hinv_st j hlt"
        pro_st_base = "(fun j hj => by omega)"
    else:
        inv_st_ty = f"(∀ (j : Nat) (hj : j < k), bi < j → {strict_rel} (xs[bi]'(by omega)) (xs[j]'(by omega)))"
        inv_st_out = f"(∀ (j : Nat) (hj : j < xs.length), bi' < j → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        inv_st_join = f"(∀ (j : Nat) (hj : j < k + 1), bi1 < j → {strict_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega)))"
        skip_true_st_proof = f"""intro j hj hgt
            by_cases hjk : j < k
            · exact hinv_st j hjk hgt
            · have hjeq : j = k := by omega
              subst hjeq
              exact {skip_true_st}"""
        upd_tail = f"""          have hle_cur : {le_rel} (xs[k]'hk_lt) (xs[bi]'hbi_lt) := {skip_false_le}
          refine ⟨7, s7, k, by omega,
            by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                   stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                   stepN_cons 0 s6 s7 hs7, stepN_zero],
            hs7_pc, hs7_code, hs7_mem, hs7_x1, hs7_x10, hs7_x11, hs7_x7, hs7_x6, hs7_x5, ?_, ?_, ?_⟩
          · rw [hs7_cost, hs6_cost, hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact {upd_le}
            · have hjeq : j = k := by omega
              subst hjeq
              exact ule_refl _
          · intro j hj hgt; omega"""
        end_st_zero = "intro j hj hgt; exact hinv_st j (by omega) hgt"
        pro_st_base = "(fun j hj hgt => by omega)"

    if tie == "any":
        final_ret = "refine ⟨by rw [hto]; exact hbi', fun j hj => by simpa only [hto] using hdone_le j hj, trivial⟩"
    else:
        final_ret = """refine ⟨by rw [hto]; exact hbi', fun j hj => ?_, fun j hj hlt => ?_⟩
    · simpa only [hto] using hdone_le j hj
    · rw [hto] at hlt; simpa only [hto] using hdone_st j hj hlt"""

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{ORDER_HELPERS}
private theorem bv64_add_one (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ult_ofNat (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (BitVec.ofNat 64 k) (BitVec.ofNat 64 n) = decide (k < n) := by
  unfold BitVec.ult
  rw [bv64_toNat_ofNat_lt k hk, bv64_toNat_ofNat_lt n hn]

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.ADDI .x6  .x0  0#12) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.ADDI .x7  .x0  1#12) rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.BGEU .x7  .x11 36#13) rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.SLLI .x28 .x7  3#6)  rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.ADD  .x28 .x10 .x28) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ ({instr_lean}) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.ADDI .x5  .x29 0#12) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.ADDI .x7  .x7  1#12) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.JAL  .x0  (BitVec.ofNat 21 (2097152 - 32))) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.ADDI .x10 .x6  0#12) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (_hsum : k + rem = xs.length),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 12#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = BitVec.ofNat 64 xs.length →
      s.getReg .x7 = BitVec.ofNat 64 k →
      (hbi : bi < k) →
      s.getReg .x6 = BitVec.ofNat 64 bi →
      s.getReg .x5 = xs[bi]'(by omega) →
      (∀ (j : Nat) (hj : j < k), {le_rel} (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      {inv_st_ty} →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.cost.le (s.cost + {{ alu := 5 * rem, mem := rem, branch := 3 * rem + 1, mulDiv := 0 }}) ∧
        ∃ bi', ∃ hbi' : bi' < xs.length,
          s'.getReg .x6 = BitVec.ofNat 64 bi' ∧
          (∀ (j : Nat) (hj : j < xs.length), {le_rel} (xs[bi']'hbi') (xs[j]'hj)) ∧
          {inv_st_out} := by
    intro rem
    induction rem with
    | zero =>
      intro s k bi hsum hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
      have hult : BitVec.ult (s.getReg .x7) (s.getReg .x11) = false := by
        rw [hx7, hx11, bv64_ult_ofNat k xs.length (by omega) hmax]
        exact decide_eq_false (by omega)
      have hs1_raw := step_BGEU s .x7 .x11 36#13 (by rw [hsc, hpc]; exact hcode3) (by decide) (fun _ => by rw [hpc]; rfl)
      rw [hult] at hs1_raw; simp only [Bool.not_false, ↓reduceIte] at hs1_raw
      obtain ⟨s1, hs1, hs1_pc, hs1_code, _, hs1_cost, hs1_reg⟩ := mk_step_pc hs1_raw
      refine ⟨1, s1, by rw [stepN_one]; exact hs1, by rw [hs1_pc, hpc]; rfl, by rw [hs1_code, hsc],
        by rw [hs1_reg, hx1], ?_, bi, by omega, by rw [hs1_reg, hx6],
        fun j hj => hinv_le j (by omega), by {end_st_zero}⟩
      rw [hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    | succ rem' ih =>
      intro s k bi hsum hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
      have hk_lt : k < xs.length := by omega
      have hbi_lt : bi < xs.length := by omega
      have hult : BitVec.ult (s.getReg .x7) (s.getReg .x11) = true := by
        rw [hx7, hx11, bv64_ult_ofNat k xs.length (by omega) hmax]
        exact decide_eq_true hk_lt
      have hs1_raw := step_BGEU s .x7 .x11 36#13 (by rw [hsc, hpc]; exact hcode3) (by decide) (fun _ => by rw [hpc]; rfl)
      rw [hult] at hs1_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs1_raw
      obtain ⟨s1, hs1, hs1_pc', hs1_code', hs1_mem', hs1_cost, hs1_reg⟩ := mk_step_pc hs1_raw
      have hs1_pc : s1.pc = CODE_BASE + 16#64 := by rw [hs1_pc', hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by rw [hs1_code', hsc]
      have hs1_mem : s1.mem = initMemWords IN_BASE xs := by rw [hs1_mem', hsm]
      obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ :=
        mk_step_reg (by decide) (step_SLLI s1 .x28 .x7 3#6 (by rw [hs1_code, hs1_pc]; exact hcode4))
      have hs2_pc : s2.pc = CODE_BASE + 20#64 := by rw [hs2_pc', hs1_pc]; rfl
      have hs2_code : s2.code = loadWords CODE_BASE candidateWords := by rw [hs2_code', hs1_code]
      have hs2_mem : s2.mem = initMemWords IN_BASE xs := by rw [hs2_mem', hs1_mem]
      obtain ⟨s3, hs3, hs3_pc', hs3_code', hs3_mem', hs3_cost, hs3_reg⟩ :=
        mk_step_reg (by decide) (step_ADD s2 .x28 .x10 .x28 (by rw [hs2_code, hs2_pc]; exact hcode5))
      have hs3_pc : s3.pc = CODE_BASE + 24#64 := by rw [hs3_pc', hs2_pc]; rfl
      have hs3_code : s3.code = loadWords CODE_BASE candidateWords := by rw [hs3_code', hs2_code]
      have hs3_mem : s3.mem = initMemWords IN_BASE xs := by rw [hs3_mem', hs2_mem]
      have hs3_x28 : s3.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) := by
        rw [hs3_reg]; simp only [↓reduceIte]; simp [hs2_reg, hs1_reg, hx10, hx7]
        exact sll3_mul8 k (by omega)
      have hvalid_k : isValidAlignedAddr (s3.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hs3_x28, add_zero_imm]; exact inBase_valid_dword k (by omega)
      obtain ⟨s4, hs4, hs4_pc', hs4_code', hs4_mem', hs4_cost, hs4_reg⟩ :=
        mk_step_reg (by decide) (step_LD s3 .x29 .x28 0#12 (by rw [hs3_code, hs3_pc]; exact hcode6) hvalid_k)
      have hs4_pc : s4.pc = CODE_BASE + 28#64 := by rw [hs4_pc', hs3_pc]; rfl
      have hs4_code : s4.code = loadWords CODE_BASE candidateWords := by rw [hs4_code', hs3_code]
      have hs4_mem : s4.mem = initMemWords IN_BASE xs := by rw [hs4_mem', hs3_mem]
      have hs4_x29 : s4.getReg .x29 = xs[k]'hk_lt := by
        rw [hs4_reg]; simp only [↓reduceIte]; rw [hs3_mem, hs3_x28, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs4_x5 : s4.getReg .x5 = xs[bi]'hbi_lt := by
        simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx5]
      have hs4_x1 : s4.getReg .x1 = HALT_ADDR := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1]
      have hs4_x10 : s4.getReg .x10 = IN_BASE := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10]
      have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11]
      have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 k := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx7]
      have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 bi := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx6]
      have hs5_raw := {step_thm} s4 {h7_rs} 12#13 (by rw [hs4_code, hs4_pc]; exact hcode7) (by decide) (fun _ => by rw [hs4_pc]; rfl)
      have hs5_t : s4.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hs4_pc]; rfl
      have hs5_f : s4.pc + 4#64 = CODE_BASE + 32#64 := by rw [hs4_pc]; rfl
      rw [hs5_t, hs5_f] at hs5_raw
      have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
          stepN st_mid s = some s_skip ∧
          s_skip.pc = CODE_BASE + 40#64 ∧
          s_skip.code = loadWords CODE_BASE candidateWords ∧
          s_skip.mem = initMemWords IN_BASE xs ∧
          s_skip.getReg .x1 = HALT_ADDR ∧
          s_skip.getReg .x10 = IN_BASE ∧
          s_skip.getReg .x11 = BitVec.ofNat 64 xs.length ∧
          s_skip.getReg .x7 = BitVec.ofNat 64 k ∧
          s_skip.getReg .x6 = BitVec.ofNat 64 bi1 ∧
          s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
          s_skip.cost.le (s.cost + {{ alu := 4, mem := 1, branch := 2, mulDiv := 0 }}) ∧
          (∀ (j : Nat) (hj : j < k + 1), {le_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
          {inv_st_join} := by
        cases hcond : {h7_expr} with
        | true =>
          rw [hs4_x29, hs4_x5, hcond] at hs5_raw
          simp only [↓reduceIte] at hs5_raw
          obtain ⟨s5, hs5, hs5_pc, hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
          refine ⟨5, s5, bi, by omega,
            by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
                   stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
            hs5_pc, by rw [hs5_code', hs4_code], by rw [hs5_mem', hs4_mem],
            by rw [hs5_reg, hs4_x1], by rw [hs5_reg, hs4_x10], by rw [hs5_reg, hs4_x11],
            by rw [hs5_reg, hs4_x7], by rw [hs5_reg, hs4_x6], by rw [hs5_reg, hs4_x5], ?_, ?_, ?_⟩
          · rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact hinv_le j hjk
            · have hjeq : j = k := by omega
              subst hjeq
              exact {skip_true_le}
          · {skip_true_st_proof}
        | false =>
          rw [hs4_x29, hs4_x5, hcond] at hs5_raw
          simp only [Bool.false_eq_true, ↓reduceIte] at hs5_raw
          obtain ⟨s5, hs5, hs5_pc, hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
          have hs5_code : s5.code = loadWords CODE_BASE candidateWords := by rw [hs5_code', hs4_code]
          have hs5_mem : s5.mem = initMemWords IN_BASE xs := by rw [hs5_mem', hs4_mem]
          obtain ⟨s6, hs6, hs6_pc', hs6_code', hs6_mem', hs6_cost, hs6_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI s5 .x5 .x29 0#12 (by rw [hs5_code, hs5_pc]; exact hcode8))
          have hs6_pc : s6.pc = CODE_BASE + 36#64 := by rw [hs6_pc', hs5_pc]; rfl
          have hs6_code : s6.code = loadWords CODE_BASE candidateWords := by rw [hs6_code', hs5_code]
          have hs6_mem : s6.mem = initMemWords IN_BASE xs := by rw [hs6_mem', hs5_mem]
          obtain ⟨s7, hs7, hs7_pc', hs7_code', hs7_mem', hs7_cost, hs7_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI s6 .x6 .x7 0#12 (by rw [hs6_code, hs6_pc]; exact hcode9))
          have hs7_pc : s7.pc = CODE_BASE + 40#64 := by rw [hs7_pc', hs6_pc]; rfl
          have hs7_code : s7.code = loadWords CODE_BASE candidateWords := by rw [hs7_code', hs6_code]
          have hs7_mem : s7.mem = initMemWords IN_BASE xs := by rw [hs7_mem', hs6_mem]
          have hs7_x1 : s7.getReg .x1 = HALT_ADDR := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x1]
          have hs7_x10 : s7.getReg .x10 = IN_BASE := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x10]
          have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x11]
          have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 k := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x7]
          have hs7_x6 : s7.getReg .x6 = BitVec.ofNat 64 k := by simp only [hs7_reg, hs6_reg, hs5_reg, reduceCtorEq, ↓reduceIte, hs4_x7, add_zero_imm]
          have hs7_x5 : s7.getReg .x5 = xs[k]'hk_lt := by simp only [hs7_reg, hs6_reg, hs5_reg, reduceCtorEq, ↓reduceIte, hs4_x29, add_zero_imm]
{upd_tail}
      obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
              hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
      obtain ⟨s_inc, hs_inc, hs_inc_pc', hs_inc_code', hs_inc_mem', hs_inc_cost, hs_inc_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 1#12 (by rw [hsk_code, hsk_pc]; exact hcode10))
      have hs_inc_pc : s_inc.pc = CODE_BASE + 44#64 := by rw [hs_inc_pc', hsk_pc]; rfl
      have hs_inc_code : s_inc.code = loadWords CODE_BASE candidateWords := by rw [hs_inc_code', hsk_code]
      have hs_inc_mem : s_inc.mem = initMemWords IN_BASE xs := by rw [hs_inc_mem', hsk_mem]
      have hs_inc_x7 : s_inc.getReg .x7 = BitVec.ofNat 64 (k + 1) := by
        rw [hs_inc_reg]; simp only [↓reduceIte]; rw [hsk_x7]; exact bv64_add_one k (by omega)
      have hs_jmp_raw := step_JAL s_inc .x0 (BitVec.ofNat 21 (2097152 - 32))
        (by rw [hs_inc_code, hs_inc_pc]; exact hcode11) (by decide) (by rw [hs_inc_pc]; rfl)
      simp only [MachineState.setReg_x0] at hs_jmp_raw
      obtain ⟨s_jmp, hs_jmp, hs_jmp_pc', hs_jmp_code', hs_jmp_mem', hs_jmp_cost, hs_jmp_reg⟩ := mk_step_pc hs_jmp_raw
      have hs_jmp_pc : s_jmp.pc = CODE_BASE + 12#64 := by rw [hs_jmp_pc', hs_inc_pc]; rfl
      have hrun_iter : stepN (st_mid + 2) s = some s_jmp := by
        apply stepN_trans hrun_mid
        rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_jmp hs_jmp, stepN_zero]
      have hcost_jmp : s_jmp.cost.le (s.cost + {{ alu := 5, mem := 1, branch := 3, mulDiv := 0 }}) := by
        rw [hs_jmp_cost, hs_inc_cost]
        have ⟨ha, hm, hb, hd⟩ := hsk_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩ :=
        ih s_jmp (k + 1) bi1 (by omega)
          (by rw [hs_jmp_code', hs_inc_code])
          (by rw [hs_jmp_mem', hs_inc_mem])
          hs_jmp_pc
          (by simp [hs_jmp_reg, hs_inc_reg, hsk_x1])
          (by simp [hs_jmp_reg, hs_inc_reg, hsk_x10])
          (by simp [hs_jmp_reg, hs_inc_reg, hsk_x11])
          (by rw [hs_jmp_reg, hs_inc_x7])
          hbi1
          (by simp [hs_jmp_reg, hs_inc_reg, hsk_x6])
          (by simp [hs_jmp_reg, hs_inc_reg, hsk_x5])
          hinv1_le
          hinv1_st
      refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
        hend_pc, hend_code, hend_x1, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
      have ⟨ha1, hm1, hb1, hd1⟩ := hcost_jmp
      have ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  let s0 := initPureState candidateWords xs arg
  have hvalid0 : isValidAlignedAddr (s0.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
    simp only [s0, initPureState_x10, add_zero_imm]
    exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)
  obtain ⟨p1, hp0, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0) hvalid0)
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
  obtain ⟨p2, hp1, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x6 .x0 0#12 (by rw [hp1_code, hp1_pc]; exact hcode1))
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
  have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
  obtain ⟨p3, hp2, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p2 .x7 .x0 1#12 (by rw [hp2_code, hp2_pc]; exact hcode2))
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
  have hrun_pro : stepN 3 s0 = some p3 := by
    rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1, stepN_cons 0 p2 p3 hp2, stepN_zero]
  have hp3_cost' : p3.cost = {{ alu := 2, mem := 1, branch := 0, mulDiv := 0 }} := by
    rw [hp3_cost, hp2_cost, hp1_cost]; rfl
  have hp3_x5 : p3.getReg .x5 = xs[0]'(by omega) := by
    simp only [hp3_reg, hp2_reg, hp1_reg, s0, initPureState_mem, initPureState_x10, add_zero_imm, ↓reduceIte, reduceCtorEq]
    have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
    rw [h0']
    exact readDword_initPureMem xs 0 (by omega) hmax
  have ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_cost, bi', hbi', hdone_x6, hdone_le, hdone_st⟩ :=
    hloop (xs.length - 1) p3 1 0 (by omega)
      (by rw [hp3_code', hp2_code])
      (by rw [hp3_mem', hp2_mem', hp1_mem']; rfl)
      hp3_pc
      (by simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by rw [hp3_reg]; rfl)
      (by omega)
      (by simp only [hp3_reg, hp2_reg, reduceCtorEq, ↓reduceIte]; rfl)
      hp3_x5
      (fun j hj => by cases j with | zero => exact ule_refl _ | succ _ => omega)
      {pro_st_base}
  obtain ⟨e1, he1, he1_pc', he1_code', _, he1_cost, he1_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI s_done .x10 .x6 0#12 (by rw [hdone_code, hdone_pc]; exact hcode12))
  have he1_pc : e1.pc = CODE_BASE + 52#64 := by rw [he1_pc', hdone_pc]; rfl
  have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [he1_reg]; simp [hdone_x1]
  have he2_raw := step_JALR e1 .x0 .x1 0#12 (by rw [he1_code', hdone_code, he1_pc]; exact hcode13) (by rw [he1_x1]; rfl)
  simp only [MachineState.setReg_x0] at he2_raw
  obtain ⟨e2, he2, he2_pc', _, _, he2_cost, he2_reg⟩ := mk_step_pc he2_raw
  have hrun_epi : stepN 2 s_done = some e2 := by
    rw [stepN_cons 1 s_done e1 he1, stepN_cons 0 e1 e2 he2, stepN_zero]
  refine ⟨(3 + st_l) + 2, e2, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, ?_, ?_, ?_⟩
  · rw [he2_pc', he1_x1]; rfl
  · rw [he2_cost, he1_cost]
    rw [hp3_cost'] at hdone_cost
    have ⟨ha, hm, hb, hd⟩ := hdone_cost
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
  · have he2_x10 : e2.getReg .x10 = BitVec.ofNat 64 bi' := by
      simp only [he2_reg, he1_reg, ↓reduceIte, hdone_x6, add_zero_imm]
    have hto : (e2.getReg .x10).toNat = bi' := by
      rw [he2_x10]; exact bv64_toNat_ofNat_lt bi' (by omega)
    {final_ret}
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 3, 4, 5: CmpOp helpers + contains / firstIndex / countPred
# ---------------------------------------------------------------------------

def cmp_branch_spec(op: str, off: int, negate: bool = False) -> Tuple[int, str, str, str, str]:
    neg_map = {"eq": "ne", "ne": "eq", "lt": "ge", "le": "gt", "gt": "le", "ge": "lt"}
    eff = neg_map[op] if negate else op
    imm_lean = f"{off}#13"
    if eff == "eq":
        return (BEQ(29, 12, off), "step_BEQ", f".BEQ .x29 .x12 {imm_lean}", ".x29 .x12", "(x == y)")
    elif eff == "ne":
        return (BNE(29, 12, off), "step_BNE", f".BNE .x29 .x12 {imm_lean}", ".x29 .x12", "(x != y)")
    elif eff == "lt":
        return (BLTU(29, 12, off), "step_BLTU", f".BLTU .x29 .x12 {imm_lean}", ".x29 .x12", "(BitVec.ult x y)")
    elif eff == "le":
        return (BGEU(12, 29, off), "step_BGEU", f".BGEU .x12 .x29 {imm_lean}", ".x12 .x29", "(!BitVec.ult y x)")
    elif eff == "gt":
        return (BLTU(12, 29, off), "step_BLTU", f".BLTU .x12 .x29 {imm_lean}", ".x12 .x29", "(BitVec.ult y x)")
    elif eff == "ge":
        return (BGEU(29, 12, off), "step_BGEU", f".BGEU .x29 .x12 {imm_lean}", ".x29 .x12", "(!BitVec.ult x y)")
    raise RuntimeError(f"unknown CmpOp: {op}")


def compile_contains(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    op = spec.task_param
    assert op is not None
    w3, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 20, negate=False)
    words = [
        SLLI(11, 11, 3),    # 0 (pc+0):  byte_len = n * 8
        ADD(11, 10, 11),    # 1 (pc+4):  end_ptr = IN_BASE + 8 * n
        LD(29, 10, 0),      # 2 (pc+8):  cur = *ptr
        w3,                 # 3 (pc+12): if evalCmp op cur arg goto found (pc+32)
        ADDI(10, 10, 8),    # 4 (pc+16): ptr += 8
        BLTU(10, 11, -12),  # 5 (pc+20): if ptr < end_ptr goto loop (pc+8)
        ADDI(10, 0, 0),     # 6 (pc+24): a0 = 0
        JALR(0, 1, 0),      # 7 (pc+28): ret
        ADDI(10, 0, 1),     # 8 (pc+32): a0 = 1
        JALR(0, 1, 0),      # 9 (pc+36): ret
    ]
    cost = LinearCost(1, 3, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    cond_eq_proof = "rfl" if op in ("eq", "ne", "lt", "gt") else "exact not_ult_eq_ule _ _"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{COMMON_PURE_HELPERS}{CMP_BRIDGE_LEMMA}
private theorem cmp_cond_eq (x y : Word) : {cond_xy} = evalCmp .{op} x y := by
  unfold evalCmp
  {cond_eq_proof}

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0 := fetch_at 0 _ (.SLLI .x11 .x11 3#6) rfl rfl (by decide)
  have hcode1 := fetch_at 1 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
  have hcode2 := fetch_at 2 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
  have hcode3 := fetch_at 3 _ ({instr_lean}) rfl rfl (by decide)
  have hcode4 := fetch_at 4 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
  have hcode5 := fetch_at 5 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
  have hcode6 := fetch_at 6 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode7 := fetch_at 7 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode8 := fetch_at 8 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hcode9 := fetch_at 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 8#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x12 = arg →
      (∀ (j : Nat) (hj : j < k), evalCmp .{op} (xs[j]'(by omega)) arg = false) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (s.cost + {{ alu := rem + 1, mem := rem, branch := 2 * rem + 1, mulDiv := 0 }}) ∧
        denotePureValid (.contains .{op}) xs arg (s'.getReg .x10) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hsm hpc hx1 hx10 hx11 hx12 hprev
      have hk_lt : k < xs.length := by omega
      have hvalid_k : isValidAlignedAddr (s.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx10, add_zero_imm]
        exact inBase_valid_dword k (by omega)
      have hs1 : step s = some (((s.setReg .x29 (readDword s.mem (s.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) :=
        step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode2) hvalid_k
      let s1 := (((s.setReg .x29 (readDword s.mem (s.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }})
      have hs1_pc : s1.pc = CODE_BASE + 12#64 := by simp [s1, hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by simp [s1, hsc]
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx10, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs1_x12 : s1.getReg .x12 = arg := by simp [s1, hx12]
      have hs2_raw := {step_thm} s1 {rs_lean} 20#13 (by rw [hs1_code, hs1_pc]; exact hcode3) (by decide) (fun _ => by rw [hs1_pc]; rfl)
      have hs2_t : s1.pc + BitVec.signExtend 64 20#13 = CODE_BASE + 32#64 := by rw [hs1_pc]; rfl
      have hs2_f : s1.pc + 4#64 = CODE_BASE + 16#64 := by rw [hs1_pc]; rfl
      rw [hs2_t, hs2_f, hs1_x29, hs1_x12, cmp_cond_eq] at hs2_raw
      cases hcond : evalCmp .{op} (xs[k]'hk_lt) arg with
      | true =>
        rw [hcond] at hs2_raw
        simp only [↓reduceIte] at hs2_raw
        let s2 := ((s1.setPC (CODE_BASE + 32#64)).addCost {{ branch := 1 }})
        have hs3 : step s2 = some (((s2.setReg .x10 (s2.getReg .x0 + BitVec.signExtend 64 1#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }}) :=
          step_ADDI s2 .x10 .x0 1#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode8)
        let s3 := (((s2.setReg .x10 (s2.getReg .x0 + BitVec.signExtend 64 1#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }})
        have hs3_pc : s3.pc = CODE_BASE + 36#64 := by simp [s3, s2]; rfl
        have hs3_x1 : s3.getReg .x1 = HALT_ADDR := by simp [s3, s2, s1, hx1]
        have hs4 := step_JALR s3 .x0 .x1 0#12
          (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode9)
          (by rw [hs3_x1]; rfl)
        let s4 := (((s3.setReg .x0 (s3.pc + 4#64)).setPC ((s3.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }})
        refine ⟨4, s4, ?_, ?_, ?_, ?_⟩
        · rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2_raw, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
        · simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3_x1]; rfl
        · simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
        · have hx10_fin : s4.getReg .x10 = 1#64 := by simp [s4, s3]
          rw [hx10_fin]
          exact ⟨Or.inr rfl, ⟨fun _ => ⟨k, hk_lt, hcond⟩, fun _ => rfl⟩⟩
      | false =>
        rw [hcond] at hs2_raw
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
        let s2 := ((s1.setPC (CODE_BASE + 16#64)).addCost {{ branch := 1 }})
        have hs3 : step s2 = some (((s2.setReg .x10 (s2.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }}) :=
          step_ADDI s2 .x10 .x10 8#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode4)
        let s3 := (((s2.setReg .x10 (s2.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }})
        have hs3_pc : s3.pc = CODE_BASE + 20#64 := by simp [s3, s2]; rfl
        have hs3_x10 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
          simp [s3, s2, s1, hx10]
          exact ptr_add8 k (by omega)
        have hs3_x11 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          simp [s3, s2, s1, hx11]
        have hs4 := step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12))
          (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode5)
          (by decide) (fun _ => by rw [hs3_pc]; rfl)
        let s4 := ((s3.setPC (if BitVec.ult (s3.getReg .x10) (s3.getReg .x11) then s3.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 12)) else s3.pc + 4#64)).addCost {{ branch := 1 }})
        have hult_br : BitVec.ult (s3.getReg .x10) (s3.getReg .x11) = decide (k + 1 < xs.length) := by
          rw [hs3_x10, hs3_x11]
          exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
        have hrun4 : stepN 4 s = some s4 := by
          rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2_raw, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
        have hprev1 : ∀ (j : Nat) (hj : j < k + 1), evalCmp .{op} (xs[j]'(by omega)) arg = false := by
          intro j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have hjeq : j = k := by omega
            subst hjeq
            exact hcond
        cases rem' with
        | zero =>
          have hnotlt : ¬ (k + 1 < xs.length) := by omega
          have hs4_pc : s4.pc = CODE_BASE + 24#64 := by
            simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, hs3_pc]
            rfl
          have hs5 : step s4 = some (((s4.setReg .x10 (s4.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s4.pc + 4#64)).addCost {{ alu := 1 }}) :=
            step_ADDI s4 .x10 .x0 0#12 (by simp only [s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs4_pc]; exact hcode6)
          let s5 := (((s4.setReg .x10 (s4.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s4.pc + 4#64)).addCost {{ alu := 1 }})
          have hs5_pc : s5.pc = CODE_BASE + 28#64 := by simp [s5, hs4_pc]; rfl
          have hs5_x1 : s5.getReg .x1 = HALT_ADDR := by simp [s5, s4, s3, s2, s1, hx1]
          have hs6 := step_JALR s5 .x0 .x1 0#12
            (by simp only [s5, s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs5_pc]; exact hcode7)
            (by rw [hs5_x1]; rfl)
          let s6 := (((s5.setReg .x0 (s5.pc + 4#64)).setPC ((s5.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }})
          refine ⟨4 + 2, s6, stepN_trans hrun4 (by rw [stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]), ?_, ?_, ?_⟩
          · simp only [s6, MachineState.pc_addCost, MachineState.pc_setPC, hs5_x1]; rfl
          · simp only [s6, s5, s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · have hx10_fin : s6.getReg .x10 = 0#64 := by simp [s6, s5]
            rw [hx10_fin]
            refine ⟨Or.inl rfl, ⟨fun h01 => absurd h01 (by decide), fun ⟨j, hj, he⟩ => ?_⟩⟩
            have hfalse := hprev1 j (by omega)
            rw [hfalse] at he
            exact Bool.noConfusion he
        | succ rem'' =>
          have hlt_rem : k + 1 < xs.length := by omega
          have hs4_pc : s4.pc = CODE_BASE + 8#64 := by
            simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_true hlt_rem, ↓reduceIte, hs3_pc]
            rfl
          have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_cost, hend_val⟩ :=
            ih s4 (k + 1) (by omega) (by omega)
              (by simp [s4, s3, s2, s1, hsc])
              (by simp [s4, s3, s2, s1, hsm])
              hs4_pc
              (by simp [s4, s3, s2, s1, hx1])
              (by simp [s4, hs3_x10])
              (by simp [s4, hs3_x11])
              (by simp [s4, s3, s2, s1, hx12])
              hprev1
          refine ⟨4 + st_rest, s_end, stepN_trans hrun4 hrun_rest, hend_pc, ?_, hend_val⟩
          have ⟨ha, hm, hb, hd⟩ := hend_cost
          simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg] at ha hm hb hd
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initPureState candidateWords xs arg
  have hp0 : step s0 = some (((s0.setReg .x11 (s0.getReg .x11 <<< 3)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_SLLI s0 .x11 .x11 3#6 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
  let p1 := (((s0.setReg .x11 (s0.getReg .x11 <<< 3)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }})
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by simp [p1, s0]
  have hp1 : step p1 = some (((p1.setReg .x11 (p1.getReg .x10 + p1.getReg .x11)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADD p1 .x11 .x10 .x11 (by simp only [p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp1_pc]; exact hcode1)
  let p2 := (((p1.setReg .x11 (p1.getReg .x10 + p1.getReg .x11)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }})
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by simp [p2, hp1_pc]; rfl
  have hp2_x11 : p2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp [p2, p1, s0]
    rw [sll3_mul8 xs.length hmax]
  have hp2_x10 : p2.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
    simp [p2, p1, s0]
  have hrun_pro : stepN 2 s0 = some p2 := by
    rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1, stepN_zero]
  have hp2_cost : p2.cost = {{ alu := 2, mem := 0, branch := 0, mulDiv := 0 }} := by
    simp only [p2, p1, s0, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, initPureState_cost]
    rfl
  have ⟨st_l, s_fin, hrun_l, hfin_pc, hfin_cost, hfin_val⟩ :=
    hloop xs.length p2 0 (by omega) h1len
      (by simp [p2, p1, s0])
      (by simp [p2, p1, s0])
      hp2_pc
      (by simp [p2, p1, s0])
      hp2_x10
      hp2_x11
      (by simp [p2, p1, s0])
      (fun j hj => by omega)
  refine ⟨2 + st_l, s_fin, stepN_trans hrun_pro hrun_l, hfin_pc, ?_, hfin_val⟩
  rw [hp2_cost] at hfin_cost
  have ⟨ha, hm, hb, hd⟩ := hfin_cost
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


def compile_first_index(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    op = spec.task_param
    assert op is not None
    w4, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 12, negate=False)
    words = [
        ADDI(5, 10, 0),     # 0 (pc+0):  ptr = IN_BASE
        SLLI(6, 11, 3),     # 1 (pc+4):  byte_len = n * 8
        ADD(6, 10, 6),      # 2 (pc+8):  end_ptr = IN_BASE + 8 * n
        LD(29, 5, 0),       # 3 (pc+12): cur = *ptr
        w4,                 # 4 (pc+16): if evalCmp op cur arg goto done (pc+28)
        ADDI(5, 5, 8),      # 5 (pc+20): ptr += 8
        BLTU(5, 6, -12),    # 6 (pc+24): if ptr < end_ptr goto loop (pc+12)
        SUB(10, 5, 10),     # 7 (pc+28): diff = ptr - IN_BASE
        SRLI(10, 10, 3),    # 8 (pc+32): a0 = diff >> 3
        JALR(0, 1, 0),      # 9 (pc+36): ret
    ]
    cost = LinearCost(1, 5, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    cond_eq_proof = "rfl" if op in ("eq", "ne", "lt", "gt") else "exact not_ult_eq_ule _ _"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{COMMON_PURE_HELPERS}{CMP_BRIDGE_LEMMA}
private theorem cmp_cond_eq (x y : Word) : {cond_xy} = evalCmp .{op} x y := by
  unfold evalCmp
  {cond_eq_proof}

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0 := fetch_at 0 _ (.ADDI .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1 := fetch_at 1 _ (.SLLI .x6  .x11 3#6)  rfl rfl (by decide)
  have hcode2 := fetch_at 2 _ (.ADD  .x6  .x10 .x6)  rfl rfl (by decide)
  have hcode3 := fetch_at 3 _ (.LD   .x29 .x5  0#12) rfl rfl (by decide)
  have hcode4 := fetch_at 4 _ ({instr_lean}) rfl rfl (by decide)
  have hcode5 := fetch_at 5 _ (.ADDI .x5  .x5  8#12) rfl rfl (by decide)
  have hcode6 := fetch_at 6 _ (.BLTU .x5  .x6  (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
  have hcode7 := fetch_at 7 _ (.SUB  .x10 .x5  .x10) rfl rfl (by decide)
  have hcode8 := fetch_at 8 _ (.SRLI .x10 .x10 3#6)  rfl rfl (by decide)
  have hcode9 := fetch_at 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hepi : ∀ (s : MachineState) (idx : Nat),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 28#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * idx) →
      idx ≤ xs.length →
      ∃ s', stepN 3 s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = BitVec.ofNat 64 idx ∧
        s'.cost = s.cost + {{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }} := by
    intro s idx hsc hpc hx1 hx10 hx5 hidx
    have hs1 : step s = some (((s.setReg .x10 (s.getReg .x5 - s.getReg .x10)).setPC (s.pc + 4#64)).addCost {{ alu := 1 }}) :=
      step_SUB s .x10 .x5 .x10 (by rw [hsc, hpc]; exact hcode7)
    let s1 := (((s.setReg .x10 (s.getReg .x5 - s.getReg .x10)).setPC (s.pc + 4#64)).addCost {{ alu := 1 }})
    have hs1_pc : s1.pc = CODE_BASE + 32#64 := by simp [s1, hpc]; rfl
    have hs2 : step s1 = some (((s1.setReg .x10 (BitVec.ushiftRight (s1.getReg .x10) 3)).setPC (s1.pc + 4#64)).addCost {{ alu := 1 }}) :=
      step_SRLI s1 .x10 .x10 3#6 (by simp only [s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs1_pc]; exact hcode8)
    let s2 := (((s1.setReg .x10 (BitVec.ushiftRight (s1.getReg .x10) 3)).setPC (s1.pc + 4#64)).addCost {{ alu := 1 }})
    have hs2_pc : s2.pc = CODE_BASE + 36#64 := by simp [s2, hs1_pc]; rfl
    have hs2_x1 : s2.getReg .x1 = HALT_ADDR := by simp [s2, s1, hx1]
    have hs3 := step_JALR s2 .x0 .x1 0#12
      (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs2_pc]; exact hcode9)
      (by rw [hs2_x1]; rfl)
    let s3 := (((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }})
    refine ⟨s3, ?_, ?_, ?_, ?_⟩
    · rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
    · simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2_x1]; rfl
    · simp only [s3, s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
        MachineState.setReg_x0, MachineState.getReg_setReg_same _ .x10 _ (by decide), hx5, hx10]
      exact epilogue_index_of_ptr idx (by omega)
    · simp only [s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
      rw [CostVec.add_assoc, CostVec.add_assoc]; rfl
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 12#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x12 = arg →
      (∀ (j : Nat) (hj : j < k), evalCmp .{op} (xs[j]'(by omega)) arg = false) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 28#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧
        s'.cost.le (s.cost + {{ alu := rem, mem := rem, branch := 2 * rem, mulDiv := 0 }}) ∧
        ∃ idx, idx ≤ xs.length ∧ s'.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * idx) ∧
          ((∃ h : idx < xs.length, evalCmp .{op} (xs[idx]'h) arg = true ∧
            ∀ (j : Nat) (hj : j < xs.length), j < idx → evalCmp .{op} (xs[j]'hj) arg = false) ∨
           (idx = xs.length ∧ ∀ (j : Nat) (hj : j < xs.length), evalCmp .{op} (xs[j]'hj) arg = false)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hsm hpc hx1 hx10 hx5 hx6 hx12 hprev
      have hk_lt : k < xs.length := by omega
      have hvalid_k : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx5, add_zero_imm]
        exact inBase_valid_dword k (by omega)
      have hs1 : step s = some (((s.setReg .x29 (readDword s.mem (s.getReg .x5 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) :=
        step_LD s .x29 .x5 0#12 (by rw [hsc, hpc]; exact hcode3) hvalid_k
      let s1 := (((s.setReg .x29 (readDword s.mem (s.getReg .x5 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }})
      have hs1_pc : s1.pc = CODE_BASE + 16#64 := by simp [s1, hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by simp [s1, hsc]
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx5, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs1_x12 : s1.getReg .x12 = arg := by simp [s1, hx12]
      have hs2_raw := {step_thm} s1 {rs_lean} 12#13 (by rw [hs1_code, hs1_pc]; exact hcode4) (by decide) (fun _ => by rw [hs1_pc]; rfl)
      have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 28#64 := by rw [hs1_pc]; rfl
      have hs2_f : s1.pc + 4#64 = CODE_BASE + 20#64 := by rw [hs1_pc]; rfl
      rw [hs2_t, hs2_f, hs1_x29, hs1_x12, cmp_cond_eq] at hs2_raw
      cases hcond : evalCmp .{op} (xs[k]'hk_lt) arg with
      | true =>
        rw [hcond] at hs2_raw
        simp only [↓reduceIte] at hs2_raw
        let s2 := ((s1.setPC (CODE_BASE + 28#64)).addCost {{ branch := 1 }})
        refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2_raw, stepN_zero],
          rfl, by simp [s2, s1, hsc], by simp [s2, s1, hx1], by simp [s2, s1, hx10], ?_,
          k, by omega, by simp [s2, s1, hx5], Or.inl ⟨hk_lt, hcond, fun j _ hlt => hprev j hlt⟩⟩
        simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      | false =>
        rw [hcond] at hs2_raw
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
        let s2 := ((s1.setPC (CODE_BASE + 20#64)).addCost {{ branch := 1 }})
        have hs3 : step s2 = some (((s2.setReg .x5 (s2.getReg .x5 + BitVec.signExtend 64 8#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }}) :=
          step_ADDI s2 .x5 .x5 8#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode5)
        let s3 := (((s2.setReg .x5 (s2.getReg .x5 + BitVec.signExtend 64 8#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }})
        have hs3_pc : s3.pc = CODE_BASE + 24#64 := by simp [s3, s2]; rfl
        have hs3_x5 : s3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
          simp [s3, s2, s1, hx5]
          exact ptr_add8 k (by omega)
        have hs3_x6 : s3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          simp [s3, s2, s1, hx6]
        have hs4 := step_BLTU s3 .x5 .x6 (BitVec.ofNat 13 (8192 - 12))
          (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode6)
          (by decide) (fun _ => by rw [hs3_pc]; rfl)
        let s4 := ((s3.setPC (if BitVec.ult (s3.getReg .x5) (s3.getReg .x6) then s3.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 12)) else s3.pc + 4#64)).addCost {{ branch := 1 }})
        have hult_br : BitVec.ult (s3.getReg .x5) (s3.getReg .x6) = decide (k + 1 < xs.length) := by
          rw [hs3_x5, hs3_x6]
          exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
        have hrun4 : stepN 4 s = some s4 := by
          rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2_raw, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
        have hprev1 : ∀ (j : Nat) (hj : j < k + 1), evalCmp .{op} (xs[j]'(by omega)) arg = false := by
          intro j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have hjeq : j = k := by omega
            subst hjeq
            exact hcond
        cases rem' with
        | zero =>
          have hnotlt : ¬ (k + 1 < xs.length) := by omega
          have hs4_pc : s4.pc = CODE_BASE + 28#64 := by
            simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, hs3_pc]
            rfl
          refine ⟨4, s4, hrun4, hs4_pc, by simp [s4, s3, s2, s1, hsc], by simp [s4, s3, s2, s1, hx1],
            by simp [s4, s3, s2, s1, hx10], ?_, k + 1, by omega, by simp [s4, hs3_x5],
            Or.inr ⟨by omega, fun j hj => hprev1 j (by omega)⟩⟩
          simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
        | succ rem'' =>
          have hlt_rem : k + 1 < xs.length := by omega
          have hs4_pc : s4.pc = CODE_BASE + 12#64 := by
            simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_true hlt_rem, ↓reduceIte, hs3_pc]
            rfl
          have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, idx, hidx, hend_x5, hend_prop⟩ :=
            ih s4 (k + 1) (by omega) (by omega)
              (by simp [s4, s3, s2, s1, hsc])
              (by simp [s4, s3, s2, s1, hsm])
              hs4_pc
              (by simp [s4, s3, s2, s1, hx1])
              (by simp [s4, s3, s2, s1, hx10])
              (by simp [s4, hs3_x5])
              (by simp [s4, hs3_x6])
              (by simp [s4, s3, s2, s1, hx12])
              hprev1
          refine ⟨4 + st_rest, s_end, stepN_trans hrun4 hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, ?_, idx, hidx, hend_x5, hend_prop⟩
          have ⟨ha, hm, hb, hd⟩ := hend_cost
          simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg] at ha hm hb hd
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initPureState candidateWords xs arg
  have hp0 : step s0 = some (((s0.setReg .x5 (s0.getReg .x10 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
  let p1 := (((s0.setReg .x5 (s0.getReg .x10 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }})
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by simp [p1, s0]
  have hp1 : step p1 = some (((p1.setReg .x6 (p1.getReg .x11 <<< 3)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_SLLI p1 .x6 .x11 3#6 (by simp only [p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp1_pc]; exact hcode1)
  let p2 := (((p1.setReg .x6 (p1.getReg .x11 <<< 3)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }})
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by simp [p2, hp1_pc]; rfl
  have hp2 : step p2 = some (((p2.setReg .x6 (p2.getReg .x10 + p2.getReg .x6)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADD p2 .x6 .x10 .x6 (by simp only [p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp2_pc]; exact hcode2)
  let p3 := (((p2.setReg .x6 (p2.getReg .x10 + p2.getReg .x6)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }})
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by simp [p3, hp2_pc]; rfl
  have hp3_x5 : p3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [p3, p2, p1, s0]
  have hp3_x6 : p3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp [p3, p2, p1, s0]
    rw [sll3_mul8 xs.length hmax]
  have hrun_pro : stepN 3 s0 = some p3 := by
    rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1, stepN_cons 0 p2 p3 hp2, stepN_zero]
  have hp3_cost : p3.cost = {{ alu := 3, mem := 0, branch := 0, mulDiv := 0 }} := by
    simp only [p3, p2, p1, s0, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, initPureState_cost]
    rfl
  have ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_x10, hdone_cost, idx, hidx, hdone_x5, hdone_prop⟩ :=
    hloop xs.length p3 0 (by omega) h1len
      (by simp [p3, p2, p1, s0])
      (by simp [p3, p2, p1, s0])
      hp3_pc
      (by simp [p3, p2, p1, s0])
      (by simp [p3, p2, p1, s0])
      hp3_x5
      hp3_x6
      (by simp [p3, p2, p1, s0])
      (fun j hj => by omega)
  have ⟨s_fin, hrun_epi, hfin_pc, hfin_x10, hfin_cost⟩ :=
    hepi s_done idx hdone_code hdone_pc hdone_x1 hdone_x10 hdone_x5 hidx
  refine ⟨(3 + st_l) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, hfin_pc, ?_, ?_⟩
  · rw [hfin_cost]
    rw [hp3_cost] at hdone_cost
    have ⟨ha, hm, hb, hd⟩ := hdone_cost
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
  · have hto : (s_fin.getReg .x10).toNat = idx := by
      rw [hfin_x10]; exact bv64_toNat_ofNat_lt idx (by omega)
    rcases hdone_prop with ⟨hlt, hmatch, hbef⟩ | ⟨heq, hall⟩
    · left
      refine ⟨by rw [hto]; exact hlt, ?_, fun j hj hjlt => ?_⟩
      · simpa only [hto] using hmatch
      · rw [hto] at hjlt; exact hbef j hj hjlt
    · right
      exact ⟨by rw [hto]; exact heq, hall⟩
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


def compile_count_pred(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    op = spec.task_param
    assert op is not None
    w4, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 8, negate=True)
    words = [
        ADDI(5, 0, 0),      # 0 (pc+0):  cnt = 0
        SLLI(11, 11, 3),    # 1 (pc+4):  byte_len = n * 8
        ADD(11, 10, 11),    # 2 (pc+8):  end_ptr = IN_BASE + 8 * n
        LD(29, 10, 0),      # 3 (pc+12): cur = *ptr
        w4,                 # 4 (pc+16): if !evalCmp op cur arg goto skip (pc+24)
        ADDI(5, 5, 1),      # 5 (pc+20): cnt += 1
        ADDI(10, 10, 8),    # 6 (pc+24): ptr += 8
        BLTU(10, 11, -16),  # 7 (pc+28): if ptr < end_ptr goto loop (pc+12)
        ADDI(10, 5, 0),     # 8 (pc+32): a0 = cnt
        JALR(0, 1, 0),      # 9 (pc+36): ret
    ]
    cost = LinearCost(2, 4, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if op == "eq":
        neg_proof = "unfold evalCmp; rfl"
    elif op == "ne":
        neg_proof = "simp [evalCmp, bne]"
    elif op == "lt":
        neg_proof = "unfold evalCmp; rfl"
    elif op == "le":
        neg_proof = "simp only [evalCmp]; rw [← not_ult_eq_ule, Bool.not_not]"
    elif op == "gt":
        neg_proof = "unfold evalCmp; rfl"
    else:
        neg_proof = "simp only [evalCmp]; rw [← not_ult_eq_ule, Bool.not_not]"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{COMMON_PURE_HELPERS}{CMP_BRIDGE_LEMMA}
private theorem not_cmp_cond_eq (x y : Word) : {cond_xy} = !(evalCmp .{op} x y) := by
  {neg_proof}

private theorem bv64_add_one_nat (c : Nat) :
    BitVec.ofNat 64 c + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem take_succ_filter_len (xs : List Word) (p : Word → Bool) (k : Nat) (hk : k < xs.length) :
    ((xs.take (k + 1)).filter p).length =
      ((xs.take k).filter p).length + (if p (xs[k]'hk) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.length_append]
  cases hp : p (xs[k]'hk) <;> simp [hp]

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0 := fetch_at 0 _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
  have hcode1 := fetch_at 1 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
  have hcode2 := fetch_at 2 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
  have hcode3 := fetch_at 3 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
  have hcode4 := fetch_at 4 _ ({instr_lean}) rfl rfl (by decide)
  have hcode5 := fetch_at 5 _ (.ADDI .x5  .x5  1#12) rfl rfl (by decide)
  have hcode6 := fetch_at 6 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
  have hcode7 := fetch_at 7 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
  have hcode8 := fetch_at 8 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
  have hcode9 := fetch_at 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  let p : Word → Bool := fun x => evalCmp .{op} x arg
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 12#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x12 = arg →
      s.getReg .x5 = BitVec.ofNat 64 ((xs.take k).filter p).length →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 32#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = BitVec.ofNat 64 (xs.filter p).length ∧
        s'.cost.le (s.cost + {{ alu := 2 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }}) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hsm hpc hx1 hx10 hx11 hx12 hx5
      have hk_lt : k < xs.length := by omega
      have hvalid_k : isValidAlignedAddr (s.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx10, add_zero_imm]
        exact inBase_valid_dword k (by omega)
      have hs1 : step s = some (((s.setReg .x29 (readDword s.mem (s.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) :=
        step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode3) hvalid_k
      let s1 := (((s.setReg .x29 (readDword s.mem (s.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }})
      have hs1_pc : s1.pc = CODE_BASE + 16#64 := by simp [s1, hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by simp [s1, hsc]
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx10, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs1_x12 : s1.getReg .x12 = arg := by simp [s1, hx12]
      have hs2_raw := {step_thm} s1 {rs_lean} 8#13 (by rw [hs1_code, hs1_pc]; exact hcode4) (by decide) (fun _ => by rw [hs1_pc]; rfl)
      have hs2_t : s1.pc + BitVec.signExtend 64 8#13 = CODE_BASE + 24#64 := by rw [hs1_pc]; rfl
      have hs2_f : s1.pc + 4#64 = CODE_BASE + 20#64 := by rw [hs1_pc]; rfl
      rw [hs2_t, hs2_f, hs1_x29, hs1_x12, not_cmp_cond_eq] at hs2_raw
      have hjoin : ∃ (st_mid : Nat) (s_sk : MachineState),
          stepN st_mid s = some s_sk ∧
          s_sk.pc = CODE_BASE + 24#64 ∧
          s_sk.code = loadWords CODE_BASE candidateWords ∧
          s_sk.mem = initMemWords IN_BASE xs ∧
          s_sk.getReg .x1 = HALT_ADDR ∧
          s_sk.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
          s_sk.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
          s_sk.getReg .x12 = arg ∧
          s_sk.getReg .x5 = BitVec.ofNat 64 ((xs.take (k + 1)).filter p).length ∧
          s_sk.cost.le (s.cost + {{ alu := 1, mem := 1, branch := 1, mulDiv := 0 }}) := by
        have hstep_cnt := take_succ_filter_len xs p k hk_lt
        cases hcond : evalCmp .{op} (xs[k]'hk_lt) arg with
        | false =>
          rw [hcond] at hs2_raw
          simp only [Bool.not_false, ↓reduceIte] at hs2_raw
          let s2 := ((s1.setPC (CODE_BASE + 24#64)).addCost {{ branch := 1 }})
          refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2_raw, stepN_zero],
            rfl, by simp [s2, s1, hsc], by simp [s2, s1, hsm], by simp [s2, s1, hx1],
            by simp [s2, s1, hx10], by simp [s2, s1, hx11], by simp [s2, s1, hx12], ?_, ?_⟩
          · simp only [s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ .x29 .x5 _ (by decide), hx5]
            rw [hstep_cnt]
            have hp_f : p (xs[k]'hk_lt) = false := hcond
            simp [hp_f]
          · simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
        | true =>
          rw [hcond] at hs2_raw
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs2_raw
          let s2 := ((s1.setPC (CODE_BASE + 20#64)).addCost {{ branch := 1 }})
          have hs3 : step s2 = some (((s2.setReg .x5 (s2.getReg .x5 + BitVec.signExtend 64 1#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }}) :=
            step_ADDI s2 .x5 .x5 1#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode5)
          let s3 := (((s2.setReg .x5 (s2.getReg .x5 + BitVec.signExtend 64 1#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }})
          refine ⟨3, s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2_raw, stepN_cons 0 s2 s3 hs3, stepN_zero],
            by simp [s3, s2]; rfl, by simp [s3, s2, s1, hsc], by simp [s3, s2, s1, hsm],
            by simp [s3, s2, s1, hx1], by simp [s3, s2, s1, hx10], by simp [s3, s2, s1, hx11],
            by simp [s3, s2, s1, hx12], ?_, ?_⟩
          · simp only [s3, s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
              MachineState.getReg_setReg_same _ .x5 _ (by decide),
              MachineState.getReg_setReg_ne _ .x29 .x5 _ (by decide), hx5]
            rw [bv64_add_one_nat, hstep_cnt]
            have hp_t : p (xs[k]'hk_lt) = true := hcond
            simp [hp_t]
          · simp only [s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      obtain ⟨st_mid, s_sk, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10, hsk_x11, hsk_x12, hsk_x5, hsk_cost⟩ := hjoin
      have hs_inc : step s_sk = some (((s_sk.setReg .x10 (s_sk.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (s_sk.pc + 4#64)).addCost {{ alu := 1 }}) :=
        step_ADDI s_sk .x10 .x10 8#12 (by rw [hsk_code, hsk_pc]; exact hcode6)
      let s_inc := (((s_sk.setReg .x10 (s_sk.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (s_sk.pc + 4#64)).addCost {{ alu := 1 }})
      have hs_inc_pc : s_inc.pc = CODE_BASE + 28#64 := by simp [s_inc, hsk_pc]; rfl
      have hs_inc_x10 : s_inc.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp [s_inc, hsk_x10]
        exact ptr_add8 k (by omega)
      have hs_inc_x11 : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
        simp [s_inc, hsk_x11]
      have hs_br := step_BLTU s_inc .x10 .x11 (BitVec.ofNat 13 (8192 - 16))
        (by simp only [s_inc, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsk_code, hs_inc_pc]; exact hcode7)
        (by decide) (fun _ => by rw [hs_inc_pc]; rfl)
      let s_br := ((s_inc.setPC (if BitVec.ult (s_inc.getReg .x10) (s_inc.getReg .x11) then s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 16)) else s_inc.pc + 4#64)).addCost {{ branch := 1 }})
      have hult_br : BitVec.ult (s_inc.getReg .x10) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
        rw [hs_inc_x10, hs_inc_x11]
        exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
      have hrun_iter : stepN (st_mid + 2) s = some s_br := by
        apply stepN_trans hrun_mid
        rw [stepN_cons 1 s_sk s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero]
      have hcost_br : s_br.cost.le (s.cost + {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }}) := by
        have ⟨ha, hm, hb, hd⟩ := hsk_cost
        simp only [s_br, s_inc, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < xs.length) := by omega
        have hkeq : k + 1 = xs.length := by omega
        have hbr_pc : s_br.pc = CODE_BASE + 32#64 := by
          simp only [s_br, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, hs_inc_pc]
          rfl
        refine ⟨st_mid + 2, s_br, hrun_iter, hbr_pc, by simp [s_br, s_inc, hsk_code],
          by simp [s_br, s_inc, hsk_x1], ?_, ?_⟩
        · simp [s_br, s_inc, hsk_x5, hkeq, List.take_length]
        · have ⟨ha, hm, hb, hd⟩ := hcost_br
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      | succ rem'' =>
        have hlt_rem : k + 1 < xs.length := by omega
        have hbr_pc : s_br.pc = CODE_BASE + 12#64 := by
          simp only [s_br, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_true hlt_rem, ↓reduceIte, hs_inc_pc]
          rfl
        have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x5, hend_cost⟩ :=
          ih s_br (k + 1) (by omega) (by omega)
            (by simp [s_br, s_inc, hsk_code])
            (by simp [s_br, s_inc, hsk_mem])
            hbr_pc
            (by simp [s_br, s_inc, hsk_x1])
            (by simp [s_br, hs_inc_x10])
            (by simp [s_br, hs_inc_x11])
            (by simp [s_br, s_inc, hsk_x12])
            (by simp [s_br, s_inc, hsk_x5])
        refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest, hend_pc, hend_code, hend_x1, hend_x5, ?_⟩
        have ⟨ha1, hm1, hb1, hd1⟩ := hcost_br
        have ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  let s0 := initPureState candidateWords xs arg
  have hp0 : step s0 = some (((s0.setReg .x5 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
  let p1 := (((s0.setReg .x5 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }})
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by simp [p1, s0]
  have hp1 : step p1 = some (((p1.setReg .x11 (p1.getReg .x11 <<< 3)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_SLLI p1 .x11 .x11 3#6 (by simp only [p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp1_pc]; exact hcode1)
  let p2 := (((p1.setReg .x11 (p1.getReg .x11 <<< 3)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }})
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by simp [p2, hp1_pc]; rfl
  have hp2 : step p2 = some (((p2.setReg .x11 (p2.getReg .x10 + p2.getReg .x11)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADD p2 .x11 .x10 .x11 (by simp only [p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp2_pc]; exact hcode2)
  let p3 := (((p2.setReg .x11 (p2.getReg .x10 + p2.getReg .x11)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }})
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by simp [p3, hp2_pc]; rfl
  have hp3_x10 : p3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [p3, p2, p1, s0]
  have hp3_x11 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp [p3, p2, p1, s0]
    rw [sll3_mul8 xs.length hmax]
  have hrun_pro : stepN 3 s0 = some p3 := by
    rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1, stepN_cons 0 p2 p3 hp2, stepN_zero]
  have hp3_cost : p3.cost = {{ alu := 3, mem := 0, branch := 0, mulDiv := 0 }} := by
    simp only [p3, p2, p1, s0, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, initPureState_cost]
    rfl
  have ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_x5, hdone_cost⟩ :=
    hloop xs.length p3 0 (by omega) h1len
      (by simp [p3, p2, p1, s0])
      (by simp [p3, p2, p1, s0])
      hp3_pc
      (by simp [p3, p2, p1, s0])
      hp3_x10
      hp3_x11
      (by simp [p3, p2, p1, s0])
      (by simp [p3, p2, p1, s0])
  have he1 : step s_done = some (((s_done.setReg .x10 (s_done.getReg .x5 + BitVec.signExtend 64 0#12)).setPC (s_done.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI s_done .x10 .x5 0#12 (by rw [hdone_code, hdone_pc]; exact hcode8)
  let e1 := (((s_done.setReg .x10 (s_done.getReg .x5 + BitVec.signExtend 64 0#12)).setPC (s_done.pc + 4#64)).addCost {{ alu := 1 }})
  have he1_pc : e1.pc = CODE_BASE + 36#64 := by simp [e1, hdone_pc]; rfl
  have he1_x1 : e1.getReg .x1 = HALT_ADDR := by simp [e1, hdone_x1]
  have he2 := step_JALR e1 .x0 .x1 0#12
    (by simp only [e1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hdone_code, he1_pc]; exact hcode9)
    (by rw [he1_x1]; rfl)
  let e2 := (((e1.setReg .x0 (e1.pc + 4#64)).setPC ((e1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }})
  have hrun_epi : stepN 2 s_done = some e2 := by
    rw [stepN_cons 1 s_done e1 he1, stepN_cons 0 e1 e2 he2, stepN_zero]
  refine ⟨(3 + st_l) + 2, e2, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, ?_, ?_, ?_⟩
  · simp only [e2, MachineState.pc_addCost, MachineState.pc_setPC, he1_x1]; rfl
  · rw [hp3_cost] at hdone_cost
    have ⟨ha, hm, hb, hd⟩ := hdone_cost
    simp only [e2, e1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
  · simp [e2, e1, hdone_x5, denotePureValid, p]
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 6: sumMod64
# ---------------------------------------------------------------------------

def compile_sum_mod64(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    words = [
        ADDI(5, 0, 0),      # 0 (pc+0):  acc = 0
        SLLI(11, 11, 3),    # 1 (pc+4):  byte_len = n * 8
        ADD(11, 10, 11),    # 2 (pc+8):  end_ptr = IN_BASE + 8 * n
        LD(29, 10, 0),      # 3 (pc+12): cur = *ptr
        ADD(5, 5, 29),      # 4 (pc+16): acc += cur
        ADDI(10, 10, 8),    # 5 (pc+20): ptr += 8
        BLTU(10, 11, -12),  # 6 (pc+24): if ptr < end_ptr goto loop (pc+12)
        ADDI(10, 5, 0),     # 7 (pc+28): a0 = acc
        JALR(0, 1, 0),      # 8 (pc+32): ret
    ]
    cost = LinearCost(2, 4, 1, 0, 1, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{COMMON_PURE_HELPERS}
private theorem take_succ_foldl_add (xs : List Word) (k : Nat) (hk : k < xs.length) :
    (xs.take (k + 1)).foldl (· + ·) 0#64 = (xs.take k).foldl (· + ·) 0#64 + xs[k]'hk := by
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0 := fetch_at 0 _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
  have hcode1 := fetch_at 1 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
  have hcode2 := fetch_at 2 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
  have hcode3 := fetch_at 3 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
  have hcode4 := fetch_at 4 _ (.ADD  .x5  .x5  .x29) rfl rfl (by decide)
  have hcode5 := fetch_at 5 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
  have hcode6 := fetch_at 6 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
  have hcode7 := fetch_at 7 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
  have hcode8 := fetch_at 8 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 12#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x5 = (xs.take k).foldl (· + ·) 0#64 →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 28#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = xs.foldl (· + ·) 0#64 ∧
        s'.cost.le (s.cost + {{ alu := 2 * rem, mem := rem, branch := rem, mulDiv := 0 }}) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hsm hpc hx1 hx10 hx11 hx5
      have hk_lt : k < xs.length := by omega
      have hvalid_k : isValidAlignedAddr (s.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx10, add_zero_imm]
        exact inBase_valid_dword k (by omega)
      have hs1 : step s = some (((s.setReg .x29 (readDword s.mem (s.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) :=
        step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode3) hvalid_k
      let s1 := (((s.setReg .x29 (readDword s.mem (s.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }})
      have hs1_pc : s1.pc = CODE_BASE + 16#64 := by simp [s1, hpc]; rfl
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx10, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs2 : step s1 = some (((s1.setReg .x5 (s1.getReg .x5 + s1.getReg .x29)).setPC (s1.pc + 4#64)).addCost {{ alu := 1 }}) :=
        step_ADD s1 .x5 .x5 .x29 (by simp only [s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs1_pc]; exact hcode4)
      let s2 := (((s1.setReg .x5 (s1.getReg .x5 + s1.getReg .x29)).setPC (s1.pc + 4#64)).addCost {{ alu := 1 }})
      have hs2_pc : s2.pc = CODE_BASE + 20#64 := by simp [s2, hs1_pc]; rfl
      have hs2_x5 : s2.getReg .x5 = (xs.take (k + 1)).foldl (· + ·) 0#64 := by
        simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x5 _ (by decide), hs1_x29]
        have hx5' : s1.getReg .x5 = (xs.take k).foldl (· + ·) 0#64 := by simp [s1, hx5]
        rw [hx5']
        exact (take_succ_foldl_add xs k hk_lt).symm
      have hs3 : step s2 = some (((s2.setReg .x10 (s2.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }}) :=
        step_ADDI s2 .x10 .x10 8#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs2_pc]; exact hcode5)
      let s3 := (((s2.setReg .x10 (s2.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (s2.pc + 4#64)).addCost {{ alu := 1 }})
      have hs3_pc : s3.pc = CODE_BASE + 24#64 := by simp [s3, hs2_pc]; rfl
      have hs3_x10 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp [s3, s2, s1, hx10]
        exact ptr_add8 k (by omega)
      have hs3_x11 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
        simp [s3, s2, s1, hx11]
      have hs4 := step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12))
        (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode6)
        (by decide) (fun _ => by rw [hs3_pc]; rfl)
      let s4 := ((s3.setPC (if BitVec.ult (s3.getReg .x10) (s3.getReg .x11) then s3.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 12)) else s3.pc + 4#64)).addCost {{ branch := 1 }})
      have hult_br : BitVec.ult (s3.getReg .x10) (s3.getReg .x11) = decide (k + 1 < xs.length) := by
        rw [hs3_x10, hs3_x11]
        exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
      have hrun4 : stepN 4 s = some s4 := by
        rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < xs.length) := by omega
        have hkeq : k + 1 = xs.length := by omega
        have hs4_pc : s4.pc = CODE_BASE + 28#64 := by
          simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, hs3_pc]
          rfl
        refine ⟨4, s4, hrun4, hs4_pc, by simp [s4, s3, s2, s1, hsc], by simp [s4, s3, s2, s1, hx1], ?_, ?_⟩
        · simp [s4, s3, hs2_x5, hkeq, List.take_length]
        · simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      | succ rem'' =>
        have hlt_rem : k + 1 < xs.length := by omega
        have hs4_pc : s4.pc = CODE_BASE + 12#64 := by
          simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_true hlt_rem, ↓reduceIte, hs3_pc]
          rfl
        have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x5, hend_cost⟩ :=
          ih s4 (k + 1) (by omega) (by omega)
            (by simp [s4, s3, s2, s1, hsc])
            (by simp [s4, s3, s2, s1, hsm])
            hs4_pc
            (by simp [s4, s3, s2, s1, hx1])
            (by simp [s4, hs3_x10])
            (by simp [s4, hs3_x11])
            (by simp [s4, s3, hs2_x5])
        refine ⟨4 + st_rest, s_end, stepN_trans hrun4 hrun_rest, hend_pc, hend_code, hend_x1, hend_x5, ?_⟩
        have ⟨ha, hm, hb, hd⟩ := hend_cost
        simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg] at ha hm hb hd
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initPureState candidateWords xs arg
  have hp0 : step s0 = some (((s0.setReg .x5 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
  let p1 := (((s0.setReg .x5 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost {{ alu := 1 }})
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by simp [p1, s0]
  have hp1 : step p1 = some (((p1.setReg .x11 (p1.getReg .x11 <<< 3)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_SLLI p1 .x11 .x11 3#6 (by simp only [p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp1_pc]; exact hcode1)
  let p2 := (((p1.setReg .x11 (p1.getReg .x11 <<< 3)).setPC (p1.pc + 4#64)).addCost {{ alu := 1 }})
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by simp [p2, hp1_pc]; rfl
  have hp2 : step p2 = some (((p2.setReg .x11 (p2.getReg .x10 + p2.getReg .x11)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADD p2 .x11 .x10 .x11 (by simp only [p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp2_pc]; exact hcode2)
  let p3 := (((p2.setReg .x11 (p2.getReg .x10 + p2.getReg .x11)).setPC (p2.pc + 4#64)).addCost {{ alu := 1 }})
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by simp [p3, hp2_pc]; rfl
  have hp3_x10 : p3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [p3, p2, p1, s0]
  have hp3_x11 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp [p3, p2, p1, s0]
    rw [sll3_mul8 xs.length hmax]
  have hrun_pro : stepN 3 s0 = some p3 := by
    rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1, stepN_cons 0 p2 p3 hp2, stepN_zero]
  have hp3_cost : p3.cost = {{ alu := 3, mem := 0, branch := 0, mulDiv := 0 }} := by
    simp only [p3, p2, p1, s0, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, initPureState_cost]
    rfl
  have ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_x5, hdone_cost⟩ :=
    hloop xs.length p3 0 (by omega) h1len
      (by simp [p3, p2, p1, s0])
      (by simp [p3, p2, p1, s0])
      hp3_pc
      (by simp [p3, p2, p1, s0])
      hp3_x10
      hp3_x11
      (by simp [p3, p2, p1, s0])
  have he1 : step s_done = some (((s_done.setReg .x10 (s_done.getReg .x5 + BitVec.signExtend 64 0#12)).setPC (s_done.pc + 4#64)).addCost {{ alu := 1 }}) :=
    step_ADDI s_done .x10 .x5 0#12 (by rw [hdone_code, hdone_pc]; exact hcode7)
  let e1 := (((s_done.setReg .x10 (s_done.getReg .x5 + BitVec.signExtend 64 0#12)).setPC (s_done.pc + 4#64)).addCost {{ alu := 1 }})
  have he1_pc : e1.pc = CODE_BASE + 32#64 := by simp [e1, hdone_pc]; rfl
  have he1_x1 : e1.getReg .x1 = HALT_ADDR := by simp [e1, hdone_x1]
  have he2 := step_JALR e1 .x0 .x1 0#12
    (by simp only [e1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hdone_code, he1_pc]; exact hcode8)
    (by rw [he1_x1]; rfl)
  let e2 := (((e1.setReg .x0 (e1.pc + 4#64)).setPC ((e1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }})
  have hrun_epi : stepN 2 s_done = some e2 := by
    rw [stepN_cons 1 s_done e1 he1, stepN_cons 0 e1 e2 he2, stepN_zero]
  refine ⟨(3 + st_l) + 2, e2, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, ?_, ?_, ?_⟩
  · simp only [e2, MachineState.pc_addCost, MachineState.pc_setPC, he1_x1]; rfl
  · rw [hp3_cost] at hdone_cost
    have ⟨ha, hm, hb, hd⟩ := hdone_cost
    simp only [e2, e1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
  · simp [e2, e1, hdone_x5, denotePureValid]
{pure_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 7: MachineTask.seats (cap : 1..64) via 6-stage binary-search ctz
# ---------------------------------------------------------------------------

def compile_seats(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    cap = int(spec.task_param)
    assert 1 <= cap <= 64
    words = [
        LD(5, 10, 0),       # 0  (pc+0):   taken = *IN_BASE
        BNE(12, 0, 144),    # 1  (pc+4):   if cmd != 0 goto chk_rel (pc+148, w37)
        # === reserve (cmd == 0) ===
        XORI(6, 5, -1),     # 2  (pc+8):   inv = ~~~taken
        BEQ(6, 0, 196),     # 3  (pc+12):  if inv == 0 goto reject (pc+208, w52)
        ADDI(11, 0, 0),     # 4  (pc+16):  s = 0
        # Stage 32 (words 5..8)
        SLLI(28, 6, 32),    # 5  (pc+20)
        BNE(28, 0, 12),     # 6  (pc+24) -> pc+36 (w9)
        SRLI(6, 6, 32),     # 7  (pc+28)
        ADDI(11, 11, 32),   # 8  (pc+32)
        # Stage 16 (words 9..12)
        SLLI(28, 6, 48),    # 9  (pc+36)
        BNE(28, 0, 12),     # 10 (pc+40) -> pc+52 (w13)
        SRLI(6, 6, 16),     # 11 (pc+44)
        ADDI(11, 11, 16),   # 12 (pc+48)
        # Stage 8 (words 13..16)
        SLLI(28, 6, 56),    # 13 (pc+52)
        BNE(28, 0, 12),     # 14 (pc+56) -> pc+68 (w17)
        SRLI(6, 6, 8),      # 15 (pc+60)
        ADDI(11, 11, 8),    # 16 (pc+64)
        # Stage 4 (words 17..20)
        SLLI(28, 6, 60),    # 17 (pc+68)
        BNE(28, 0, 12),     # 18 (pc+72) -> pc+84 (w21)
        SRLI(6, 6, 4),      # 19 (pc+76)
        ADDI(11, 11, 4),    # 20 (pc+80)
        # Stage 2 (words 21..24)
        SLLI(28, 6, 62),    # 21 (pc+84)
        BNE(28, 0, 12),     # 22 (pc+88) -> pc+100 (w25)
        SRLI(6, 6, 2),      # 23 (pc+92)
        ADDI(11, 11, 2),    # 24 (pc+96)
        # Stage 1 (words 25..28)
        SLLI(28, 6, 63),    # 25 (pc+100)
        BNE(28, 0, 12),     # 26 (pc+104) -> pc+116 (w29)
        SRLI(6, 6, 1),      # 27 (pc+108)
        ADDI(11, 11, 1),    # 28 (pc+112)
        # Check s < cap and commit
        ADDI(7, 0, cap),    # 29 (pc+116)
        BGEU(11, 7, 88),    # 30 (pc+120) -> pc+208 (w52, reject)
        ADDI(28, 0, 1),     # 31 (pc+124)
        SLL(28, 28, 11),    # 32 (pc+128)
        OR(5, 5, 28),       # 33 (pc+132)
        SD(16, 5, 0),       # 34 (pc+136)
        ADDI(10, 0, 0),     # 35 (pc+140)
        JALR(0, 1, 0),      # 36 (pc+144)
        # === chk_rel (cmd == 1) ===
        ADDI(7, 0, 1),      # 37 (pc+148)
        BNE(12, 7, 56),     # 38 (pc+152) -> pc+208 (w52, reject)
        ADDI(7, 0, cap),    # 39 (pc+156)
        BGEU(13, 7, 48),    # 40 (pc+160) -> pc+208 (w52, reject)
        SRL(28, 5, 13),     # 41 (pc+164)
        ANDI(28, 28, 1),    # 42 (pc+168)
        BEQ(28, 0, 36),     # 43 (pc+172) -> pc+208 (w52, reject)
        ADDI(28, 0, 1),     # 44 (pc+176)
        SLL(28, 28, 13),    # 45 (pc+180)
        XORI(28, 28, -1),   # 46 (pc+184)
        AND(5, 5, 28),      # 47 (pc+188)
        SD(16, 5, 0),       # 48 (pc+192)
        ADDI(10, 0, 0),     # 49 (pc+196)
        ADDI(11, 0, 0),     # 50 (pc+200)
        JALR(0, 1, 0),      # 51 (pc+204)
        # === reject (atomic rollback) ===
        SD(16, 5, 0),       # 52 (pc+208)
        ADDI(10, 0, 1),     # 53 (pc+212)
        ADDI(11, 0, 0),     # 54 (pc+216)
        JALR(0, 1, 0),      # 55 (pc+220)
    ]
    cost = LinearCost(0, 25, 0, 2, 0, 10, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem step_SLL (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SLL rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4#64)).addCost {{ alu := 1 }}) := by
  rw [step_encode s (.SLL rd rs1 rs2) h trivial]; rfl

private theorem step_SRL (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SRL rd rs1 rs2))) :
    step s = some (((s.setReg rd (BitVec.ushiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4#64)).addCost {{ alu := 1 }}) := by
  rw [step_encode s (.SRL rd rs1 rs2) h trivial]; rfl

private theorem xori_neg1 (x : Word) : x ^^^ BitVec.signExtend 64 0xfff#12 = ~~~x := by
  have hall : BitVec.signExtend 64 0xfff#12 = BitVec.allOnes 64 := rfl
  rw [hall]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem not_eq_zero_all_bits (taken : Word) (h : ~~~taken = 0#64) :
    ∀ s : Nat, s < 64 → bitAt taken s = true := by
  intro s hs
  rw [bitAt_eq_getLsbD]
  have hbit := congrArg (fun v => v.getLsbD s) h
  rw [BitVec.getLsbD_not] at hbit
  simp [hs] at hbit
  exact hbit

private theorem nonzero_exists_bit (v : Word) (hne : v ≠ 0#64) :
    ∃ j : Nat, j < 64 ∧ v.getLsbD j = true := by
  apply Classical.byContradiction
  intro hno
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hv : v.getLsbD i with
  | false => simp
  | true => exact False.elim (hno ⟨i, hi, hv⟩)

private theorem shiftLeft_eq_zero_iff (v : Word) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    v <<< (64 - k) = 0#64 ↔ ∀ j : Nat, j < k → v.getLsbD j = false := by
  constructor
  · intro hz j hj
    have hbit := congrArg (fun x => x.getLsbD (j + (64 - k))) hz
    rw [BitVec.getLsbD_shiftLeft] at hbit
    have hlt : j + (64 - k) < 64 := by omega
    have hle : 64 - k ≤ j + (64 - k) := by omega
    have hsub : j + (64 - k) - (64 - k) = j := by omega
    simp [hlt, hle, hsub] at hbit
    exact hbit
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : 64 - k ≤ i
    · have hsub : i - (64 - k) < k := by omega
      simp [hi, hall (i - (64 - k)) hsub]
    · simp [hi, hge]

private theorem ushiftRight_ushiftRight (x : Word) (a b : Nat) :
    BitVec.ushiftRight (x >>> a) b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((x >>> a) >>> b).getLsbD i = (x >>> (a + b)).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight]
  have heq : a + (b + i) = a + b + i := by omega
  rw [heq]

private theorem and_one_eq_zero_iff (x : Word) :
    (x &&& BitVec.signExtend 64 1#12 == 0#64) = true ↔ (x &&& 1#64 == 1#64) = false := by
  have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
  rw [h1]
  have hle : (x &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and]
    have h1n : (1#64 : Word).toNat = 1 := rfl
    rw [h1n, Nat.and_one_is_mod]
    have := Nat.mod_lt x.toNat (by decide : 0 < 2)
    omega
  constructor
  · intro h0
    have heq : x &&& 1#64 = 0#64 := eq_of_beq h0
    rw [heq]; rfl
  · intro hf
    have hne : x &&& 1#64 ≠ 1#64 := fun heq => by rw [heq] at hf; exact Bool.noConfusion hf
    have hn0 : (x &&& 1#64).toNat = 0 := by
      have hne1 : (x &&& 1#64).toNat ≠ 1 := fun h1n => hne (BitVec.eq_of_toNat_eq h1n)
      omega
    have heq0 : x &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq hn0
    rw [heq0]; rfl

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun st cmd a0 a1 a2 hdom => ?_⟩
  obtain ⟨hcap1, hcap64, hlen, hupper⟩ := hdom
  let taken := st.getD 0 0#64
  have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.BNE  .x12 .x0  144#13) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.XORI .x6  .x5  0xfff#12) rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.BEQ  .x6  .x0  196#13) rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.SLLI .x28 .x6  32#6) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ (.SRLI .x6  .x6  32#6) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.ADDI .x11 .x11 32#12) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.SLLI .x28 .x6  48#6) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.SRLI .x6  .x6  16#6) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.ADDI .x11 .x11 16#12) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.SLLI .x28 .x6  56#6) rfl rfl (by decide)
  have hcode14 := fetch_at 14 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode15 := fetch_at 15 _ (.SRLI .x6  .x6  8#6)  rfl rfl (by decide)
  have hcode16 := fetch_at 16 _ (.ADDI .x11 .x11 8#12) rfl rfl (by decide)
  have hcode17 := fetch_at 17 _ (.SLLI .x28 .x6  60#6) rfl rfl (by decide)
  have hcode18 := fetch_at 18 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode19 := fetch_at 19 _ (.SRLI .x6  .x6  4#6)  rfl rfl (by decide)
  have hcode20 := fetch_at 20 _ (.ADDI .x11 .x11 4#12) rfl rfl (by decide)
  have hcode21 := fetch_at 21 _ (.SLLI .x28 .x6  62#6) rfl rfl (by decide)
  have hcode22 := fetch_at 22 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode23 := fetch_at 23 _ (.SRLI .x6  .x6  2#6)  rfl rfl (by decide)
  have hcode24 := fetch_at 24 _ (.ADDI .x11 .x11 2#12) rfl rfl (by decide)
  have hcode25 := fetch_at 25 _ (.SLLI .x28 .x6  63#6) rfl rfl (by decide)
  have hcode26 := fetch_at 26 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode27 := fetch_at 27 _ (.SRLI .x6  .x6  1#6)  rfl rfl (by decide)
  have hcode28 := fetch_at 28 _ (.ADDI .x11 .x11 1#12) rfl rfl (by decide)
  have hcode29 := fetch_at 29 _ (.ADDI .x7  .x0  {cap}#12) rfl rfl (by decide)
  have hcode30 := fetch_at 30 _ (.BGEU .x11 .x7  88#13) rfl rfl (by decide)
  have hcode31 := fetch_at 31 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode32 := fetch_at 32 _ (.SLL  .x28 .x28 .x11) rfl rfl (by decide)
  have hcode33 := fetch_at 33 _ (.OR   .x5  .x5  .x28) rfl rfl (by decide)
  have hcode34 := fetch_at 34 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
  have hcode35 := fetch_at 35 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode36 := fetch_at 36 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode37 := fetch_at 37 _ (.ADDI .x7  .x0  1#12) rfl rfl (by decide)
  have hcode38 := fetch_at 38 _ (.BNE  .x12 .x7  56#13) rfl rfl (by decide)
  have hcode39 := fetch_at 39 _ (.ADDI .x7  .x0  {cap}#12) rfl rfl (by decide)
  have hcode40 := fetch_at 40 _ (.BGEU .x13 .x7  48#13) rfl rfl (by decide)
  have hcode41 := fetch_at 41 _ (.SRL  .x28 .x5  .x13) rfl rfl (by decide)
  have hcode42 := fetch_at 42 _ (.ANDI .x28 .x28 1#12) rfl rfl (by decide)
  have hcode43 := fetch_at 43 _ (.BEQ  .x28 .x0  36#13) rfl rfl (by decide)
  have hcode44 := fetch_at 44 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode45 := fetch_at 45 _ (.SLL  .x28 .x28 .x13) rfl rfl (by decide)
  have hcode46 := fetch_at 46 _ (.XORI .x28 .x28 0xfff#12) rfl rfl (by decide)
  have hcode47 := fetch_at 47 _ (.AND  .x5  .x5  .x28) rfl rfl (by decide)
  have hcode48 := fetch_at 48 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
  have hcode49 := fetch_at 49 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode50 := fetch_at 50 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode51 := fetch_at 51 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode52 := fetch_at 52 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
  have hcode53 := fetch_at 53 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hcode54 := fetch_at 54 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode55 := fetch_at 55 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 208#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = taken →
      s.getReg .x16 = OUT_BASE →
      ∃ s', stepN 4 s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 1#64 ∧
        s'.getReg .x11 = 0#64 ∧
        readOutWords s'.mem 1 = [taken] ∧
        s'.cost = s.cost + {{ alu := 2, mem := 1, branch := 1, mulDiv := 0 }} := by
    intro s hsc hpc hx1 hx5 hx16
    have hv_out : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [hx16]; rfl
    obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
      mk_step_mem (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hcode52) hv_out)
    have hr1_pc : r1.pc = CODE_BASE + 212#64 := by rw [hr1_pc', hpc]; rfl
    have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hsc]
    obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r1 .x10 .x0 1#12 (by rw [hr1_code, hr1_pc]; exact hcode53))
    have hr2_pc : r2.pc = CODE_BASE + 216#64 := by rw [hr2_pc', hr1_pc]; rfl
    have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
    obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r2 .x11 .x0 0#12 (by rw [hr2_code, hr2_pc]; exact hcode54))
    have hr3_pc : r3.pc = CODE_BASE + 220#64 := by rw [hr3_pc', hr2_pc]; rfl
    have hr3_x1 : r3.getReg .x1 = HALT_ADDR := by simp [hr3_reg, hr2_reg, hr1_reg, hx1]
    have hr4_raw := step_JALR r3 .x0 .x1 0#12 (by rw [hr3_code', hr2_code, hr3_pc]; exact hcode55) (by rw [hr3_x1]; rfl)
    simp only [MachineState.setReg_x0] at hr4_raw
    obtain ⟨r4, hr4, hr4_pc', _, hr4_mem', hr4_cost, hr4_reg⟩ := mk_step_pc hr4_raw
    refine ⟨r4, by rw [stepN_cons 3 s r1 hr1, stepN_cons 2 r1 r2 hr2, stepN_cons 1 r2 r3 hr3, stepN_cons 0 r3 r4 hr4, stepN_zero],
      by rw [hr4_pc', hr3_x1]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, ↓reduceIte]; rfl, ?_, ?_⟩
    · rw [readOutWords_one, hr4_mem', hr3_mem', hr2_mem', hr1_mem', hx16, hx5]
      have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
      rw [h0, readDword_writeDword_same]
    · rw [hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
  have hctz_stage : ∀ (base_pc : Word) (k : Nat) (sh_hi sh_lo : BitVec 6) (imm_k : BitVec 12)
      (hk1 : 1 ≤ k) (hk64 : k < 64)
      (hhi : sh_hi.toNat = 64 - k) (hlo : sh_lo.toNat = k)
      (himm : (BitVec.signExtend 64 imm_k).toNat = k)
      (halign : isAlignedPC (base_pc + 4#64 + BitVec.signExtend 64 12#13) = true)
      (hskip_pc : base_pc + 4#64 + BitVec.signExtend 64 12#13 = base_pc + 16#64)
      (hfall_pc : base_pc + 4#64 + 4#64 + 4#64 + 4#64 = base_pc + 16#64)
      (s : MachineState) (pos : Nat) (inv : Word),
      s.code = loadWords CODE_BASE candidateWords →
      s.code base_pc = some (encode (.SLLI .x28 .x6 sh_hi)) →
      s.code (base_pc + 4#64) = some (encode (.BNE .x28 .x0 12#13)) →
      s.code (base_pc + 4#64 + 4#64) = some (encode (.SRLI .x6 .x6 sh_lo)) →
      s.code (base_pc + 4#64 + 4#64 + 4#64) = some (encode (.ADDI .x11 .x11 imm_k)) →
      s.pc = base_pc →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = taken →
      s.getReg .x16 = OUT_BASE →
      pos + 2 * k ≤ 64 →
      s.getReg .x6 = inv >>> pos →
      s.getReg .x11 = BitVec.ofNat 64 pos →
      (∃ j : Nat, j < 2 * k ∧ inv.getLsbD (pos + j) = true) →
      (∀ j : Nat, j < pos → inv.getLsbD j = false) →
      ∃ st_n s' pos', stepN st_n s = some s' ∧
        s'.pc = base_pc + 16#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = taken ∧
        s'.getReg .x16 = OUT_BASE ∧
        pos' + k ≤ 64 ∧
        s'.getReg .x6 = inv >>> pos' ∧
        s'.getReg .x11 = BitVec.ofNat 64 pos' ∧
        (∃ j : Nat, j < k ∧ inv.getLsbD (pos' + j) = true) ∧
        (∀ j : Nat, j < pos' → inv.getLsbD j = false) ∧
        s'.cost.le (s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }}) := by
    intro base_pc k sh_hi sh_lo imm_k hk1 hk64 hhi hlo himm halign hskip_pc hfall_pc
      s pos inv hsc hc0 hc1 hc2 hc3 hpc hx1 hx5 hx16 hbound hx6 hx11 hex hbef
    obtain ⟨s1, hs1, hs1_pc', hs1_code', _, hs1_cost, hs1_reg⟩ :=
      mk_step_reg (by decide) (step_SLLI s .x28 .x6 sh_hi (by rw [hpc]; exact hc0))
    have hs1_pc : s1.pc = base_pc + 4#64 := by rw [hs1_pc', hpc]
    have hs1_x28 : s1.getReg .x28 = (inv >>> pos) <<< (64 - k) := by
      rw [hs1_reg]; simp [hx6, hhi]
    have hs2_raw := step_BNE s1 .x28 .x0 12#13 (by rw [hs1_code', hs1_pc]; exact hc1) (by decide) (fun _ => by rw [hs1_pc]; exact halign)
    by_cases hz : (inv >>> pos) <<< (64 - k) = 0#64
    · have hne_f : (s1.getReg .x28 != s1.getReg .x0) = false := by rw [hs1_x28, hz]; rfl
      rw [hne_f] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
      obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ := mk_step_pc hs2_raw
      have hs2_pc : s2.pc = base_pc + 4#64 + 4#64 := by rw [hs2_pc', hs1_pc]
      obtain ⟨s3, hs3, hs3_pc', hs3_code', _, hs3_cost, hs3_reg⟩ :=
        mk_step_reg (by decide) (step_SRLI s2 .x6 .x6 sh_lo (by rw [hs2_code', hs1_code', hs2_pc]; exact hc2))
      have hs3_pc : s3.pc = base_pc + 4#64 + 4#64 + 4#64 := by rw [hs3_pc', hs2_pc]
      obtain ⟨s4, hs4, hs4_pc', hs4_code', _, hs4_cost, hs4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x11 .x11 imm_k (by rw [hs3_code', hs2_code', hs1_code', hs3_pc]; exact hc3))
      have hlow_zero : ∀ j : Nat, j < k → inv.getLsbD (pos + j) = false := by
        intro j hj
        have h := (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mp hz j hj
        rw [BitVec.getLsbD_ushiftRight] at h
        exact h
      obtain ⟨j0, hj0_lt, hj0_t⟩ := hex
      have hj0_ge : k ≤ j0 := Classical.byContradiction fun hlt => by
        have hlt' : j0 < k := by omega
        have hf := hlow_zero j0 hlt'
        rw [hf] at hj0_t; exact Bool.noConfusion hj0_t
      refine ⟨4, s4, pos + k,
        by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
        by rw [hs4_pc', hs3_pc, hfall_pc],
        by rw [hs4_code', hs3_code', hs2_code', hs1_code', hsc],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx5],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16],
        by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]
        simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx6, hlo]
        exact ushiftRight_ushiftRight inv pos k
      · rw [hs4_reg]; simp only [↓reduceIte]
        simp only [hs3_reg, hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx11]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, himm]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · refine ⟨j0 - k, by omega, ?_⟩
        have heq : pos + k + (j0 - k) = pos + j0 := by omega
        rw [heq]; exact hj0_t
      · intro j hj
        by_cases hjp : j < pos
        · exact hbef j hjp
        · have hsub : j - pos < k := by omega
          have heq : pos + (j - pos) = j := by omega
          rw [← heq]; exact hlow_zero (j - pos) hsub
      · rw [hs4_cost, hs3_cost, hs2_cost, hs1_cost]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    · have hne_t : (s1.getReg .x28 != s1.getReg .x0) = true := by
        rw [hs1_x28]; simp only [MachineState.getReg_x0, bne_iff_ne]; exact hz
      rw [hne_t] at hs2_raw; simp only [↓reduceIte] at hs2_raw
      obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ := mk_step_pc hs2_raw
      have hex_lo : ∃ j : Nat, j < k ∧ inv.getLsbD (pos + j) = true :=
        Classical.byContradiction fun hno => hz <| (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mpr fun j hj => by
          rw [BitVec.getLsbD_ushiftRight]
          cases hv : inv.getLsbD (pos + j) with
          | false => rfl
          | true => exact False.elim (hno ⟨j, hj, hv⟩)
      refine ⟨2, s2, pos,
        by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
        by rw [hs2_pc', hs1_pc, hskip_pc],
        by rw [hs2_code', hs1_code', hsc],
        by simp [hs2_reg, hs1_reg, hx1],
        by simp [hs2_reg, hs1_reg, hx5],
        by simp [hs2_reg, hs1_reg, hx16],
        by omega,
        by simp [hs2_reg, hs1_reg, hx6],
        by simp [hs2_reg, hs1_reg, hx11],
        hex_lo, hbef, ?_⟩
      rw [hs2_cost, hs1_cost]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  -- Start execution from initMachineState
  let s0 := initMachineState candidateWords st cmd a0 a1 a2
  have hv_in : isValidAlignedAddr (s0.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
    simp only [s0, initMachineState_x10]; rfl
  obtain ⟨p1, hp0, hp1_pc', hp1_code', _, hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineState_code, initMachineState_pc]; exact hcode0) hv_in)
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
  have hp1_x5 : p1.getReg .x5 = taken := by
    rw [hp1_reg]; simp only [s0, initMachineState_mem, initMachineState_x10, ↓reduceIte]
    have h0 : IN_BASE + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    rw [h0, readDword_initPureMem st 0 (by omega) (by unfold MAX_ARRAY_LEN; omega)]
    simp only [taken, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < st.length), Option.getD_some]
  have hp1_x1 : p1.getReg .x1 = HALT_ADDR := by rw [hp1_reg]; rfl
  have hp1_x12 : p1.getReg .x12 = cmd := by rw [hp1_reg]; rfl
  have hp1_x13 : p1.getReg .x13 = a0 := by rw [hp1_reg]; rfl
  have hp1_x16 : p1.getReg .x16 = OUT_BASE := by rw [hp1_reg]; rfl
  have hp1_cmd_raw := step_BNE p1 .x12 .x0 144#13 (by rw [hp1_code, hp1_pc]; exact hcode1) (by decide) (fun _ => by rw [hp1_pc]; rfl)
  by_cases hcmd0 : cmd = 0#64
  · -- cmd == 0 (reserve)
    have hne0 : (p1.getReg .x12 != p1.getReg .x0) = false := by rw [hp1_x12, hcmd0]; rfl
    rw [hne0] at hp1_cmd_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hp1_cmd_raw
    obtain ⟨p2, hp1_cmd, hp2_pc', hp2_code', _, hp2_cost, hp2_reg⟩ := mk_step_pc hp1_cmd_raw
    have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
    have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
    obtain ⟨p3, hp2, hp3_pc', hp3_code', _, hp3_cost, hp3_reg⟩ :=
      mk_step_reg (by decide) (step_XORI p2 .x6 .x5 0xfff#12 (by rw [hp2_code, hp2_pc]; exact hcode2))
    have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
    have hp3_code : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_code', hp2_code]
    have hp3_x6 : p3.getReg .x6 = ~~~taken := by
      rw [hp3_reg]; simp only [↓reduceIte]; rw [hp2_reg, hp1_x5]; exact xori_neg1 taken
    have hp3_raw := step_BEQ p3 .x6 .x0 196#13 (by rw [hp3_code, hp3_pc]; exact hcode3) (by decide) (fun _ => by rw [hp3_pc]; rfl)
    by_cases hinv0 : ~~~taken = 0#64
    · have heq0 : (p3.getReg .x6 == p3.getReg .x0) = true := by rw [hp3_x6, hinv0]; rfl
      rw [heq0] at hp3_raw; simp only [↓reduceIte] at hp3_raw
      obtain ⟨p4, hp3, hp4_pc', hp4_code', _, hp4_cost, hp4_reg⟩ := mk_step_pc hp3_raw
      have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
        hrej p4 (by rw [hp4_code', hp3_code]) (by rw [hp4_pc', hp3_pc]; rfl)
          (by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x1])
          (by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x5])
          (by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x16])
      refine ⟨4 + 4, s_fin,
        stepN_trans (by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1_cmd, stepN_cons 1 p2 p3 hp2, stepN_cons 0 p3 p4 hp3, stepN_zero]) hrun_rej,
        hfin_pc, ?_, ?_⟩
      · rw [hfin_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen, s0]
      · simp only [denoteMachineValid, denoteSeatsStep, hcmd0, ↓reduceIte]
        right
        exact ⟨fun s hs => not_eq_zero_all_bits taken hinv0 s (by omega), hfin_x10, hfin_x11, hfin_out⟩
    · have heq0 : (p3.getReg .x6 == p3.getReg .x0) = false := by rw [hp3_x6]; simp [hinv0]
      rw [heq0] at hp3_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hp3_raw
      obtain ⟨p4, hp3, hp4_pc', hp4_code', _, hp4_cost, hp4_reg⟩ := mk_step_pc hp3_raw
      have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
      have hp4_code : p4.code = loadWords CODE_BASE candidateWords := by rw [hp4_code', hp3_code]
      obtain ⟨p5, hp4, hp5_pc', hp5_code', _, hp5_cost, hp5_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI p4 .x11 .x0 0#12 (by rw [hp4_code, hp4_pc]; exact hcode4))
      have hp5_pc : p5.pc = CODE_BASE + 20#64 := by rw [hp5_pc', hp4_pc]; rfl
      have hp5_code : p5.code = loadWords CODE_BASE candidateWords := by rw [hp5_code', hp4_code]
      have hrun_p5 : stepN 5 s0 = some p5 := by
        rw [stepN_cons 4 s0 p1 hp0, stepN_cons 3 p1 p2 hp1_cmd, stepN_cons 2 p2 p3 hp2,
            stepN_cons 1 p3 p4 hp3, stepN_cons 0 p4 p5 hp4, stepN_zero]
      have hp5_cost' : p5.cost = {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }} := by
        rw [hp5_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]; rfl
      have hex0 : ∃ j : Nat, j < 64 ∧ (~~~taken).getLsbD (0 + j) = true := by
        simpa using nonzero_exists_bit (~~~taken) hinv0
      obtain ⟨st1, q1, pos1, hq1_run, hq1_pc, hq1_code, hq1_x1, hq1_x5, hq1_x16, hq1_b, hq1_x6, hq1_x11, hq1_ex, hq1_bef, hq1_cost⟩ :=
        hctz_stage (CODE_BASE + 20#64) 32 32#6 32#6 32#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
          p5 0 (~~~taken) hp5_code
          (by rw [hp5_code]; exact hcode5) (by rw [hp5_code]; exact hcode6)
          (by rw [hp5_code]; exact hcode7) (by rw [hp5_code]; exact hcode8)
          hp5_pc (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x1])
          (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x5])
          (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x16])
          (by decide) (by simp [hp5_reg, hp4_reg, hp3_x6]) (by rw [hp5_reg]; rfl) hex0 (fun j hj => by omega)
      obtain ⟨st2, q2, pos2, hq2_run, hq2_pc, hq2_code, hq2_x1, hq2_x5, hq2_x16, hq2_b, hq2_x6, hq2_x11, hq2_ex, hq2_bef, hq2_cost⟩ :=
        hctz_stage (CODE_BASE + 36#64) 16 48#6 16#6 16#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
          q1 pos1 (~~~taken) hq1_code
          (by rw [hq1_code]; exact hcode9) (by rw [hq1_code]; exact hcode10)
          (by rw [hq1_code]; exact hcode11) (by rw [hq1_code]; exact hcode12)
          (by rw [hq1_pc]; rfl) hq1_x1 hq1_x5 hq1_x16 hq1_b hq1_x6 hq1_x11 hq1_ex hq1_bef
      obtain ⟨st3, q3, pos3, hq3_run, hq3_pc, hq3_code, hq3_x1, hq3_x5, hq3_x16, hq3_b, hq3_x6, hq3_x11, hq3_ex, hq3_bef, hq3_cost⟩ :=
        hctz_stage (CODE_BASE + 52#64) 8 56#6 8#6 8#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
          q2 pos2 (~~~taken) hq2_code
          (by rw [hq2_code]; exact hcode13) (by rw [hq2_code]; exact hcode14)
          (by rw [hq2_code]; exact hcode15) (by rw [hq2_code]; exact hcode16)
          (by rw [hq2_pc]; rfl) hq2_x1 hq2_x5 hq2_x16 hq2_b hq2_x6 hq2_x11 hq2_ex hq2_bef
      obtain ⟨st4, q4, pos4, hq4_run, hq4_pc, hq4_code, hq4_x1, hq4_x5, hq4_x16, hq4_b, hq4_x6, hq4_x11, hq4_ex, hq4_bef, hq4_cost⟩ :=
        hctz_stage (CODE_BASE + 68#64) 4 60#6 4#6 4#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
          q3 pos3 (~~~taken) hq3_code
          (by rw [hq3_code]; exact hcode17) (by rw [hq3_code]; exact hcode18)
          (by rw [hq3_code]; exact hcode19) (by rw [hq3_code]; exact hcode20)
          (by rw [hq3_pc]; rfl) hq3_x1 hq3_x5 hq3_x16 hq3_b hq3_x6 hq3_x11 hq3_ex hq3_bef
      obtain ⟨st5, q5, pos5, hq5_run, hq5_pc, hq5_code, hq5_x1, hq5_x5, hq5_x16, hq5_b, hq5_x6, hq5_x11, hq5_ex, hq5_bef, hq5_cost⟩ :=
        hctz_stage (CODE_BASE + 84#64) 2 62#6 2#6 2#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
          q4 pos4 (~~~taken) hq4_code
          (by rw [hq4_code]; exact hcode21) (by rw [hq4_code]; exact hcode22)
          (by rw [hq4_code]; exact hcode23) (by rw [hq4_code]; exact hcode24)
          (by rw [hq4_pc]; rfl) hq4_x1 hq4_x5 hq4_x16 hq4_b hq4_x6 hq4_x11 hq4_ex hq4_bef
      obtain ⟨st6, q6, pos6, hq6_run, hq6_pc, hq6_code, hq6_x1, hq6_x5, hq6_x16, hq6_b, hq6_x6, hq6_x11, hq6_ex, hq6_bef, hq6_cost⟩ :=
        hctz_stage (CODE_BASE + 100#64) 1 63#6 1#6 1#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
          q5 pos5 (~~~taken) hq5_code
          (by rw [hq5_code]; exact hcode25) (by rw [hq5_code]; exact hcode26)
          (by rw [hq5_code]; exact hcode27) (by rw [hq5_code]; exact hcode28)
          (by rw [hq5_pc]; rfl) hq5_x1 hq5_x5 hq5_x16 hq5_b hq5_x6 hq5_x11 hq5_ex hq5_bef
      have hrun_ctz : stepN (5 + st1 + st2 + st3 + st4 + st5 + st6) s0 = some q6 :=
        stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hrun_p5 hq1_run) hq2_run) hq3_run) hq4_run) hq5_run) hq6_run
      have hq6_cost_tot : q6.cost.le {{ alu := 20, mem := 1, branch := 8, mulDiv := 0 }} := by
        rw [hp5_cost'] at hq1_cost
        obtain ⟨a1, m1, b1, d1⟩ := hq1_cost; obtain ⟨a2, m2, b2, d2⟩ := hq2_cost
        obtain ⟨a3, m3, b3, d3⟩ := hq3_cost; obtain ⟨a4, m4, b4, d4⟩ := hq4_cost
        obtain ⟨a5, m5, b5, d5⟩ := hq5_cost; obtain ⟨a6, m6, b6, d6⟩ := hq6_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at a1 m1 b1 d1 a2 m2 b2 d2 a3 m3 b3 d3 a4 m4 b4 d4 a5 m5 b5 d5 a6 m6 b6 d6 ⊢ <;> omega
      have hpos6_lt64 : pos6 < 64 := by omega
      have hpos6_unset : bitAt taken pos6 = false := by
        obtain ⟨j0, hj0, hbit⟩ := hq6_ex
        have hj00 : j0 = 0 := by omega
        subst hj00
        rw [Nat.add_zero, BitVec.getLsbD_not] at hbit
        rw [bitAt_eq_getLsbD]; simp [hpos6_lt64] at hbit; exact hbit
      have hpos6_min : ∀ k : Nat, k < pos6 → bitAt taken k = true := by
        intro k hk
        have h := hq6_bef k hk
        rw [BitVec.getLsbD_not] at h
        rw [bitAt_eq_getLsbD]
        have hk64 : k < 64 := by omega
        simp [hk64] at h; exact h
      have hq6_pc' : q6.pc = CODE_BASE + 116#64 := by rw [hq6_pc]; rfl
      obtain ⟨c1, hr29, hc1_pc', hc1_code', _, hc1_cost, hc1_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI q6 .x7 .x0 {cap}#12 (by rw [hq6_code, hq6_pc']; exact hcode29))
      have hc1_pc : c1.pc = CODE_BASE + 120#64 := by rw [hc1_pc', hq6_pc']; rfl
      have hc1_code : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_code', hq6_code]
      have hc1_x7 : c1.getReg .x7 = BitVec.ofNat 64 {cap} := by rw [hc1_reg]; rfl
      have hc1_x11 : c1.getReg .x11 = BitVec.ofNat 64 pos6 := by rw [hc1_reg]; simp [hq6_x11]
      have hult_cap : BitVec.ult (c1.getReg .x11) (c1.getReg .x7) = decide (pos6 < {cap}) := by
        rw [hc1_x11, hc1_x7]; unfold BitVec.ult
        have h1 : (BitVec.ofNat 64 pos6).toNat = pos6 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (BitVec.ofNat 64 {cap}).toNat = {cap} := rfl
        rw [h1, h2]
      have hr30_raw := step_BGEU c1 .x11 .x7 88#13 (by rw [hc1_code, hc1_pc]; exact hcode30) (by decide) (fun _ => by rw [hc1_pc]; rfl)
      by_cases hlt_cap : pos6 < {cap}
      · rw [hult_cap, decide_eq_true hlt_cap] at hr30_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr30_raw
        obtain ⟨c2, hr30, hc2_pc', hc2_code', _, hc2_cost, hc2_reg⟩ := mk_step_pc hr30_raw
        have hc2_pc : c2.pc = CODE_BASE + 124#64 := by rw [hc2_pc', hc1_pc]; rfl
        have hc2_code : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_code', hc1_code]
        obtain ⟨c3, hr31, hc3_pc', hc3_code', _, hc3_cost, hc3_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI c2 .x28 .x0 1#12 (by rw [hc2_code, hc2_pc]; exact hcode31))
        have hc3_pc : c3.pc = CODE_BASE + 128#64 := by rw [hc3_pc', hc2_pc]; rfl
        have hc3_code : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_code', hc2_code]
        obtain ⟨c4, hr32, hc4_pc', hc4_code', _, hc4_cost, hc4_reg⟩ :=
          mk_step_reg (by decide) (step_SLL c3 .x28 .x28 .x11 (by rw [hc3_code, hc3_pc]; exact hcode32))
        have hc4_pc : c4.pc = CODE_BASE + 132#64 := by rw [hc4_pc', hc3_pc]; rfl
        have hc4_code : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_code', hc3_code]
        obtain ⟨c5, hr33, hc5_pc', hc5_code', _, hc5_cost, hc5_reg⟩ :=
          mk_step_reg (by decide) (step_OR c4 .x5 .x5 .x28 (by rw [hc4_code, hc4_pc]; exact hcode33))
        have hc5_pc : c5.pc = CODE_BASE + 136#64 := by rw [hc5_pc', hc4_pc]; rfl
        have hc5_code : c5.code = loadWords CODE_BASE candidateWords := by rw [hc5_code', hc4_code]
        have hc5_x16 : c5.getReg .x16 = OUT_BASE := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x16]
        have hc5_x5 : c5.getReg .x5 = setBitAt taken pos6 := by
          rw [hc5_reg]; simp only [↓reduceIte]
          have h4_x5 : c4.getReg .x5 = taken := by simp [hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x5]
          have h3_x28 : c3.getReg .x28 = 1#64 := by rw [hc3_reg]; rfl
          have h3_x11 : c3.getReg .x11 = BitVec.ofNat 64 pos6 := by simp [hc3_reg, hc2_reg, hc1_x11]
          have h4_x28 : c4.getReg .x28 = 1#64 <<< pos6 := by
            rw [hc4_reg]; simp only [↓reduceIte, h3_x28, h3_x11]
            have hmod : (BitVec.ofNat 64 pos6).toNat % 64 = pos6 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
          rw [h4_x5, h4_x28]; rfl
        have hv_out : isValidAlignedAddr (c5.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hc5_x16]; rfl
        obtain ⟨c6, hr34, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg⟩ :=
          mk_step_mem (step_SD c5 .x16 .x5 0#12 (by rw [hc5_code, hc5_pc]; exact hcode34) hv_out)
        have hc6_pc : c6.pc = CODE_BASE + 140#64 := by rw [hc6_pc', hc5_pc]; rfl
        have hc6_code : c6.code = loadWords CODE_BASE candidateWords := by rw [hc6_code', hc5_code]
        obtain ⟨c7, hr35, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI c6 .x10 .x0 0#12 (by rw [hc6_code, hc6_pc]; exact hcode35))
        have hc7_pc : c7.pc = CODE_BASE + 144#64 := by rw [hc7_pc', hc6_pc]; rfl
        have hc7_x1 : c7.getReg .x1 = HALT_ADDR := by simp [hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x1]
        have hr36_raw := step_JALR c7 .x0 .x1 0#12 (by rw [hc7_code', hc6_code, hc7_pc]; exact hcode36) (by rw [hc7_x1]; rfl)
        simp only [MachineState.setReg_x0] at hr36_raw
        obtain ⟨c8, hr36, hc8_pc', _, hc8_mem', hc8_cost, hc8_reg⟩ := mk_step_pc hr36_raw
        refine ⟨(5 + st1 + st2 + st3 + st4 + st5 + st6) + 8, c8,
          stepN_trans hrun_ctz (by rw [stepN_cons 7 q6 c1 hr29, stepN_cons 6 c1 c2 hr30, stepN_cons 5 c2 c3 hr31, stepN_cons 4 c3 c4 hr32, stepN_cons 3 c4 c5 hr33, stepN_cons 2 c5 c6 hr34, stepN_cons 1 c6 c7 hr35, stepN_cons 0 c7 c8 hr36, stepN_zero]),
          by rw [hc8_pc', hc7_x1]; rfl, ?_, ?_⟩
        · rw [hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost]
          obtain ⟨ha, hm, hb, hd⟩ := hq6_cost_tot
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen] at ha hm hb hd ⊢ <;> omega
        · simp only [denoteMachineValid, denoteSeatsStep, hcmd0, ↓reduceIte]
          left
          refine ⟨pos6, hlt_cap, hpos6_unset, hpos6_min,
            by simp only [hc8_reg, hc7_reg, ↓reduceIte]; rfl,
            by simp [hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_x11], ?_⟩
          simp only [machineStateLen]; rw [readOutWords_one, hc8_mem', hc7_mem', hc6_mem', hc5_x16, hc5_x5]
          have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
          rw [h0, readDword_writeDword_same]
      · rw [hult_cap, decide_eq_false hlt_cap] at hr30_raw; simp only [Bool.not_false, ↓reduceIte] at hr30_raw
        obtain ⟨c2, hr30, hc2_pc', hc2_code', _, hc2_cost, hc2_reg⟩ := mk_step_pc hr30_raw
        have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
          hrej c2 (by rw [hc2_code', hc1_code]) (by rw [hc2_pc', hc1_pc]; rfl)
            (by simp [hc2_reg, hc1_reg, hq6_x1])
            (by simp [hc2_reg, hc1_reg, hq6_x5])
            (by simp [hc2_reg, hc1_reg, hq6_x16])
        refine ⟨(5 + st1 + st2 + st3 + st4 + st5 + st6) + 2 + 4, s_fin,
          stepN_trans (stepN_trans hrun_ctz (by rw [stepN_cons 1 q6 c1 hr29, stepN_cons 0 c1 c2 hr30, stepN_zero])) hrun_rej,
          hfin_pc, ?_, ?_⟩
        · rw [hfin_cost, hc2_cost, hc1_cost]
          obtain ⟨ha, hm, hb, hd⟩ := hq6_cost_tot
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen] at ha hm hb hd ⊢ <;> omega
        · simp only [denoteMachineValid, denoteSeatsStep, hcmd0, ↓reduceIte]
          right
          exact ⟨fun s hs => hpos6_min s (by omega), hfin_x10, hfin_x11, hfin_out⟩
  · -- cmd != 0 (check release or unknown cmd)
    have hne0 : (p1.getReg .x12 != p1.getReg .x0) = true := by rw [hp1_x12]; simp [bne_iff_ne, hcmd0]
    rw [hne0] at hp1_cmd_raw; simp only [↓reduceIte] at hp1_cmd_raw
    obtain ⟨r0, hp1_cmd, hr0_pc', hr0_code', _, hr0_cost, hr0_reg⟩ := mk_step_pc hp1_cmd_raw
    have hr0_pc : r0.pc = CODE_BASE + 148#64 := by rw [hr0_pc', hp1_pc]; rfl
    have hr0_code : r0.code = loadWords CODE_BASE candidateWords := by rw [hr0_code', hp1_code]
    obtain ⟨r1, hr37, hr1_pc', hr1_code', _, hr1_cost, hr1_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r0 .x7 .x0 1#12 (by rw [hr0_code, hr0_pc]; exact hcode37))
    have hr1_pc : r1.pc = CODE_BASE + 152#64 := by rw [hr1_pc', hr0_pc]; rfl
    have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hr0_code]
    have hr1_x7 : r1.getReg .x7 = 1#64 := by rw [hr1_reg]; rfl
    have hr1_x12 : r1.getReg .x12 = cmd := by simp [hr1_reg, hr0_reg, hp1_x12]
    have hr38_raw := step_BNE r1 .x12 .x7 56#13 (by rw [hr1_code, hr1_pc]; exact hcode38) (by decide) (fun _ => by rw [hr1_pc]; rfl)
    by_cases hcmd1 : cmd = 1#64
    · have hne1 : (r1.getReg .x12 != r1.getReg .x7) = false := by rw [hr1_x12, hr1_x7, hcmd1]; rfl
      rw [hne1] at hr38_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hr38_raw
      obtain ⟨r2, hr38, hr2_pc', hr2_code', _, hr2_cost, hr2_reg⟩ := mk_step_pc hr38_raw
      have hr2_pc : r2.pc = CODE_BASE + 156#64 := by rw [hr2_pc', hr1_pc]; rfl
      have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
      obtain ⟨r3, hr39, hr3_pc', hr3_code', _, hr3_cost, hr3_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI r2 .x7 .x0 {cap}#12 (by rw [hr2_code, hr2_pc]; exact hcode39))
      have hr3_pc : r3.pc = CODE_BASE + 160#64 := by rw [hr3_pc', hr2_pc]; rfl
      have hr3_code : r3.code = loadWords CODE_BASE candidateWords := by rw [hr3_code', hr2_code]
      have hr3_x7 : r3.getReg .x7 = BitVec.ofNat 64 {cap} := by rw [hr3_reg]; rfl
      have hr3_x13 : r3.getReg .x13 = a0 := by simp [hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x13]
      have hult_a0 : BitVec.ult (r3.getReg .x13) (r3.getReg .x7) = decide (a0.toNat < {cap}) := by
        rw [hr3_x13, hr3_x7]; unfold BitVec.ult
        have hc : (BitVec.ofNat 64 {cap}).toNat = {cap} := rfl
        rw [hc]
      have hr40_raw := step_BGEU r3 .x13 .x7 48#13 (by rw [hr3_code, hr3_pc]; exact hcode40) (by decide) (fun _ => by rw [hr3_pc]; rfl)
      by_cases ha0_lt : a0.toNat < {cap}
      · rw [hult_a0, decide_eq_true ha0_lt] at hr40_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr40_raw
        obtain ⟨r4, hr40, hr4_pc', hr4_code', _, hr4_cost, hr4_reg⟩ := mk_step_pc hr40_raw
        have hr4_pc : r4.pc = CODE_BASE + 164#64 := by rw [hr4_pc', hr3_pc]; rfl
        have hr4_code : r4.code = loadWords CODE_BASE candidateWords := by rw [hr4_code', hr3_code]
        obtain ⟨r5, hr41, hr5_pc', hr5_code', _, hr5_cost, hr5_reg⟩ :=
          mk_step_reg (by decide) (step_SRL r4 .x28 .x5 .x13 (by rw [hr4_code, hr4_pc]; exact hcode41))
        have hr5_pc : r5.pc = CODE_BASE + 168#64 := by rw [hr5_pc', hr4_pc]; rfl
        have hr5_code : r5.code = loadWords CODE_BASE candidateWords := by rw [hr5_code', hr4_code]
        obtain ⟨r6, hr42, hr6_pc', hr6_code', _, hr6_cost, hr6_reg⟩ :=
          mk_step_reg (by decide) (step_ANDI r5 .x28 .x28 1#12 (by rw [hr5_code, hr5_pc]; exact hcode42))
        have hr6_pc : r6.pc = CODE_BASE + 172#64 := by rw [hr6_pc', hr5_pc]; rfl
        have hr6_code : r6.code = loadWords CODE_BASE candidateWords := by rw [hr6_code', hr5_code]
        have ha0_mod : a0.toNat % 64 = a0.toNat := Nat.mod_eq_of_lt (by omega)
        have hr6_x28 : r6.getReg .x28 = (taken >>> a0.toNat) &&& BitVec.signExtend 64 1#12 := by
          have hr4_x5 : r4.getReg .x5 = taken := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5]
          have hr4_x13 : r4.getReg .x13 = a0 := by rw [hr4_reg]; exact hr3_x13
          rw [hr6_reg]; simp only [↓reduceIte]
          rw [hr5_reg]; simp only [↓reduceIte, hr4_x5, hr4_x13, ha0_mod]; rfl
        have hr43_raw := step_BEQ r6 .x28 .x0 36#13 (by rw [hr6_code, hr6_pc]; exact hcode43) (by decide) (fun _ => by rw [hr6_pc]; rfl)
        cases hbit : bitAt taken a0.toNat with
        | false =>
          have hbit_z : (r6.getReg .x28 == r6.getReg .x0) = true := by
            rw [hr6_x28, MachineState.getReg_x0]; exact (and_one_eq_zero_iff (taken >>> a0.toNat)).mpr hbit
          rw [hbit_z] at hr43_raw; simp only [↓reduceIte] at hr43_raw
          obtain ⟨r7, hr43, hr7_pc', hr7_code', _, hr7_cost, hr7_reg⟩ := mk_step_pc hr43_raw
          have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
            hrej r7 (by rw [hr7_code', hr6_code]) (by rw [hr7_pc', hr6_pc]; rfl)
              (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1])
              (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5])
              (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16])
          refine ⟨9 + 4, s_fin,
            stepN_trans (by rw [stepN_cons 8 s0 p1 hp0, stepN_cons 7 p1 r0 hp1_cmd, stepN_cons 6 r0 r1 hr37, stepN_cons 5 r1 r2 hr38, stepN_cons 4 r2 r3 hr39, stepN_cons 3 r3 r4 hr40, stepN_cons 2 r4 r5 hr41, stepN_cons 1 r5 r6 hr42, stepN_cons 0 r6 r7 hr43, stepN_zero]) hrun_rej,
            hfin_pc, ?_, ?_⟩
          · rw [hfin_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen, s0]
          · simp only [denoteMachineValid, denoteSeatsStep, hcmd1, ↓reduceIte]
            right
            exact ⟨fun ⟨_, hb⟩ => by rw [hbit] at hb; exact Bool.noConfusion hb, hfin_x10, hfin_x11, hfin_out⟩
        | true =>
          have hbit_nz : (r6.getReg .x28 == r6.getReg .x0) = false := by
            rw [hr6_x28, MachineState.getReg_x0]
            cases hz : (((taken >>> a0.toNat) &&& BitVec.signExtend 64 1#12) == 0#64) with
            | false => rfl
            | true =>
              have hf := (and_one_eq_zero_iff (taken >>> a0.toNat)).mp hz
              change bitAt taken a0.toNat = false at hf
              rw [hbit] at hf; exact Bool.noConfusion hf
          rw [hbit_nz] at hr43_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hr43_raw
          obtain ⟨r7, hr43, hr7_pc', hr7_code', _, hr7_cost, hr7_reg⟩ := mk_step_pc hr43_raw
          have hr7_pc : r7.pc = CODE_BASE + 176#64 := by rw [hr7_pc', hr6_pc]; rfl
          have hr7_code : r7.code = loadWords CODE_BASE candidateWords := by rw [hr7_code', hr6_code]
          obtain ⟨r8, hr44, hr8_pc', hr8_code', _, hr8_cost, hr8_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI r7 .x28 .x0 1#12 (by rw [hr7_code, hr7_pc]; exact hcode44))
          have hr8_pc : r8.pc = CODE_BASE + 180#64 := by rw [hr8_pc', hr7_pc]; rfl
          have hr8_code : r8.code = loadWords CODE_BASE candidateWords := by rw [hr8_code', hr7_code]
          obtain ⟨r9, hr45, hr9_pc', hr9_code', _, hr9_cost, hr9_reg⟩ :=
            mk_step_reg (by decide) (step_SLL r8 .x28 .x28 .x13 (by rw [hr8_code, hr8_pc]; exact hcode45))
          have hr9_pc : r9.pc = CODE_BASE + 184#64 := by rw [hr9_pc', hr8_pc]; rfl
          have hr9_code : r9.code = loadWords CODE_BASE candidateWords := by rw [hr9_code', hr8_code]
          obtain ⟨r10, hr46, hr10_pc', hr10_code', _, hr10_cost, hr10_reg⟩ :=
            mk_step_reg (by decide) (step_XORI r9 .x28 .x28 0xfff#12 (by rw [hr9_code, hr9_pc]; exact hcode46))
          have hr10_pc : r10.pc = CODE_BASE + 188#64 := by rw [hr10_pc', hr9_pc]; rfl
          have hr10_code : r10.code = loadWords CODE_BASE candidateWords := by rw [hr10_code', hr9_code]
          obtain ⟨r11, hr47, hr11_pc', hr11_code', _, hr11_cost, hr11_reg⟩ :=
            mk_step_reg (by decide) (step_AND r10 .x5 .x5 .x28 (by rw [hr10_code, hr10_pc]; exact hcode47))
          have hr11_pc : r11.pc = CODE_BASE + 192#64 := by rw [hr11_pc', hr10_pc]; rfl
          have hr11_code : r11.code = loadWords CODE_BASE candidateWords := by rw [hr11_code', hr10_code]
          have hr11_x16 : r11.getReg .x16 = OUT_BASE := by
            simp [hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16]
          have hr11_x5 : r11.getReg .x5 = clearBitAt taken a0.toNat := by
            have h10_x5 : r10.getReg .x5 = taken := by
              simp [hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5]
            have h8_x28 : r8.getReg .x28 = 1#64 := by rw [hr8_reg]; rfl
            have h8_x13 : r8.getReg .x13 = a0 := by simp [hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_x13]
            have h9_x28 : r9.getReg .x28 = 1#64 <<< a0.toNat := by
              rw [hr9_reg]; simp only [↓reduceIte, h8_x28, h8_x13, ha0_mod]
            have h10_x28 : r10.getReg .x28 = ~~~(1#64 <<< a0.toNat) := by
              rw [hr10_reg]; simp only [↓reduceIte, h9_x28]; exact xori_neg1 _
            rw [hr11_reg]; simp only [↓reduceIte, h10_x5, h10_x28]; rfl
          have hv_out : isValidAlignedAddr (r11.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hr11_x16]; rfl
          obtain ⟨r12, hr48, hr12_pc', hr12_code', hr12_mem', hr12_cost, hr12_reg⟩ :=
            mk_step_mem (step_SD r11 .x16 .x5 0#12 (by rw [hr11_code, hr11_pc]; exact hcode48) hv_out)
          have hr12_pc : r12.pc = CODE_BASE + 196#64 := by rw [hr12_pc', hr11_pc]; rfl
          have hr12_code : r12.code = loadWords CODE_BASE candidateWords := by rw [hr12_code', hr11_code]
          obtain ⟨r13, hr49, hr13_pc', hr13_code', hr13_mem', hr13_cost, hr13_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI r12 .x10 .x0 0#12 (by rw [hr12_code, hr12_pc]; exact hcode49))
          have hr13_pc : r13.pc = CODE_BASE + 200#64 := by rw [hr13_pc', hr12_pc]; rfl
          have hr13_code : r13.code = loadWords CODE_BASE candidateWords := by rw [hr13_code', hr12_code]
          obtain ⟨r14, hr50, hr14_pc', hr14_code', hr14_mem', hr14_cost, hr14_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI r13 .x11 .x0 0#12 (by rw [hr13_code, hr13_pc]; exact hcode50))
          have hr14_pc : r14.pc = CODE_BASE + 204#64 := by rw [hr14_pc', hr13_pc]; rfl
          have hr14_x1 : r14.getReg .x1 = HALT_ADDR := by
            simp [hr14_reg, hr13_reg, hr12_reg, hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1]
          have hr51_raw := step_JALR r14 .x0 .x1 0#12 (by rw [hr14_code', hr13_code, hr14_pc]; exact hcode51) (by rw [hr14_x1]; rfl)
          simp only [MachineState.setReg_x0] at hr51_raw
          obtain ⟨r15, hr51, hr15_pc', _, hr15_mem', hr15_cost, hr15_reg⟩ := mk_step_pc hr51_raw
          refine ⟨9 + 8, r15,
            stepN_trans
              (by rw [stepN_cons 8 s0 p1 hp0, stepN_cons 7 p1 r0 hp1_cmd, stepN_cons 6 r0 r1 hr37, stepN_cons 5 r1 r2 hr38, stepN_cons 4 r2 r3 hr39, stepN_cons 3 r3 r4 hr40, stepN_cons 2 r4 r5 hr41, stepN_cons 1 r5 r6 hr42, stepN_cons 0 r6 r7 hr43, stepN_zero])
              (by rw [stepN_cons 7 r7 r8 hr44, stepN_cons 6 r8 r9 hr45, stepN_cons 5 r9 r10 hr46, stepN_cons 4 r10 r11 hr47, stepN_cons 3 r11 r12 hr48, stepN_cons 2 r12 r13 hr49, stepN_cons 1 r13 r14 hr50, stepN_cons 0 r14 r15 hr51, stepN_zero]),
            by rw [hr15_pc', hr14_x1]; rfl, ?_, ?_⟩
          · rw [hr15_cost, hr14_cost, hr13_cost, hr12_cost, hr11_cost, hr10_cost, hr9_cost, hr8_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen, s0]
          · simp only [denoteMachineValid, denoteSeatsStep, hcmd1, ↓reduceIte]
            left
            refine ⟨ha0_lt, hbit, by simp only [hr15_reg, hr14_reg, hr13_reg, reduceCtorEq, ↓reduceIte]; rfl, by simp only [hr15_reg, hr14_reg, ↓reduceIte]; rfl, ?_⟩
            simp only [machineStateLen]; rw [readOutWords_one, hr15_mem', hr14_mem', hr13_mem', hr12_mem', hr11_x16, hr11_x5]
            have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
            rw [h0, readDword_writeDword_same]
      · rw [hult_a0, decide_eq_false ha0_lt] at hr40_raw; simp only [Bool.not_false, ↓reduceIte] at hr40_raw
        obtain ⟨r4, hr40, hr4_pc', hr4_code', _, hr4_cost, hr4_reg⟩ := mk_step_pc hr40_raw
        have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
          hrej r4 (by rw [hr4_code', hr3_code]) (by rw [hr4_pc', hr3_pc]; rfl)
            (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1])
            (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5])
            (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16])
        refine ⟨6 + 4, s_fin,
          stepN_trans (by rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 r0 hp1_cmd, stepN_cons 3 r0 r1 hr37, stepN_cons 2 r1 r2 hr38, stepN_cons 1 r2 r3 hr39, stepN_cons 0 r3 r4 hr40, stepN_zero]) hrun_rej,
          hfin_pc, ?_, ?_⟩
        · rw [hfin_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen, s0]
        · simp only [denoteMachineValid, denoteSeatsStep, hcmd1, ↓reduceIte]
          right
          exact ⟨fun ⟨hlt, _⟩ => ha0_lt hlt, hfin_x10, hfin_x11, hfin_out⟩
    · have hne1 : (r1.getReg .x12 != r1.getReg .x7) = true := by
        rw [hr1_x12, hr1_x7]; simp [bne_iff_ne, hcmd1]
      rw [hne1] at hr38_raw; simp only [↓reduceIte] at hr38_raw
      obtain ⟨r2, hr38, hr2_pc', hr2_code', _, hr2_cost, hr2_reg⟩ := mk_step_pc hr38_raw
      have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
        hrej r2 (by rw [hr2_code', hr1_code]) (by rw [hr2_pc', hr1_pc]; rfl)
          (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x1])
          (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x5])
          (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x16])
      refine ⟨4 + 4, s_fin,
        stepN_trans (by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 r0 hp1_cmd, stepN_cons 1 r0 r1 hr37, stepN_cons 0 r1 r2 hr38, stepN_zero]) hrun_rej,
        hfin_pc, ?_, ?_⟩
      · rw [hfin_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen, s0]
      · simp only [denoteMachineValid, denoteSeatsStep, hcmd0, hcmd1, ↓reduceIte]
        exact ⟨hfin_x10, hfin_x11, hfin_out⟩
{machine_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 8: MachineTask.ledger (accounts : 2..64)
# ---------------------------------------------------------------------------

def compile_ledger(spec: ParsedSpec) -> Tuple[List[int], LinearCost, str]:
    accounts = int(spec.task_param)
    assert 2 <= accounts <= 64
    words = [
        ADDI(5, 10, 0),     # 0  (pc+0):   src_p = IN_BASE
        ADDI(6, 16, 0),     # 1  (pc+4):   dst_p = OUT_BASE
        SLLI(7, 11, 3),     # 2  (pc+8):   byte_len = accounts * 8
        ADD(7, 10, 7),      # 3  (pc+12):  end_p = IN_BASE + 8 * accounts
        LD(28, 5, 0),       # 4  (pc+16):  tmp = *src_p
        SD(6, 28, 0),       # 5  (pc+20):  *dst_p = tmp
        ADDI(5, 5, 8),      # 6  (pc+24):  src_p += 8
        ADDI(6, 6, 8),      # 7  (pc+28):  dst_p += 8
        BLTU(5, 7, -16),    # 8  (pc+32):  if src_p < end_p goto copy_loop (pc+16)
        BNE(12, 0, 84),     # 9  (pc+36):  if cmd != 0 goto reject (pc+120, w30)
        BGEU(13, 11, 80),   # 10 (pc+40):  if src >= accounts goto reject
        BGEU(14, 11, 76),   # 11 (pc+44):  if dst >= accounts goto reject
        BEQ(13, 14, 72),    # 12 (pc+48):  if src == dst goto reject
        SLLI(5, 13, 3),     # 13 (pc+52):  off_src = src * 8
        ADD(28, 10, 5),     # 14 (pc+56):  in_src = IN_BASE + off_src
        LD(29, 28, 0),      # 15 (pc+60):  bal_src = *in_src
        BLTU(29, 15, 56),   # 16 (pc+64):  if bal_src < amt goto reject
        SLLI(6, 14, 3),     # 17 (pc+68):  off_dst = dst * 8
        ADD(28, 10, 6),     # 18 (pc+72):  in_dst = IN_BASE + off_dst
        LD(30, 28, 0),      # 19 (pc+76):  bal_dst = *in_dst
        ADD(31, 30, 15),    # 20 (pc+80):  new_dst = bal_dst + amt
        BLTU(31, 30, 36),   # 21 (pc+84):  if new_dst < bal_dst (ovf) goto reject
        SUB(29, 29, 15),    # 22 (pc+88):  new_src = bal_src - amt
        ADD(28, 16, 5),     # 23 (pc+92):  out_src = OUT_BASE + off_src
        SD(28, 29, 0),      # 24 (pc+96):  *out_src = new_src
        ADD(28, 16, 6),     # 25 (pc+100): out_dst = OUT_BASE + off_dst
        SD(28, 31, 0),      # 26 (pc+104): *out_dst = new_dst
        ADDI(10, 0, 0),     # 27 (pc+108): status = 0
        ADDI(11, 0, 0),     # 28 (pc+112): reply = 0
        JALR(0, 1, 0),      # 29 (pc+116): ret
        ADDI(10, 0, 1),     # 30 (pc+120): status = 1
        ADDI(11, 0, 0),     # 31 (pc+124): reply = 0
        JALR(0, 1, 0),      # 32 (pc+128): ret
    ]
    cost = LinearCost(2, 14, 2, 4, 1, 7, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.LinearCostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}
private theorem out_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem out_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk
  have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, out_toNat k hk1, h8, out_toNat (k + 1) hk2]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem write_out_preserves_in (m : Word → BitVec 8) (k j : Nat) (v : Word)
    (hk : k < MAX_ARRAY_LEN) (hj : j < MAX_ARRAY_LEN) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) v) (IN_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * j)) := by
  have h1 : (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := out_toNat k (Nat.le_of_lt hk)
  have h2 : (IN_BASE + BitVec.ofNat 64 (8 * j)).toNat = IN_BASE.toNat + 8 * j := ptr_toNat j (Nat.le_of_lt hj)
  have hbi : IN_BASE.toNat = 0x40000000 := rfl
  have hbo : OUT_BASE.toNat = 0x40004000 := rfl
  unfold MAX_ARRAY_LEN at hk hj
  exact readDword_writeDword_disjoint m _ _ v (by omega) (by omega) (Or.inr (by omega))

private theorem write_out_preserves_out_ne (m : Word → BitVec 8) (k j : Nat) (v : Word)
    (hk : k < MAX_ARRAY_LEN) (hj : j < MAX_ARRAY_LEN) (hne : k ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) v) (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have h1 : (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := out_toNat k (Nat.le_of_lt hk)
  have h2 : (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat = OUT_BASE.toNat + 8 * j := out_toNat j (Nat.le_of_lt hj)
  have hbo : OUT_BASE.toNat = 0x40004000 := rfl
  unfold MAX_ARRAY_LEN at hk hj
  apply readDword_writeDword_disjoint m _ _ v (by omega) (by omega)
  by_cases hlt : k < j
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem sll3_word_lt (x : Word) (hx : x.toNat < MAX_ARRAY_LEN) :
    x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hx
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ult_add_false_iff (a b : Word) :
    BitVec.ult (a + b) a = false ↔ a.toNat + b.toNat < 2 ^ 64 := by
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_false_iff_not]
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem ult_false_iff_ule (a b : Word) :
    BitVec.ult a b = false ↔ BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  refine ⟨by decide, fun bal cmd src dst amt hdom => ?_⟩
  obtain ⟨hacc2, hacc64, hlen⟩ := hdom
  have hmax : bal.length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
  have hcode0  := fetch_at 0  _ (.ADDI .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.ADDI .x6  .x16 0#12) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.SLLI .x7  .x11 3#6)  rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.ADD  .x7  .x10 .x7)  rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.LD   .x28 .x5  0#12) rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.SD   .x6  .x28 0#12) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.ADDI .x5  .x5  8#12) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ (.ADDI .x6  .x6  8#12) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.BLTU .x5  .x7  (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.BNE  .x12 .x0  84#13) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.BGEU .x13 .x11 80#13) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.BGEU .x14 .x11 76#13) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.BEQ  .x13 .x14 72#13) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.SLLI .x5  .x13 3#6)  rfl rfl (by decide)
  have hcode14 := fetch_at 14 _ (.ADD  .x28 .x10 .x5)  rfl rfl (by decide)
  have hcode15 := fetch_at 15 _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
  have hcode16 := fetch_at 16 _ (.BLTU .x29 .x15 56#13) rfl rfl (by decide)
  have hcode17 := fetch_at 17 _ (.SLLI .x6  .x14 3#6)  rfl rfl (by decide)
  have hcode18 := fetch_at 18 _ (.ADD  .x28 .x10 .x6)  rfl rfl (by decide)
  have hcode19 := fetch_at 19 _ (.LD   .x30 .x28 0#12) rfl rfl (by decide)
  have hcode20 := fetch_at 20 _ (.ADD  .x31 .x30 .x15) rfl rfl (by decide)
  have hcode21 := fetch_at 21 _ (.BLTU .x31 .x30 36#13) rfl rfl (by decide)
  have hcode22 := fetch_at 22 _ (.SUB  .x29 .x29 .x15) rfl rfl (by decide)
  have hcode23 := fetch_at 23 _ (.ADD  .x28 .x16 .x5)  rfl rfl (by decide)
  have hcode24 := fetch_at 24 _ (.SD   .x28 .x29 0#12) rfl rfl (by decide)
  have hcode25 := fetch_at 25 _ (.ADD  .x28 .x16 .x6)  rfl rfl (by decide)
  have hcode26 := fetch_at 26 _ (.SD   .x28 .x31 0#12) rfl rfl (by decide)
  have hcode27 := fetch_at 27 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode28 := fetch_at 28 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode29 := fetch_at 29 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode30 := fetch_at 30 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hcode31 := fetch_at 31 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode32 := fetch_at 32 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 120#64 →
      s.getReg .x1 = HALT_ADDR →
      (∀ (j : Nat) (hj : j < bal.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) →
      ∃ s', stepN 3 s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 1#64 ∧
        s'.getReg .x11 = 0#64 ∧
        readOutWords s'.mem {accounts} = bal ∧
        s'.cost = s.cost + {{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }} := by
    intro s hsc hpc hx1 hout
    obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hcode30))
    have hr1_pc : r1.pc = CODE_BASE + 124#64 := by rw [hr1_pc', hpc]; rfl
    have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hsc]
    obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r1 .x11 .x0 0#12 (by rw [hr1_code, hr1_pc]; exact hcode31))
    have hr2_pc : r2.pc = CODE_BASE + 128#64 := by rw [hr2_pc', hr1_pc]; rfl
    have hr2_x1 : r2.getReg .x1 = HALT_ADDR := by simp [hr2_reg, hr1_reg, hx1]
    have hr3_raw := step_JALR r2 .x0 .x1 0#12 (by rw [hr2_code', hr1_code, hr2_pc]; exact hcode32) (by rw [hr2_x1]; rfl)
    simp only [MachineState.setReg_x0] at hr3_raw
    obtain ⟨r3, hr3, hr3_pc', _, hr3_mem', hr3_cost, hr3_reg⟩ := mk_step_pc hr3_raw
    refine ⟨r3, by rw [stepN_cons 2 s r1 hr1, stepN_cons 1 r1 r2 hr2, stepN_cons 0 r2 r3 hr3, stepN_zero],
      by rw [hr3_pc', hr2_x1]; rfl,
      by simp only [hr3_reg, hr2_reg, hr1_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr3_reg, hr2_reg, ↓reduceIte]; rfl, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [readOutWords_length, hlen]
      · intro j hj1 hj2
        have hj_lt : j < {accounts} := by simp [readOutWords_length] at hj1; exact hj1
        rw [readOutWords_getElem r3.mem {accounts} j hj_lt, hr3_mem', hr2_mem', hr1_mem']
        exact hout j hj2
    · rw [hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc]; rfl
  have hcopy : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = bal.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 16#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = BitVec.ofNat 64 bal.length →
      s.getReg .x12 = cmd →
      s.getReg .x13 = src →
      s.getReg .x14 = dst →
      s.getReg .x15 = amt →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) →
      (∀ (j : Nat) (hj : j < bal.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) →
      (∀ (j : Nat) (hj : j < k), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'(by omega)) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 36#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧
        s'.getReg .x11 = BitVec.ofNat 64 bal.length ∧
        s'.getReg .x12 = cmd ∧
        s'.getReg .x13 = src ∧
        s'.getReg .x14 = dst ∧
        s'.getReg .x15 = amt ∧
        s'.getReg .x16 = OUT_BASE ∧
        (∀ (j : Nat) (hj : j < bal.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) ∧
        (∀ (j : Nat) (hj : j < bal.length), readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) ∧
        s'.cost.le (s.cost + {{ alu := 2 * rem, mem := 2 * rem, branch := rem, mulDiv := 0 }}) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hpc hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx5 hx6 hx7 hin hout
      have hk_lt : k < bal.length := by omega
      have hvin : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)
      obtain ⟨s1, hs1, hs1_pc', hs1_code', hs1_mem', hs1_cost, hs1_reg⟩ :=
        mk_step_reg (by decide) (step_LD s .x28 .x5 0#12 (by rw [hsc, hpc]; exact hcode4) hvin)
      have hs1_pc : s1.pc = CODE_BASE + 20#64 := by rw [hs1_pc', hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by rw [hs1_code', hsc]
      have hs1_x28 : s1.getReg .x28 = bal[k]'hk_lt := by
        rw [hs1_reg]; simp only [↓reduceIte, hx5, add_zero_imm]; exact hin k hk_lt
      have hs1_x6 : s1.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * k) := by rw [hs1_reg]; simp [hx6]
      have hvout : isValidAlignedAddr (s1.getReg .x6 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hs1_x6, add_zero_imm]; exact outBase_valid_dword k (by omega)
      obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ :=
        mk_step_mem (step_SD s1 .x6 .x28 0#12 (by rw [hs1_code, hs1_pc]; exact hcode5) hvout)
      have hs2_pc : s2.pc = CODE_BASE + 24#64 := by rw [hs2_pc', hs1_pc]; rfl
      have hs2_code : s2.code = loadWords CODE_BASE candidateWords := by rw [hs2_code', hs1_code]
      have hs2_mem : s2.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (bal[k]'hk_lt) := by
        rw [hs2_mem', hs1_mem', hs1_x6, hs1_x28, add_zero_imm]
      obtain ⟨s3, hs3, hs3_pc', hs3_code', hs3_mem', hs3_cost, hs3_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s2 .x5 .x5 8#12 (by rw [hs2_code, hs2_pc]; exact hcode6))
      have hs3_pc : s3.pc = CODE_BASE + 28#64 := by rw [hs3_pc', hs2_pc]; rfl
      have hs3_code : s3.code = loadWords CODE_BASE candidateWords := by rw [hs3_code', hs2_code]
      obtain ⟨s4, hs4, hs4_pc', hs4_code', hs4_mem', hs4_cost, hs4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 8#12 (by rw [hs3_code, hs3_pc]; exact hcode7))
      have hs4_pc : s4.pc = CODE_BASE + 32#64 := by rw [hs4_pc', hs3_pc]; rfl
      have hs4_code : s4.code = loadWords CODE_BASE candidateWords := by rw [hs4_code', hs3_code]
      have hs4_x5 : s4.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]
        simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx5]
        exact ptr_add8 k (by omega)
      have hs4_x6 : s4.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hs4_reg]; simp only [↓reduceIte]
        simp only [hs3_reg, hs2_reg, reduceCtorEq, ↓reduceIte, hs1_x6]
        exact out_add8 k (by omega)
      have hs4_x7 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) := by
        simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx7]
      have hs5_raw := step_BLTU s4 .x5 .x7 (BitVec.ofNat 13 (8192 - 16))
        (by rw [hs4_code, hs4_pc]; exact hcode8) (by decide) (fun _ => by rw [hs4_pc]; rfl)
      have hult_br : BitVec.ult (s4.getReg .x5) (s4.getReg .x7) = decide (k + 1 < bal.length) := by
        rw [hs4_x5, hs4_x7]; exact ptr_ult_iff (k + 1) bal.length (by omega) hmax
      obtain ⟨s5, hs5, hs5_pc', hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
      have hrun5 : stepN 5 s = some s5 := by
        rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
      have hs5_mem : s5.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (bal[k]'hk_lt) := by
        rw [hs5_mem', hs4_mem', hs3_mem', hs2_mem]
      have hin1 : ∀ (j : Nat) (hj : j < bal.length), readDword s5.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj := by
        intro j hj; rw [hs5_mem, write_out_preserves_in s.mem k j _ (by omega) (by omega)]; exact hin j hj
      have hout1 : ∀ (j : Nat) (hj : j < k + 1), readDword s5.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'(by omega) := by
        intro j hj; rw [hs5_mem]
        by_cases hjk : j < k
        · rw [write_out_preserves_out_ne s.mem k j _ (by omega) (by omega) (by omega)]; exact hout j hjk
        · have hjeq : j = k := by omega
          subst hjeq; exact readDword_writeDword_same _ _ _
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < bal.length) := by omega
        have hs5_pc : s5.pc = CODE_BASE + 36#64 := by
          rw [hs5_pc', hult_br, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hs4_pc]; rfl
        refine ⟨5, s5, hrun5, hs5_pc, by rw [hs5_code', hs4_code],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx12],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx14],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx15],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16],
          hin1, fun j hj => hout1 j (by omega), ?_⟩
        rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      | succ rem'' =>
        have hlt_rem : k + 1 < bal.length := by omega
        have hs5_pc : s5.pc = CODE_BASE + 16#64 := by
          rw [hs5_pc', hult_br, decide_eq_true hlt_rem]; simp only [↓reduceIte, hs4_pc]; rfl
        obtain ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_x11, hend_x12, hend_x13, hend_x14, hend_x15, hend_x16, hend_in, hend_out, hend_cost⟩ :=
          ih s5 (k + 1) (by omega) (by omega)
            (by rw [hs5_code', hs4_code]) hs5_pc
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx12])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx14])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx15])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16])
            (by rw [hs5_reg, hs4_x5]) (by rw [hs5_reg, hs4_x6]) (by rw [hs5_reg, hs4_x7])
            hin1 hout1
        refine ⟨5 + st_rest, s_end, stepN_trans hrun5 hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_x11, hend_x12, hend_x13, hend_x14, hend_x15, hend_x16, hend_in, hend_out, ?_⟩
        rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost] at hend_cost
        obtain ⟨ha, hm, hb, hd⟩ := hend_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  -- Prologue (words 0..3) + copy loop
  let s0 := initMachineState candidateWords bal cmd src dst amt
  obtain ⟨p1, hp0, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI s0 .x5 .x10 0#12 (by simp only [s0, initMachineState_code, initMachineState_pc]; exact hcode0))
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
  obtain ⟨p2, hp1, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x6 .x16 0#12 (by rw [hp1_code, hp1_pc]; exact hcode1))
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
  have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
  obtain ⟨p3, hp2, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
    mk_step_reg (by decide) (step_SLLI p2 .x7 .x11 3#6 (by rw [hp2_code, hp2_pc]; exact hcode2))
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
  have hp3_code : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_code', hp2_code]
  obtain ⟨p4, hp3, hp4_pc', hp4_code', hp4_mem', hp4_cost, hp4_reg⟩ :=
    mk_step_reg (by decide) (step_ADD p3 .x7 .x10 .x7 (by rw [hp3_code, hp3_pc]; exact hcode3))
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
  have hp4_x7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) := by
    rw [hp4_reg]; simp only [↓reduceIte]
    have h3_x10 : p3.getReg .x10 = IN_BASE := by simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
    have h3_x7 : p3.getReg .x7 = BitVec.ofNat 64 (8 * bal.length) := by
      rw [hp3_reg]; simp only [↓reduceIte]
      have h2_x11 : p2.getReg .x11 = BitVec.ofNat 64 bal.length := by simp only [hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
      rw [h2_x11]; exact sll3_mul8 bal.length hmax
    rw [h3_x10, h3_x7]
  have hrun_pro : stepN 4 s0 = some p4 := by
    rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1, stepN_cons 1 p2 p3 hp2, stepN_cons 0 p3 p4 hp3, stepN_zero]
  have hp4_cost' : p4.cost = {{ alu := 4, mem := 0, branch := 0, mulDiv := 0 }} := by
    rw [hp4_cost, hp3_cost, hp2_cost, hp1_cost]; rfl
  obtain ⟨st_c, g0, hrun_c, hg0_pc, hg0_code, hg0_x1, hg0_x10, hg0_x11, hg0_x12, hg0_x13, hg0_x14, hg0_x15, hg0_x16, hg0_in, hg0_out, hg0_cost⟩ :=
    hcopy bal.length p4 0 (by omega) (by omega)
      (by rw [hp4_code', hp3_code]) hp4_pc
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      hp4_x7
      (fun j hj => by rw [hp4_mem', hp3_mem', hp2_mem', hp1_mem']; exact readDword_initPureMem bal j hj hmax)
      (fun j hj => by omega)
  have hrun_g0 : stepN (4 + st_c) s0 = some g0 := stepN_trans hrun_pro hrun_c
  rw [hp4_cost'] at hg0_cost
  -- Guard 1: cmd == 0 (word 9)
  have hg9_raw := step_BNE g0 .x12 .x0 84#13 (by rw [hg0_code, hg0_pc]; exact hcode9) (by decide) (fun _ => by rw [hg0_pc]; rfl)
  by_cases hcmd0 : cmd = 0#64
  · have hne0 : (g0.getReg .x12 != g0.getReg .x0) = false := by rw [hg0_x12, hcmd0]; rfl
    rw [hne0] at hg9_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg9_raw
    obtain ⟨g1, hg9, hg1_pc', hg1_code', hg1_mem', hg1_cost, hg1_reg⟩ := mk_step_pc hg9_raw
    have hg1_pc : g1.pc = CODE_BASE + 40#64 := by rw [hg1_pc', hg0_pc]; rfl
    have hg1_code : g1.code = loadWords CODE_BASE candidateWords := by rw [hg1_code', hg0_code]
    have hult_src : BitVec.ult (g1.getReg .x13) (g1.getReg .x11) = decide (src.toNat < {accounts}) := by
      rw [hg1_reg, hg1_reg, hg0_x13, hg0_x11, hlen]; unfold BitVec.ult
      have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl
      rw [ha]
    have hg10_raw := step_BGEU g1 .x13 .x11 80#13 (by rw [hg1_code, hg1_pc]; exact hcode10) (by decide) (fun _ => by rw [hg1_pc]; rfl)
    by_cases hsrc : src.toNat < {accounts}
    · rw [hult_src, decide_eq_true hsrc] at hg10_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg10_raw
      obtain ⟨g2, hg10, hg2_pc', hg2_code', hg2_mem', hg2_cost, hg2_reg⟩ := mk_step_pc hg10_raw
      have hg2_pc : g2.pc = CODE_BASE + 44#64 := by rw [hg2_pc', hg1_pc]; rfl
      have hg2_code : g2.code = loadWords CODE_BASE candidateWords := by rw [hg2_code', hg1_code]
      have hult_dst : BitVec.ult (g2.getReg .x14) (g2.getReg .x11) = decide (dst.toNat < {accounts}) := by
        rw [hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x14, hg0_x11, hlen]; unfold BitVec.ult
        have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl
        rw [ha]
      have hg11_raw := step_BGEU g2 .x14 .x11 76#13 (by rw [hg2_code, hg2_pc]; exact hcode11) (by decide) (fun _ => by rw [hg2_pc]; rfl)
      by_cases hdst : dst.toNat < {accounts}
      · rw [hult_dst, decide_eq_true hdst] at hg11_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg11_raw
        obtain ⟨g3, hg11, hg3_pc', hg3_code', hg3_mem', hg3_cost, hg3_reg⟩ := mk_step_pc hg11_raw
        have hg3_pc : g3.pc = CODE_BASE + 48#64 := by rw [hg3_pc', hg2_pc]; rfl
        have hg3_code : g3.code = loadWords CODE_BASE candidateWords := by rw [hg3_code', hg2_code]
        have hg12_raw := step_BEQ g3 .x13 .x14 72#13 (by rw [hg3_code, hg3_pc]; exact hcode12) (by decide) (fun _ => by rw [hg3_pc]; rfl)
        by_cases hne_sd : src ≠ dst
        · have heq_sd : (g3.getReg .x13 == g3.getReg .x14) = false := by
            rw [hg3_reg, hg3_reg, hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x13, hg0_x14]; simp [hne_sd]
          rw [heq_sd] at hg12_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg12_raw
          obtain ⟨g4, hg12, hg4_pc', hg4_code', hg4_mem', hg4_cost, hg4_reg⟩ := mk_step_pc hg12_raw
          have hg4_pc : g4.pc = CODE_BASE + 52#64 := by rw [hg4_pc', hg3_pc]; rfl
          have hg4_code : g4.code = loadWords CODE_BASE candidateWords := by rw [hg4_code', hg3_code]
          obtain ⟨g5, hg13, hg5_pc', hg5_code', hg5_mem', hg5_cost, hg5_reg⟩ :=
            mk_step_reg (by decide) (step_SLLI g4 .x5 .x13 3#6 (by rw [hg4_code, hg4_pc]; exact hcode13))
          have hg5_pc : g5.pc = CODE_BASE + 56#64 := by rw [hg5_pc', hg4_pc]; rfl
          have hg5_code : g5.code = loadWords CODE_BASE candidateWords := by rw [hg5_code', hg4_code]
          have hg5_x5 : g5.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by
            rw [hg5_reg]; simp only [↓reduceIte]
            rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x13]
            exact sll3_word_lt src (by unfold MAX_ARRAY_LEN; omega)
          obtain ⟨g6, hg14, hg6_pc', hg6_code', hg6_mem', hg6_cost, hg6_reg⟩ :=
            mk_step_reg (by decide) (step_ADD g5 .x28 .x10 .x5 (by rw [hg5_code, hg5_pc]; exact hcode14))
          have hg6_pc : g6.pc = CODE_BASE + 60#64 := by rw [hg6_pc', hg5_pc]; rfl
          have hg6_code : g6.code = loadWords CODE_BASE candidateWords := by rw [hg6_code', hg5_code]
          have hg6_x28 : g6.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * src.toNat) := by
            rw [hg6_reg]; simp only [↓reduceIte, hg5_x5]
            rw [hg5_reg]; simp only [reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x10]
          have hv_src : isValidAlignedAddr (g6.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hg6_x28, add_zero_imm]; exact inBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)
          obtain ⟨g7, hg15, hg7_pc', hg7_code', hg7_mem', hg7_cost, hg7_reg⟩ :=
            mk_step_reg (by decide) (step_LD g6 .x29 .x28 0#12 (by rw [hg6_code, hg6_pc]; exact hcode15) hv_src)
          have hg7_pc : g7.pc = CODE_BASE + 64#64 := by rw [hg7_pc', hg6_pc]; rfl
          have hg7_code : g7.code = loadWords CODE_BASE candidateWords := by rw [hg7_code', hg6_code]
          have hg7_mem : g7.mem = g0.mem := by rw [hg7_mem', hg6_mem', hg5_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem']
          have hget_src : bal.getD src.toNat 0#64 = bal[src.toNat]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hg7_x29 : g7.getReg .x29 = bal.getD src.toNat 0#64 := by
            rw [hg7_reg]; simp only [↓reduceIte, hg6_x28, add_zero_imm]
            rw [hg6_mem', hg5_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem', hg0_in src.toNat (by omega), ← hget_src]
          have hg7_x15 : g7.getReg .x15 = amt := by
            simp only [hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
            rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x15]
          have hg16_raw := step_BLTU g7 .x29 .x15 56#13 (by rw [hg7_code, hg7_pc]; exact hcode16) (by decide) (fun _ => by rw [hg7_pc]; rfl)
          cases hbal_ok : BitVec.ult (bal.getD src.toNat 0#64) amt with
          | false =>
            rw [hg7_x29, hg7_x15, hbal_ok] at hg16_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg16_raw
            obtain ⟨g8, hg16, hg8_pc', hg8_code', hg8_mem', hg8_cost, hg8_reg⟩ := mk_step_pc hg16_raw
            have hg8_pc : g8.pc = CODE_BASE + 68#64 := by rw [hg8_pc', hg7_pc]; rfl
            have hg8_code : g8.code = loadWords CODE_BASE candidateWords := by rw [hg8_code', hg7_code]
            obtain ⟨g9, hg17, hg9_pc', hg9_code', hg9_mem', hg9_cost, hg9_reg⟩ :=
              mk_step_reg (by decide) (step_SLLI g8 .x6 .x14 3#6 (by rw [hg8_code, hg8_pc]; exact hcode17))
            have hg9_pc : g9.pc = CODE_BASE + 72#64 := by rw [hg9_pc', hg8_pc]; rfl
            have hg9_code : g9.code = loadWords CODE_BASE candidateWords := by rw [hg9_code', hg8_code]
            have hg9_x6 : g9.getReg .x6 = BitVec.ofNat 64 (8 * dst.toNat) := by
              rw [hg9_reg]; simp only [↓reduceIte]
              simp only [hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
              rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x14]
              exact sll3_word_lt dst (by unfold MAX_ARRAY_LEN; omega)
            obtain ⟨g10, hg18, hg10_pc', hg10_code', hg10_mem', hg10_cost, hg10_reg⟩ :=
              mk_step_reg (by decide) (step_ADD g9 .x28 .x10 .x6 (by rw [hg9_code, hg9_pc]; exact hcode18))
            have hg10_pc : g10.pc = CODE_BASE + 76#64 := by rw [hg10_pc', hg9_pc]; rfl
            have hg10_code : g10.code = loadWords CODE_BASE candidateWords := by rw [hg10_code', hg9_code]
            have hg10_x28 : g10.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * dst.toNat) := by
              rw [hg10_reg]; simp only [↓reduceIte, hg9_x6]
              simp only [hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
              rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x10]
            have hv_dst : isValidAlignedAddr (g10.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hg10_x28, add_zero_imm]; exact inBase_valid_dword dst.toNat (by unfold MAX_ARRAY_LEN; omega)
            obtain ⟨g11, hg19, hg11_pc', hg11_code', hg11_mem', hg11_cost, hg11_reg⟩ :=
              mk_step_reg (by decide) (step_LD g10 .x30 .x28 0#12 (by rw [hg10_code, hg10_pc]; exact hcode19) hv_dst)
            have hg11_pc : g11.pc = CODE_BASE + 80#64 := by rw [hg11_pc', hg10_pc]; rfl
            have hg11_code : g11.code = loadWords CODE_BASE candidateWords := by rw [hg11_code', hg10_code]
            have hget_dst : bal.getD dst.toNat 0#64 = bal[dst.toNat]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hg11_x30 : g11.getReg .x30 = bal.getD dst.toNat 0#64 := by
              rw [hg11_reg]; simp only [↓reduceIte, hg10_x28, add_zero_imm]
              rw [hg10_mem', hg9_mem', hg8_mem', hg7_mem, hg0_in dst.toNat (by omega), ← hget_dst]
            obtain ⟨g12, hg20, hg12_pc', hg12_code', hg12_mem', hg12_cost, hg12_reg⟩ :=
              mk_step_reg (by decide) (step_ADD g11 .x31 .x30 .x15 (by rw [hg11_code, hg11_pc]; exact hcode20))
            have hg12_pc : g12.pc = CODE_BASE + 84#64 := by rw [hg12_pc', hg11_pc]; rfl
            have hg12_code : g12.code = loadWords CODE_BASE candidateWords := by rw [hg12_code', hg11_code]
            have hg12_mem : g12.mem = g0.mem := by rw [hg12_mem', hg11_mem', hg10_mem', hg9_mem', hg8_mem', hg7_mem]
            have hg12_x30 : g12.getReg .x30 = bal.getD dst.toNat 0#64 := by rw [hg12_reg]; simp [hg11_x30]
            have hg12_x31 : g12.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by
              rw [hg12_reg]; simp only [↓reduceIte, hg11_x30]
              simp [hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_x15]
            have hg21_raw := step_BLTU g12 .x31 .x30 36#13 (by rw [hg12_code, hg12_pc]; exact hcode21) (by decide) (fun _ => by rw [hg12_pc]; rfl)
            cases hovf : BitVec.ult (bal.getD dst.toNat 0#64 + amt) (bal.getD dst.toNat 0#64) with
            | false =>
              rw [hg12_x31, hg12_x30, hovf] at hg21_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg21_raw
              obtain ⟨c0, hg21, hc0_pc', hc0_code', hc0_mem', hc0_cost, hc0_reg⟩ := mk_step_pc hg21_raw
              have hc0_pc : c0.pc = CODE_BASE + 88#64 := by rw [hc0_pc', hg12_pc]; rfl
              have hc0_code : c0.code = loadWords CODE_BASE candidateWords := by rw [hc0_code', hg12_code]
              obtain ⟨c1, hc22, hc1_pc', hc1_code', hc1_mem', hc1_cost, hc1_reg⟩ :=
                mk_step_reg (by decide) (step_SUB c0 .x29 .x29 .x15 (by rw [hc0_code, hc0_pc]; exact hcode22))
              have hc1_pc : c1.pc = CODE_BASE + 92#64 := by rw [hc1_pc', hc0_pc]; rfl
              have hc1_code : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_code', hc0_code]
              have hc1_x29 : c1.getReg .x29 = bal.getD src.toNat 0#64 - amt := by
                rw [hc1_reg]; simp only [↓reduceIte]
                have h0_x29 : c0.getReg .x29 = bal.getD src.toNat 0#64 := by
                  simp [hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_x29]
                have h0_x15 : c0.getReg .x15 = amt := by
                  simp [hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_x15]
                rw [h0_x29, h0_x15]
              obtain ⟨c2, hc23, hc2_pc', hc2_code', hc2_mem', hc2_cost, hc2_reg⟩ :=
                mk_step_reg (by decide) (step_ADD c1 .x28 .x16 .x5 (by rw [hc1_code, hc1_pc]; exact hcode23))
              have hc2_pc : c2.pc = CODE_BASE + 96#64 := by rw [hc2_pc', hc1_pc]; rfl
              have hc2_code : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_code', hc1_code]
              have hc2_x28 : c2.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * src.toNat) := by
                rw [hc2_reg]; simp only [↓reduceIte]
                have h1_x16 : c1.getReg .x16 = OUT_BASE := by
                  simp only [hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
                  rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x16]
                have h1_x5 : c1.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by
                  simp [hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_x5]
                rw [h1_x16, h1_x5]
              have hv_osrc : isValidAlignedAddr (c2.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hc2_x28, add_zero_imm]; exact outBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)
              obtain ⟨c3, hc24, hc3_pc', hc3_code', hc3_mem', hc3_cost, hc3_reg⟩ :=
                mk_step_mem (step_SD c2 .x28 .x29 0#12 (by rw [hc2_code, hc2_pc]; exact hcode24) hv_osrc)
              have hc3_pc : c3.pc = CODE_BASE + 100#64 := by rw [hc3_pc', hc2_pc]; rfl
              have hc3_code : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_code', hc2_code]
              have hc3_mem : c3.mem = writeDword g0.mem (OUT_BASE + BitVec.ofNat 64 (8 * src.toNat)) (bal.getD src.toNat 0#64 - amt) := by
                rw [hc3_mem', hc2_mem', hc1_mem', hc0_mem', hg12_mem, hc2_x28, add_zero_imm, hc2_reg]; simp [hc1_x29]
              obtain ⟨c4, hc25, hc4_pc', hc4_code', hc4_mem', hc4_cost, hc4_reg⟩ :=
                mk_step_reg (by decide) (step_ADD c3 .x28 .x16 .x6 (by rw [hc3_code, hc3_pc]; exact hcode25))
              have hc4_pc : c4.pc = CODE_BASE + 104#64 := by rw [hc4_pc', hc3_pc]; rfl
              have hc4_code : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_code', hc3_code]
              have hc4_x28 : c4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * dst.toNat) := by
                rw [hc4_reg]; simp only [↓reduceIte]
                have h3_x16 : c3.getReg .x16 = OUT_BASE := by
                  simp only [hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
                  rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x16]
                have h3_x6 : c3.getReg .x6 = BitVec.ofNat 64 (8 * dst.toNat) := by
                  simp [hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_x6]
                rw [h3_x16, h3_x6]
              have hv_odst : isValidAlignedAddr (c4.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hc4_x28, add_zero_imm]; exact outBase_valid_dword dst.toNat (by unfold MAX_ARRAY_LEN; omega)
              obtain ⟨c5, hc26, hc5_pc', hc5_code', hc5_mem', hc5_cost, hc5_reg⟩ :=
                mk_step_mem (step_SD c4 .x28 .x31 0#12 (by rw [hc4_code, hc4_pc]; exact hcode26) hv_odst)
              have hc5_pc : c5.pc = CODE_BASE + 108#64 := by rw [hc5_pc', hc4_pc]; rfl
              have hc5_code : c5.code = loadWords CODE_BASE candidateWords := by rw [hc5_code', hc4_code]
              have hc5_mem : c5.mem = writeDword (writeDword g0.mem (OUT_BASE + BitVec.ofNat 64 (8 * src.toNat)) (bal.getD src.toNat 0#64 - amt)) (OUT_BASE + BitVec.ofNat 64 (8 * dst.toNat)) (bal.getD dst.toNat 0#64 + amt) := by
                rw [hc5_mem', hc4_mem', hc3_mem, hc4_x28, add_zero_imm]
                have hx31 : c4.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by
                  simp [hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_x31]
                rw [hx31]
              obtain ⟨c6, hc27, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c5 .x10 .x0 0#12 (by rw [hc5_code, hc5_pc]; exact hcode27))
              have hc6_pc : c6.pc = CODE_BASE + 112#64 := by rw [hc6_pc', hc5_pc]; rfl
              have hc6_code : c6.code = loadWords CODE_BASE candidateWords := by rw [hc6_code', hc5_code]
              obtain ⟨c7, hc28, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c6 .x11 .x0 0#12 (by rw [hc6_code, hc6_pc]; exact hcode28))
              have hc7_pc : c7.pc = CODE_BASE + 116#64 := by rw [hc7_pc', hc6_pc]; rfl
              have hc7_x1 : c7.getReg .x1 = HALT_ADDR := by
                simp only [hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
                rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1]
              have hc29_raw := step_JALR c7 .x0 .x1 0#12 (by rw [hc7_code', hc6_code, hc7_pc]; exact hcode29) (by rw [hc7_x1]; rfl)
              simp only [MachineState.setReg_x0] at hc29_raw
              obtain ⟨c8, hc29, hc8_pc', _, hc8_mem', hc8_cost, hc8_reg⟩ := mk_step_pc hc29_raw
              have hrun_guards : stepN 13 g0 = some c0 := by
                rw [stepN_cons 12 g0 g1 hg9, stepN_cons 11 g1 g2 hg10, stepN_cons 10 g2 g3 hg11,
                    stepN_cons 9 g3 g4 hg12, stepN_cons 8 g4 g5 hg13, stepN_cons 7 g5 g6 hg14,
                    stepN_cons 6 g6 g7 hg15, stepN_cons 5 g7 g8 hg16, stepN_cons 4 g8 g9 hg17,
                    stepN_cons 3 g9 g10 hg18, stepN_cons 2 g10 g11 hg19, stepN_cons 1 g11 g12 hg20,
                    stepN_cons 0 g12 c0 hg21, stepN_zero]
              have hrun_commit : stepN 8 c0 = some c8 := by
                rw [stepN_cons 7 c0 c1 hc22, stepN_cons 6 c1 c2 hc23, stepN_cons 5 c2 c3 hc24,
                    stepN_cons 4 c3 c4 hc25, stepN_cons 3 c4 c5 hc26, stepN_cons 2 c5 c6 hc27,
                    stepN_cons 1 c6 c7 hc28, stepN_cons 0 c7 c8 hc29, stepN_zero]
              refine ⟨((4 + st_c) + 13) + 8, c8, stepN_trans (stepN_trans hrun_g0 hrun_guards) hrun_commit,
                by rw [hc8_pc', hc7_x1]; rfl, ?_, ?_⟩
              · rw [hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost, hc0_cost, hg12_cost, hg11_cost, hg10_cost, hg9_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
                obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
              · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
                left
                refine ⟨⟨hsrc, hdst, hne_sd, (ult_false_iff_ule _ _).mp hbal_ok, (ult_add_false_iff _ _).mp hovf⟩,
                  by simp only [hc8_reg, hc7_reg, hc6_reg, reduceCtorEq, ↓reduceIte]; rfl, by simp only [hc8_reg, hc7_reg, ↓reduceIte]; rfl, ?_⟩
                apply List.ext_getElem
                · simp [readOutWords_length, machineStateLen, hlen]
                · intro j hj1 hj2
                  have hj_lt : j < {accounts} := by simp [readOutWords_length, machineStateLen] at hj1; exact hj1
                  simp only [machineStateLen]; rw [readOutWords_getElem c8.mem {accounts} j hj_lt, hc8_mem', hc7_mem', hc6_mem', hc5_mem]
                  by_cases hjd : j = dst.toNat
                  · subst hjd; rw [readDword_writeDword_same, List.getElem_set_self]
                  · rw [write_out_preserves_out_ne _ dst.toNat j _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega) (Ne.symm hjd)]
                    rw [List.getElem_set_ne (Ne.symm hjd)]
                    by_cases hjs : j = src.toNat
                    · subst hjs; rw [readDword_writeDword_same, List.getElem_set_self]
                    · rw [write_out_preserves_out_ne _ src.toNat j _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega) (Ne.symm hjs)]
                      rw [List.getElem_set_ne (Ne.symm hjs)]
                      exact hg0_out j (by omega)
            | true =>
              rw [hg12_x31, hg12_x30, hovf] at hg21_raw; simp only [↓reduceIte] at hg21_raw
              obtain ⟨r0, hg21, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg21_raw
              have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
                hrej r0 (by rw [hr0_code', hg12_code]) (by rw [hr0_pc', hg12_pc]; rfl)
                  (by simp only [hr0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                  (fun j hj => by rw [hr0_mem', hg12_mem]; exact hg0_out j hj)
              have hrun_13 : stepN 13 g0 = some r0 := by
                rw [stepN_cons 12 g0 g1 hg9, stepN_cons 11 g1 g2 hg10, stepN_cons 10 g2 g3 hg11,
                    stepN_cons 9 g3 g4 hg12, stepN_cons 8 g4 g5 hg13, stepN_cons 7 g5 g6 hg14,
                    stepN_cons 6 g6 g7 hg15, stepN_cons 5 g7 g8 hg16, stepN_cons 4 g8 g9 hg17,
                    stepN_cons 3 g9 g10 hg18, stepN_cons 2 g10 g11 hg19, stepN_cons 1 g11 g12 hg20,
                    stepN_cons 0 g12 r0 hg21, stepN_zero]
              refine ⟨((4 + st_c) + 13) + 3, s_fin, stepN_trans (stepN_trans hrun_g0 hrun_13) hrun_rej, hfin_pc, ?_, ?_⟩
              · rw [hfin_cost, hr0_cost, hg12_cost, hg11_cost, hg10_cost, hg9_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
                obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
              · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
                right
                refine ⟨fun hg => ?_, hfin_x10, hfin_x11, hfin_out⟩
                have hf := (ult_add_false_iff (bal.getD dst.toNat 0#64) amt).mpr hg.2.2.2.2
                rw [hovf] at hf; exact Bool.noConfusion hf
          | true =>
            rw [hg7_x29, hg7_x15, hbal_ok] at hg16_raw; simp only [↓reduceIte] at hg16_raw
            obtain ⟨r0, hg16, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg16_raw
            have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
              hrej r0 (by rw [hr0_code', hg7_code]) (by rw [hr0_pc', hg7_pc]; rfl)
                (by simp only [hr0_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                (fun j hj => by rw [hr0_mem', hg7_mem]; exact hg0_out j hj)
            have hrun_8 : stepN 8 g0 = some r0 := by
              rw [stepN_cons 7 g0 g1 hg9, stepN_cons 6 g1 g2 hg10, stepN_cons 5 g2 g3 hg11,
                  stepN_cons 4 g3 g4 hg12, stepN_cons 3 g4 g5 hg13, stepN_cons 2 g5 g6 hg14,
                  stepN_cons 1 g6 g7 hg15, stepN_cons 0 g7 r0 hg16, stepN_zero]
            refine ⟨((4 + st_c) + 8) + 3, s_fin, stepN_trans (stepN_trans hrun_g0 hrun_8) hrun_rej, hfin_pc, ?_, ?_⟩
            · rw [hfin_cost, hr0_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
              obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
            · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
              right
              refine ⟨fun hg => ?_, hfin_x10, hfin_x11, hfin_out⟩
              have hf := (ult_false_iff_ule (bal.getD src.toNat 0#64) amt).mpr hg.2.2.2.1
              rw [hbal_ok] at hf; exact Bool.noConfusion hf
        · have heq_sd' : src = dst := Classical.byContradiction hne_sd
          have heq_sd : (g3.getReg .x13 == g3.getReg .x14) = true := by
            rw [hg3_reg, hg3_reg, hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x13, hg0_x14, heq_sd']; simp
          rw [heq_sd] at hg12_raw; simp only [↓reduceIte] at hg12_raw
          obtain ⟨r0, hg12, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg12_raw
          have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
            hrej r0 (by rw [hr0_code', hg3_code]) (by rw [hr0_pc', hg3_pc]; rfl)
              (by rw [hr0_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
              (fun j hj => by rw [hr0_mem', hg3_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
          refine ⟨((4 + st_c) + 4) + 3, s_fin,
            stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 3 g0 g1 hg9, stepN_cons 2 g1 g2 hg10, stepN_cons 1 g2 g3 hg11, stepN_cons 0 g3 r0 hg12, stepN_zero])) hrun_rej,
            hfin_pc, ?_, ?_⟩
          · rw [hfin_cost, hr0_cost, hg3_cost, hg2_cost, hg1_cost]
            obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
            right; exact ⟨fun hg => hg.2.2.1 heq_sd', hfin_x10, hfin_x11, hfin_out⟩
      · rw [hult_dst, decide_eq_false hdst] at hg11_raw; simp only [Bool.not_false, ↓reduceIte] at hg11_raw
        obtain ⟨r0, hg11, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg11_raw
        have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
          hrej r0 (by rw [hr0_code', hg2_code]) (by rw [hr0_pc', hg2_pc]; rfl)
            (by rw [hr0_reg, hg2_reg, hg1_reg, hg0_x1])
            (fun j hj => by rw [hr0_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
        refine ⟨((4 + st_c) + 3) + 3, s_fin,
          stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 2 g0 g1 hg9, stepN_cons 1 g1 g2 hg10, stepN_cons 0 g2 r0 hg11, stepN_zero])) hrun_rej,
          hfin_pc, ?_, ?_⟩
        · rw [hfin_cost, hr0_cost, hg2_cost, hg1_cost]
          obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
        · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
          right; exact ⟨fun hg => hdst hg.2.1, hfin_x10, hfin_x11, hfin_out⟩
    · rw [hult_src, decide_eq_false hsrc] at hg10_raw; simp only [Bool.not_false, ↓reduceIte] at hg10_raw
      obtain ⟨r0, hg10, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg10_raw
      have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
        hrej r0 (by rw [hr0_code', hg1_code]) (by rw [hr0_pc', hg1_pc]; rfl)
          (by rw [hr0_reg, hg1_reg, hg0_x1])
          (fun j hj => by rw [hr0_mem', hg1_mem']; exact hg0_out j hj)
      refine ⟨((4 + st_c) + 2) + 3, s_fin,
        stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 1 g0 g1 hg9, stepN_cons 0 g1 r0 hg10, stepN_zero])) hrun_rej,
        hfin_pc, ?_, ?_⟩
      · rw [hfin_cost, hr0_cost, hg1_cost]
        obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
      · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
        right; exact ⟨fun hg => hsrc hg.1, hfin_x10, hfin_x11, hfin_out⟩
  · have hne0 : (g0.getReg .x12 != g0.getReg .x0) = true := by rw [hg0_x12]; simp [bne_iff_ne, hcmd0]
    rw [hne0] at hg9_raw; simp only [↓reduceIte] at hg9_raw
    obtain ⟨r0, hg9, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg9_raw
    have ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_out, hfin_cost⟩ :=
      hrej r0 (by rw [hr0_code', hg0_code]) (by rw [hr0_pc', hg0_pc]; rfl)
        (by rw [hr0_reg, hg0_x1])
        (fun j hj => by rw [hr0_mem']; exact hg0_out j hj)
    refine ⟨((4 + st_c) + 1) + 3, s_fin,
      stepN_trans (stepN_trans hrun_g0 (by rw [stepN_one]; exact hg9)) hrun_rej,
      hfin_pc, ?_, ?_⟩
    · rw [hfin_cost, hr0_cost]
      obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
    · simp only [denoteMachineValid, denoteLedgerStep, hcmd0, ↓reduceIte]
      exact ⟨hfin_x10, hfin_x11, hfin_out⟩
{machine_budget_and_nonvacuous(spec)}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Compiler dispatch & CLI
# ---------------------------------------------------------------------------

def compile_spec(spec: ParsedSpec, opt: str, stdlib: Optional[str]) -> Tuple[List[int], LinearCost, str]:
    fam = spec.task_family
    if fam in ("argmin", "argmax"):
        if opt == "naive":
            return compile_extremum_naive(spec)
        if stdlib and (spec.task_param in ("smallest", "any")):
            return compile_extremum_fast_stdlib(spec, stdlib)
        return compile_extremum_fast_standalone(spec)
    elif fam == "contains":
        return compile_contains(spec)
    elif fam == "firstIndex":
        return compile_first_index(spec)
    elif fam == "countPred":
        return compile_count_pred(spec)
    elif fam == "sumMod64":
        return compile_sum_mod64(spec)
    elif fam == "seats":
        return compile_seats(spec)
    elif fam == "ledger":
        return compile_ledger(spec)
    raise RuntimeError(f"unsupported task family: {fam}")


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Wrela Stage-1 untrusted RV64IM compiler & Lean 4 proof generator"
    )
    parser.add_argument("spec_path", help="Path to input .wrela specification file")
    parser.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    parser.add_argument("--opt", choices=["naive", "fast"], default="fast", help="Optimization profile (default: fast)")
    parser.add_argument("--stdlib", default=None, help="Optional Lean stdlib module name (e.g. WrelaRv64Lib)")
    args = parser.parse_args(argv)

    root = find_repo_root()
    spec_path = Path(args.spec_path)
    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)

    spec = load_spec(spec_path, root)
    words, cost, sol_lean = compile_spec(spec, args.opt, args.stdlib)

    bin_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
    (out_dir / "prog.bin").write_bytes(bin_bytes)
    (out_dir / "cost.txt").write_text(cost.to_csv() + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(sol_lean, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
