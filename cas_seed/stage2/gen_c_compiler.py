#!/usr/bin/env python3
"""Stage-2 self-hosted verified 8-family RV64IM compiler generator (`C.bin` + `Solution.lean`).

Generates a compact (944-instruction <= MAX_CODE_WORDS=1020), O(1)-time, parametric RV64IM
compiler `C.bin` under the unified v2 Machine ABI (`x10 = IN_BASE`, `x11 = payload_len`,
`x16 = OUT_BASE`) together with its sorry-free, axiom-free Lean 4 proof of hardened
`WrelaCore.Constitution.CompilerSound` (universal over ALL Zkr hardware entropy tapes via
`CodeNoSeed` + `stepN_independent_of_entropy`, plus >= 2 distinct spec profiles!).

Supported parametric pure `procgen.rs` specification families (ALL 8 pure families):
  1. `SumMod64`        (wire len 28 -> 9-instr RV64IM,  4n+5)
  2. `CountPred(op)`   (wire len 32 -> 10-instr RV64IM, 5n+5, all 6 CmpOps)
  3. `Argmin(tie)`     (wire len 36 -> 15-instr RV64IM, 6n+3, all 3 TiePolicies)
  4. `Argmax(tie)`     (wire len 36 -> 15-instr RV64IM, 6n+3, all 3 TiePolicies)
  5. `Contains(op)`    (wire len 41 -> 10-instr RV64IM, 4n+4, all 6 CmpOps)
  6. `DotProduct`      (wire len 42 -> 13-instr RV64IM, 7n+6, multi-array equal-len require)
  7. `FirstIndex(op)`  (wire len 65 -> 10-instr RV64IM, 4n+6, all 6 CmpOps)
  8. `BinarySearch`    (wire len 76 -> 17-instr RV64IM, 10*log2(n)+14, sorted require)

Usage:
  cas_seed/stage2/gen_c_compiler.py --out <dir> [--self-test]
"""

from __future__ import annotations

import argparse
import struct
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import stage2_common as sc  # noqa: E402


CONST_REG: Dict[int, int] = {0: 0, 1: 20, 2: 21, 3: 22, 4: 23, 5: 19, 6: 26, 7: 24, 8: 25}

# Tight constant CostBound for C.bin across all 8 families and all rejection paths
# (max observed across all paths: alu=80, mem=105, branch=86, mulDiv=1 -> 272 steps).
COMPILER_COST: Tuple[int, int, int, int] = (96, 112, 96, 1)


@dataclass
class CheckRec:
    pc: int
    idx: int
    val: int
    kind: str  # "reg" (2 instrs) or "xori" (3 instrs)


@dataclass
class EmitRec:
    pc: int
    slot: int
    kind: str  # "solo", "pair_or", "pair_xor", "var_hi", "var_lo"
    packed: int = 0
    lo_val: int = 0
    hi_val: int = 0


@dataclass
class BuildMeta:
    checks: Dict[str, List[CheckRec]] = field(default_factory=dict)
    emits: Dict[str, List[EmitRec]] = field(default_factory=dict)


def build_compiler() -> Tuple[sc.Assembler, List[sc.AsmInstr], BuildMeta]:
    a = sc.Assembler()
    meta = BuildMeta()

    def check_word(group: str, idx: int, val: int) -> None:
        pc = a.pc()
        a.emit("LD", 6, 10, idx * 8)
        if val in CONST_REG:
            a.emit("BNE", 6, CONST_REG[val], target="err")
            meta.checks.setdefault(group, []).append(CheckRec(pc=pc, idx=idx, val=val, kind="reg"))
        else:
            a.emit("XORI", 6, 6, val)
            a.emit("BNE", 6, 0, target="err")
            meta.checks.setdefault(group, []).append(CheckRec(pc=pc, idx=idx, val=val, kind="xori"))

    def check_fixed_list(group: str, wire_sample: List[int], skip_indices: set[int]) -> None:
        for i, v in enumerate(wire_sample):
            if i not in skip_indices:
                check_word(group, i, v)

    def emit_solo(group: str, slot: int, w: int) -> None:
        assert w < 0x80000000
        pc = a.pc()
        h, l = sc.split_u32_lui_addi(w)
        a.emit("LUI", 5, h)
        a.emit("ADDI", 5, 5, l)
        a.emit("SD", 16, 5, slot * 8)
        meta.emits.setdefault(group, []).append(EmitRec(pc=pc, slot=slot, kind="solo", packed=w))

    def emit_pair(group: str, slot: int, lo_w: int, hi_w: int) -> None:
        pc = a.pc()
        packed = sc.pack_u32_pair(lo_w, hi_w)
        if lo_w < 0x80000000:
            h0, l0 = sc.split_u32_lui_addi(lo_w)
            h1, l1 = sc.split_u32_lui_addi(hi_w)
            a.emit("LUI", 5, h0)
            a.emit("ADDI", 5, 5, l0)
            a.emit("LUI", 6, h1)
            a.emit("ADDI", 6, 6, l1)
            a.emit("SLLI", 6, 6, 32)
            a.emit("OR", 5, 5, 6)
            a.emit("SD", 16, 5, slot * 8)
            meta.emits.setdefault(group, []).append(EmitRec(pc=pc, slot=slot, kind="pair_or", packed=packed))
        else:
            h0, l0 = sc.split_u32_lui_addi(lo_w)
            h1, l1 = sc.split_u32_lui_addi(hi_w ^ 0xFFFFFFFF)
            a.emit("LUI", 5, h0)
            a.emit("ADDI", 5, 5, l0)
            a.emit("LUI", 6, h1)
            a.emit("ADDI", 6, 6, l1)
            a.emit("SLLI", 6, 6, 32)
            a.emit("XOR", 5, 5, 6)
            a.emit("SD", 16, 5, slot * 8)
            meta.emits.setdefault(group, []).append(EmitRec(pc=pc, slot=slot, kind="pair_xor", packed=packed))

    def emit_pair_var_hi(group: str, slot: int, lo_w: int) -> None:
        assert lo_w < 0x80000000
        pc = a.pc()
        h0, l0 = sc.split_u32_lui_addi(lo_w)
        a.emit("LUI", 5, h0)
        a.emit("ADDI", 5, 5, l0)
        a.emit("SLLI", 6, 18, 32)
        a.emit("OR", 5, 5, 6)
        a.emit("SD", 16, 5, slot * 8)
        meta.emits.setdefault(group, []).append(EmitRec(pc=pc, slot=slot, kind="var_hi", lo_val=lo_w))

    def emit_pair_var_lo(group: str, slot: int, hi_w: int) -> None:
        pc = a.pc()
        h1, l1 = sc.split_u32_lui_addi(hi_w)
        a.emit("LUI", 6, h1)
        a.emit("ADDI", 6, 6, l1)
        a.emit("SLLI", 6, 6, 32)
        a.emit("OR", 5, 18, 6)
        a.emit("SD", 16, 5, slot * 8)
        meta.emits.setdefault(group, []).append(EmitRec(pc=pc, slot=slot, kind="var_lo", hi_val=hi_w))

    # 1. Entry: preload constant registers x20=1, x21=2, x22=3, x23=4, x19=5, x26=6, x24=7, x25=8
    a.label("entry")
    for val in (1, 2, 3, 4, 5, 6, 7, 8):
        a.emit("ADDI", CONST_REG[val], 0, val)

    # Check w[0] == 0 and payload.length >= 28
    check_word("entry_w0", 0, 0)
    a.emit("ADDI", 5, 0, 28)
    a.emit("BLTU", 11, 5, target="err")

    # Shared tail check: x27 = x10 + (x11 << 3); tie=w[len-6]<=2, 1<=linDen=w[len-4]<=65536
    a.label("tail_check")
    a.emit("SLLI", 27, 11, 3)
    a.emit("ADD", 27, 10, 27)
    a.emit("LD", 8, 27, -48)     # tie
    a.emit("BLTU", 21, 8, target="err")
    a.emit("LD", 28, 27, -40)    # linNum
    a.emit("LD", 29, 27, -32)    # linDen
    a.emit("LD", 30, 27, -8)     # constVal
    a.emit("BEQ", 29, 0, target="err")
    a.emit("LUI", 5, 16)         # 65536
    a.emit("BLTU", 5, 29, target="err")

    # Dispatch DotProduct (len == 42)
    a.emit("ADDI", 5, 0, 42)
    a.emit("BEQ", 11, 5, target="fam_dot")

    # 2. Shared single-array header: w[1]==1, w[5]==1, w[6]==0, 1<=w[2]<=w[3]<=1024
    a.label("single_array_header")
    check_word("sa_hdr", 1, 1)
    check_word("sa_hdr", 5, 1)
    check_word("sa_hdr", 6, 0)
    a.label("sa_bounds")
    a.emit("LD", 5, 10, 16)      # minLen = w[2]
    a.emit("LD", 6, 10, 24)      # maxLen = w[3]
    a.emit("BEQ", 5, 0, target="err")
    a.emit("BLTU", 6, 5, target="err")
    a.emit("ADDI", 7, 0, 1024)
    a.emit("BLTU", 7, 6, target="err")

    # Dispatch BinarySearch (len == 76)
    a.emit("ADDI", 5, 0, 76)
    a.emit("BEQ", 11, 5, target="fam_bsearch")

    # 3. Shared single-array linear header: w[7]==0 + dispatch {28, 32, 36, 41, 65}
    a.label("single_lin_header")
    check_word("sl_hdr", 7, 0)
    a.label("sl_dispatch")
    a.emit("ADDI", 5, 0, 28)
    a.emit("BEQ", 11, 5, target="fam_sum_count")
    a.emit("ADDI", 5, 0, 32)
    a.emit("BEQ", 11, 5, target="fam_sum_count")
    a.emit("ADDI", 5, 0, 36)
    a.emit("BEQ", 11, 5, target="fam_ext_contains")
    a.emit("ADDI", 5, 0, 41)
    a.emit("BEQ", 11, 5, target="fam_ext_contains")
    a.emit("ADDI", 5, 0, 65)
    a.emit("BNE", 11, 5, target="err")

    # 4. FirstIndex (len 65)
    a.label("fam_first")
    sample_first = sc.wire_first(1, 10, 0, 0, (1, 1, 0, 0, 1))
    check_fixed_list("first", sample_first, {0, 1, 2, 3, 5, 6, 7, 19, 32, 52, 59, 60, 61, 62, 63, 64})
    a.label("first_tail")
    a.emit("MUL", 5, 23, 29)     # 4 * linDen <= linNum
    a.emit("BLTU", 28, 5, target="err")
    a.emit("BLTU", 30, 26, target="err")  # 6 <= constVal
    a.emit("LD", 5, 10, 19 * 8)  # op
    a.emit("BLTU", 19, 5, target="err")
    a.emit("BLTU", 5, 21, target="first_neg_lo")
    a.emit("SUB", 7, 24, 5)
    a.emit("JAL", 0, target="first_neg_chk")
    a.label("first_neg_lo")
    a.emit("XORI", 7, 5, 1)
    a.label("first_neg_chk")
    a.emit("LD", 6, 10, 32 * 8)
    a.emit("BNE", 6, 7, target="err")
    a.emit("LD", 6, 10, 52 * 8)
    a.emit("BNE", 6, 7, target="err")
    a.emit("JAL", 0, target="select_cmp_base")

    # 5. Shared Sum / Count prefix (len 28 or 32)
    a.label("fam_sum_count")
    sc_shared = {8: 1, 9: 2, 10: 0, 11: 4, 12: 0, 14: 0, 15: 0, 16: 2, 17: 0}
    for idx, val in sc_shared.items():
        check_word("sum_count", idx, val)
    a.label("sum_count_branch")
    a.emit("ADDI", 5, 0, 32)
    a.emit("BEQ", 11, 5, target="fam_count")

    # 5a. Sum (len 28)
    a.label("fam_sum")
    sample_sum = sc.wire_sum(1, 10, 0, (1, 1, 0, 0, 1))
    check_fixed_list("sum", sample_sum, {0, 1, 2, 3, 5, 6, 7, 22, 23, 24, 25, 26, 27} | set(sc_shared.keys()))
    a.label("sum_budget")
    a.emit("MUL", 5, 23, 29)
    a.emit("BLTU", 28, 5, target="err")
    a.emit("BLTU", 30, 19, target="err")
    a.label("emit_sum")
    ws_sum = sc.TARGET_SUM_WORDS
    emit_solo("sum", 25, ws_sum[8])
    emit_pair("sum", 24, ws_sum[6], ws_sum[7])
    emit_pair("sum", 23, ws_sum[4], ws_sum[5])
    a.label("emit_sum_args")
    a.emit("ADDI", 31, 0, 9)
    a.emit("ADDI", 13, 0, 1)
    a.emit("JAL", 0, target="emit_sum_count_head")

    # 5b. Count (len 32)
    a.label("fam_count")
    sample_count = sc.wire_count(1, 10, 0, 0, (1, 1, 0, 0, 1))
    check_fixed_list("count", sample_count, {0, 1, 2, 3, 5, 6, 7, 19, 26, 27, 28, 29, 30, 31} | set(sc_shared.keys()))
    a.label("count_tail")
    a.emit("MUL", 5, 19, 29)
    a.emit("BLTU", 28, 5, target="err")
    a.emit("BLTU", 30, 19, target="err")
    a.emit("LD", 5, 10, 19 * 8)
    a.emit("BLTU", 19, 5, target="err")
    a.emit("JAL", 0, target="select_cmp_base")

    # 6. Shared Extremum / Contains prefix (len 36 or 41)
    a.label("fam_ext_contains")
    ec_shared = {8: 2, 9: 2, 11: 4, 12: 0}
    for idx, val in ec_shared.items():
        check_word("ext_contains", idx, val)
    a.label("ext_contains_branch")
    a.emit("ADDI", 5, 0, 41)
    a.emit("BEQ", 11, 5, target="fam_contains")

    # 6a. Extremum (len 36)
    a.label("fam_ext")
    sample_ext = sc.wire_extremum(False, 1, 10, 0, (1, 1, 0, 0, 1))
    check_fixed_list("ext", sample_ext, {0, 1, 2, 3, 5, 6, 7, 24, 28, 30, 31, 32, 33, 34, 35} | set(ec_shared.keys()))
    a.label("ext_budget")
    a.emit("MUL", 5, 26, 29)
    a.emit("BLTU", 28, 5, target="err")
    a.emit("BLTU", 30, 22, target="err")
    a.label("ext_select")
    a.emit("LD", 5, 10, 24 * 8)
    a.emit("LD", 6, 10, 28 * 8)
    a.emit("BNE", 5, 23, target="ext_try_max")
    a.emit("BNE", 6, 24, target="err")
    a.emit("BEQ", 8, 21, target="ext_min_large")
    h, l = sc.split_u32_lui_addi(sc.TARGET_EXT_W7[(False, False)])
    a.emit("LUI", 18, h); a.emit("ADDI", 18, 18, l); a.emit("JAL", 0, target="emit_ext")
    a.label("ext_min_large")
    h, l = sc.split_u32_lui_addi(sc.TARGET_EXT_W7[(False, True)])
    a.emit("LUI", 18, h); a.emit("ADDI", 18, 18, l); a.emit("JAL", 0, target="emit_ext")
    a.label("ext_try_max")
    a.emit("BNE", 5, 24, target="err")
    a.emit("BNE", 6, 23, target="err")
    a.emit("BEQ", 8, 21, target="ext_max_large")
    h, l = sc.split_u32_lui_addi(sc.TARGET_EXT_W7[(True, False)])
    a.emit("LUI", 18, h); a.emit("ADDI", 18, 18, l); a.emit("JAL", 0, target="emit_ext")
    a.label("ext_max_large")
    h, l = sc.split_u32_lui_addi(sc.TARGET_EXT_W7[(True, True)])
    a.emit("LUI", 18, h); a.emit("ADDI", 18, 18, l)
    a.label("emit_ext")
    tf = sc.TARGET_EXT_FIXED
    emit_solo("ext", 28, tf[14])
    emit_pair("ext", 27, tf[12], tf[13])
    emit_pair("ext", 26, tf[10], tf[11])
    emit_pair("ext", 25, tf[8], tf[9])
    emit_pair_var_hi("ext", 24, tf[6])
    emit_pair("ext", 23, tf[4], tf[5])
    emit_pair("ext", 22, tf[2], tf[3])
    emit_pair("ext", 21, tf[0], tf[1])
    a.label("emit_ext_args")
    a.emit("ADDI", 31, 0, 15)
    a.emit("ADDI", 11, 0, 29)
    a.emit("ADDI", 5, 0, 3)
    a.emit("ADDI", 7, 0, 3)
    a.emit("ADDI", 13, 0, 2)
    a.emit("ADDI", 15, 0, 0)
    a.emit("JAL", 0, target="emit_single_lin_cost_ret")

    # 6b. Contains (len 41)
    a.label("fam_contains")
    sample_cont = sc.wire_contains(1, 10, 0, 0, (1, 1, 0, 0, 1))
    check_fixed_list("contains", sample_cont, {0, 1, 2, 3, 5, 6, 7, 28, 35, 36, 37, 38, 39, 40} | set(ec_shared.keys()))
    a.label("contains_tail")
    a.emit("MUL", 5, 23, 29)
    a.emit("BLTU", 28, 5, target="err")
    a.emit("BLTU", 30, 23, target="err")
    a.emit("LD", 5, 10, 28 * 8)
    a.emit("BLTU", 19, 5, target="err")
    # Fall through into select_cmp_base!

    # 7. Shared 6-way cmp_branch_word(op, 0, False) selector into x18
    a.label("select_cmp_base")
    a.emit("BEQ", 5, 0, target="cmp_op0")
    a.emit("BEQ", 5, 20, target="cmp_op1")
    a.emit("BEQ", 5, 21, target="cmp_op2")
    a.emit("BEQ", 5, 22, target="cmp_op3")
    a.emit("BEQ", 5, 23, target="cmp_op4")
    h, l = sc.split_u32_lui_addi(sc.cmp_branch_word(5, 0, False))
    a.emit("LUI", 18, h); a.emit("ADDI", 18, 18, l); a.emit("JAL", 0, target="cmp_dispatch")
    for op in range(5):
        a.label(f"cmp_op{op}")
        h, l = sc.split_u32_lui_addi(sc.cmp_branch_word(op, 0, False))
        a.emit("LUI", 18, h); a.emit("ADDI", 18, 18, l)
        if op < 4:
            a.emit("JAL", 0, target="cmp_dispatch")

    a.label("cmp_dispatch")
    a.emit("ADDI", 5, 0, 32)
    a.emit("BEQ", 11, 5, target="emit_count")
    a.emit("ADDI", 5, 0, 41)
    a.emit("BEQ", 11, 5, target="emit_contains")

    # 7a. Emit FirstIndex (fallthrough, len 65)
    a.label("emit_first")
    a.emit("ADDI", 5, 0, 0x600)
    a.emit("OR", 18, 18, 5)
    a.label("emit_first_body")
    ws_first = sc.target_first_words(0)
    emit_pair("first", 25, ws_first[8], ws_first[9])
    emit_pair("first", 24, ws_first[6], ws_first[7])
    emit_pair_var_lo("first", 23, ws_first[5])
    emit_pair("first", 22, ws_first[2], ws_first[3])
    emit_pair("first", 21, ws_first[0], ws_first[1])
    a.label("emit_first_args")
    a.emit("ADDI", 31, 0, 10)
    a.emit("ADDI", 11, 0, 26)
    a.emit("ADDI", 5, 0, 1)
    a.emit("ADDI", 7, 0, 5)
    a.emit("ADDI", 13, 0, 2)
    a.emit("ADDI", 15, 0, 1)
    a.emit("JAL", 0, target="emit_single_lin_cost_ret")

    # 7b. Emit Contains (len 41)
    a.label("emit_contains")
    a.emit("ADDI", 5, 0, 0x280)
    a.emit("SLLI", 5, 5, 2)
    a.emit("OR", 18, 18, 5)
    a.label("emit_contains_body")
    ws_cont = sc.target_contains_words(0)
    emit_pair("contains", 25, ws_cont[8], ws_cont[9])
    emit_pair("contains", 24, ws_cont[6], ws_cont[7])
    emit_pair("contains", 23, ws_cont[4], ws_cont[5])
    emit_pair_var_hi("contains", 22, ws_cont[2])
    emit_pair("contains", 21, ws_cont[0], ws_cont[1])
    a.label("emit_contains_args")
    a.emit("ADDI", 31, 0, 10)
    a.emit("ADDI", 11, 0, 26)
    a.emit("ADDI", 5, 0, 1)
    a.emit("ADDI", 7, 0, 3)
    a.emit("ADDI", 13, 0, 2)
    a.emit("ADDI", 15, 0, 1)
    a.emit("JAL", 0, target="emit_single_lin_cost_ret")

    # 7c. Emit Count (len 32) -> falls into emit_sum_count_head
    a.label("emit_count")
    a.emit("LUI", 5, 1)
    a.emit("ADDI", 5, 5, 0x400)
    a.emit("XOR", 18, 18, 5)
    a.label("emit_count_body")
    ws_cnt = sc.target_count_words(0)
    emit_pair("count", 25, ws_cnt[8], ws_cnt[9])
    emit_pair("count", 24, ws_cnt[6], ws_cnt[7])
    emit_pair_var_lo("count", 23, ws_cnt[5])
    a.label("emit_count_args")
    a.emit("ADDI", 31, 0, 10)
    a.emit("ADDI", 13, 0, 2)

    a.label("emit_sum_count_head")
    emit_pair("sc_head", 22, ws_sum[2], ws_sum[3])
    emit_pair("sc_head", 21, ws_sum[0], ws_sum[1])
    a.label("emit_sc_head_args")
    a.emit("ADDI", 11, 0, 26)
    a.emit("ADDI", 5, 0, 2)
    a.emit("ADDI", 7, 0, 4)
    a.emit("ADDI", 15, 0, 1)
    a.emit("JAL", 0, target="emit_single_lin_cost_ret")

    # 8. DotProduct (len 42)
    a.label("fam_dot")
    sample_dot = sc.wire_dot(1, 10, 1, 10, 0, (1, 1, 0, 0, 1))
    check_fixed_list("dot", sample_dot, {0, 2, 3, 4, 5, 36, 37, 38, 39, 40, 41})
    a.label("dot_bounds")
    a.emit("LD", 5, 10, 16)
    a.emit("LD", 6, 10, 24)
    a.emit("LD", 7, 10, 32)
    a.emit("LD", 9, 10, 40)
    a.emit("BEQ", 5, 0, target="err")
    a.emit("BEQ", 7, 0, target="err")
    a.emit("BLTU", 6, 5, target="err")
    a.emit("BLTU", 9, 7, target="err")
    a.emit("ADDI", 12, 0, 1024)
    a.emit("BLTU", 12, 6, target="err")
    a.emit("BLTU", 12, 9, target="err")
    a.emit("ADD", 13, 6, 9)
    a.emit("BLTU", 12, 13, target="err")
    a.emit("BLTU", 9, 5, target="err")
    a.emit("BLTU", 6, 7, target="err")
    a.label("dot_budget")
    a.emit("MUL", 5, 24, 29)
    a.emit("BLTU", 28, 5, target="err")
    a.emit("BLTU", 30, 26, target="err")
    a.label("emit_dot")
    ws_dot = sc.TARGET_DOT_WORDS
    emit_solo("dot", 27, ws_dot[12])
    emit_pair("dot", 26, ws_dot[10], ws_dot[11])
    emit_pair("dot", 25, ws_dot[8], ws_dot[9])
    emit_pair("dot", 24, ws_dot[6], ws_dot[7])
    emit_pair("dot", 23, ws_dot[4], ws_dot[5])
    emit_pair("dot", 22, ws_dot[2], ws_dot[3])
    emit_pair("dot", 21, ws_dot[0], ws_dot[1])
    a.label("emit_dot_args")
    a.emit("ADDI", 31, 0, 13)
    a.emit("ADDI", 11, 0, 28)
    a.emit("ADDI", 5, 0, 3)
    a.emit("ADDI", 7, 0, 5)
    a.emit("ADDI", 8, 0, 2)
    a.emit("ADDI", 13, 0, 1)
    a.emit("ADDI", 15, 0, 1)
    a.emit("ADDI", 17, 0, 1)
    a.emit("JAL", 0, target="emit_lin_cost_ret")

    # 9. BinarySearch (len 76)
    a.label("fam_bsearch")
    sample_bs = sc.wire_bsearch(1, 10, (0, 1, 10, 0, 14))
    check_fixed_list("bsearch", sample_bs, {0, 1, 2, 3, 5, 6, 70, 71, 72, 73, 74, 75})
    a.label("bsearch_budget")
    a.emit("BNE", 8, 0, target="err")
    a.emit("LD", 5, 27, -24)
    a.emit("ADDI", 6, 0, 10)
    a.emit("BLTU", 5, 6, target="err")
    a.emit("ADDI", 6, 0, 14)
    a.emit("BLTU", 30, 6, target="err")
    a.label("emit_bsearch")
    ws_bs = sc.TARGET_BSEARCH_WORDS
    emit_solo("bsearch", 29, ws_bs[16])
    emit_pair("bsearch", 28, ws_bs[14], ws_bs[15])
    emit_pair("bsearch", 27, ws_bs[12], ws_bs[13])
    emit_pair("bsearch", 26, ws_bs[10], ws_bs[11])
    emit_pair("bsearch", 25, ws_bs[8], ws_bs[9])
    emit_pair("bsearch", 24, ws_bs[6], ws_bs[7])
    emit_pair("bsearch", 23, ws_bs[4], ws_bs[5])
    emit_pair("bsearch", 22, ws_bs[2], ws_bs[3])
    emit_pair("bsearch", 21, ws_bs[0], ws_bs[1])
    a.label("emit_bsearch_args")
    a.emit("ADDI", 31, 0, 17)
    a.emit("ADDI", 11, 0, 30)
    a.emit("ADDI", 5, 0, 0)
    a.emit("ADDI", 6, 0, 5)
    a.emit("ADDI", 7, 0, 8)
    a.emit("ADDI", 8, 0, 0)
    a.emit("ADDI", 9, 0, 1)
    a.emit("ADDI", 12, 0, 1)
    a.emit("ADDI", 13, 0, 0)
    a.emit("ADDI", 14, 0, 4)
    a.emit("ADDI", 15, 0, 5)
    a.emit("ADDI", 17, 0, 0)
    a.emit("JAL", 0, target="emit_cost_ret")

    # 10. Shared Tails
    a.label("emit_single_lin_cost_ret")
    a.emit("ADDI", 8, 0, 1)
    a.emit("ADDI", 17, 0, 0)

    a.label("emit_lin_cost_ret")
    a.emit("ADDI", 6, 0, 0)
    a.emit("ADDI", 9, 0, 0)
    a.emit("ADDI", 12, 0, 0)
    a.emit("ADDI", 14, 0, 0)

    a.label("emit_cost_ret")
    a.emit("SD", 16, 31, 20 * 8)
    cost_regs = [
        5, 20, 6, 0, 7,
        8, 20, 9, 0, 12,
        13, 20, 14, 0, 15,
        17, 20, 0, 0, 0,
    ]
    for slot in range(19, -1, -1):
        a.emit("SD", 16, cost_regs[slot], slot * 8)
    a.emit("ADDI", 10, 0, 0)
    a.emit("JALR", 0, 1, 0)

    a.label("err")
    a.emit("ADDI", 10, 0, 1)
    a.emit("JALR", 0, 1, 0)

    return a, a.resolve(), meta


# ---------------------------------------------------------------------------
# Lean 4 Proof Emission Helpers
# ---------------------------------------------------------------------------

def emit_compiler_combinators(asm: sc.Assembler) -> str:
    pe = asm.labels["err"]
    p_cr = asm.labels["emit_cost_ret"]
    p_lcr = asm.labels["emit_lin_cost_ret"]
    p_slcr = asm.labels["emit_single_lin_cost_ret"]
    p_sch = asm.labels["emit_sum_count_head"]
    p_sca = asm.labels["emit_sc_head_args"]
    p_scb = asm.labels["select_cmp_base"]
    p_cd = asm.labels["cmp_dispatch"]

    # CostBound SD chain inside exec_emit_cost_ret (slots 20 down to 0)
    cost_slot_args = [
        (5, "c5"), (20, "1#64"), (6, "c6"), (0, "0#64"), (7, "c7"),
        (8, "c8"), (20, "1#64"), (9, "c9"), (0, "0#64"), (12, "c12"),
        (13, "c13"), (20, "1#64"), (14, "c14"), (0, "0#64"), (15, "c15"),
        (17, "c17"), (20, "1#64"), (0, "0#64"), (0, "0#64"), (0, "0#64"),
    ]
    cost_sd_lines = []
    # Slot 20: x31
    cost_sd_lines.append(
        f"  have hcs0 := exec_tail_sd (reg := .x31) (val := c31) (slot := 20) hinit (by simp [MAX_ARRAY_LEN]; omega) rfl hc{p_cr} rfl h31"
    )
    for k, slot in enumerate(range(19, -1, -1)):
        reg_n, val_s = cost_slot_args[slot]
        prev = f"hcs{k}"
        if reg_n == 0:
            hreg = "(by exact s0.getReg_x0)"
        elif reg_n == 20:
            hreg = "hx20"
        else:
            hreg = f"h{reg_n}"
        cost_sd_lines.append(
            f"  have hcs{k + 1} := exec_tail_sd (reg := .x{reg_n}) (val := {val_s}) (slot := {slot}) {prev} (by simp [MAX_ARRAY_LEN]; omega) rfl hc{p_cr + 1 + k} rfl {hreg}"
        )
    p_cr_ret = p_cr + 21

    # Helper for select_cmp_base
    op_pcs = [asm.labels[f"cmp_op{i}"] for i in range(5)]

    return f"""
/-! ## Compiler Core Environment, Check Combinators, and Shared Tail Emitters -/

private theorem costVec_ext {{a b : CostVec}}
    (h1 : a.alu = b.alu) (h2 : a.mem = b.mem) (h3 : a.branch = b.branch) (h4 : a.mulDiv = b.mulDiv) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

private theorem costVec_le_add_sum {{a b c d e : CostVec}}
    (h1 : a.le (b + c)) (h2 : d.le (a + e)) : d.le (b + (c + e)) :=
  CostVec.le_trans h2 (by rw [← CostVec.add_assoc]; exact CostVec.add_le_add h1 (CostVec.le_refl e))

private theorem decodeSpecWire_of_prefix {{ws : List Word}} {{spec : WrelaSpec}}
    (h : decodeSpecWirePrefix ws = some (spec, [])) : decodeSpecWire ws = some spec := by
  unfold decodeSpecWire; rw [h]

private theorem cmpWord_cmpOfWord {{w : Word}} (h : w.toNat ≤ 5) : cmpWord (cmpOfWord w) = w := by
  rcases cmp_of_le5 h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cmpBranch_count_alg (op : CmpOp) :
    (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false)) ^^^ (immU64 1#20 + BitVec.signExtend 64 0x400#12)) =
      BitVec.zeroExtend 64 (encode (cmpBranchInstr op 8#13 true)) := by
  cases op <;> rfl

private theorem cmpBranch_contains_alg (op : CmpOp) :
    (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false)) ||| ((0#64 + BitVec.signExtend 64 0x280#12) <<< 2)) =
      BitVec.zeroExtend 64 (encode (cmpBranchInstr op 20#13 false)) := by
  cases op <;> rfl

private theorem cmpBranch_first_alg (op : CmpOp) :
    (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false)) ||| (0#64 + BitVec.signExtend 64 0x600#12)) =
      BitVec.zeroExtend 64 (encode (cmpBranchInstr op 12#13 false)) := by
  cases op <;> rfl

private theorem ptr_sub_const (n k : Nat) (imm : BitVec 12)
    (himm : (BitVec.signExtend 64 imm).toNat = 2 ^ 64 - 8 * k)
    (hk : k ≤ n) (hn : n ≤ MAX_ARRAY_LEN) (hk0 : 1 ≤ k) :
    (IN_BASE + BitVec.ofNat 64 (8 * n)) + BitVec.signExtend 64 imm =
      IN_BASE + BitVec.ofNat 64 (8 * (n - k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ptr_toNat n hn, himm, ptr_toNat (n - k) (by omega)]
  have hib : IN_BASE.toNat = 0x40000000 := rfl
  have hma : MAX_ARRAY_LEN = 1024 := rfl
  have hsum : IN_BASE.toNat + 8 * n + (2 ^ 64 - 8 * k) = 2 ^ 64 + (IN_BASE.toNat + 8 * (n - k)) := by omega
  rw [hsum, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private theorem drop_step {{xs : List Word}} {{k : Nat}} {{v : Word}} {{tail : List Word}}
    (hk : k < xs.length) (hv : xs[k]'hk = v) (ht : xs.drop (k + 1) = tail) :
    xs.drop k = v :: tail := by
  rw [List.drop_eq_getElem_cons hk, hv, ht]

private theorem list_eq_of_drop0 {{xs ys : List Word}} (h : xs.drop 0 = ys) : xs = ys := by
  simpa using h

private def CoreEnv (payload : List Word) (s : MachineState) : Prop :=
  s.code = loadWords CODE_BASE compilerWords ∧
  s.mem = initMemWords IN_BASE payload ∧
  s.getReg .x1 = HALT_ADDR ∧
  s.getReg .x10 = IN_BASE ∧
  s.getReg .x11 = BitVec.ofNat 64 payload.length ∧
  s.getReg .x16 = OUT_BASE ∧
  s.getReg .x20 = 1#64 ∧ s.getReg .x21 = 2#64 ∧ s.getReg .x22 = 3#64 ∧
  s.getReg .x23 = 4#64 ∧ s.getReg .x19 = 5#64 ∧ s.getReg .x26 = 6#64 ∧
  s.getReg .x24 = 7#64 ∧ s.getReg .x25 = 8#64

private theorem coreEnv_of_pres {{payload : List Word}} {{s s' : MachineState}}
    (hc : CoreEnv payload s)
    (hcd : s'.code = s.code) (hm : s'.mem = s.mem)
    (hpres : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
      r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x17 → r ≠ .x18 →
      r ≠ .x27 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) :
    CoreEnv payload s' := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨hcd.trans h1, hm.trans h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact (hpres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans ‹_›

private def TailEnv (payload : List Word) (hlen : 28 ≤ payload.length) (s : MachineState) : Prop :=
  CoreEnv payload s ∧
  s.getReg .x27 = IN_BASE + BitVec.ofNat 64 (8 * payload.length) ∧
  s.getReg .x8 = payload[payload.length - 6]'(by omega) ∧
  s.getReg .x28 = payload[payload.length - 5]'(by omega) ∧
  s.getReg .x29 = payload[payload.length - 4]'(by omega) ∧
  s.getReg .x30 = payload[payload.length - 1]'(by omega) ∧
  payload[0]'(by omega) = 0#64 ∧
  (payload[payload.length - 6]'(by omega)).toNat ≤ 2 ∧
  1 ≤ (payload[payload.length - 4]'(by omega)).toNat ∧
  (payload[payload.length - 4]'(by omega)).toNat ≤ 65536

private theorem tailEnv_of_x6_pres {{payload : List Word}} {{hlen : 28 ≤ payload.length}} {{s s' : MachineState}}
    (ht : TailEnv payload hlen s)
    (hcd : s'.code = s.code) (hm : s'.mem = s.mem)
    (hpres : ∀ r, r ≠ .x6 → s'.getReg r = s.getReg r) :
    TailEnv payload hlen s' := by
  rcases ht with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
  refine ⟨coreEnv_of_pres hc hcd hm (fun r _ h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres r h6),
    (hpres .x27 (by decide)).trans hx27, (hpres .x8 (by decide)).trans hx8,
    (hpres .x28 (by decide)).trans hx28, (hpres .x29 (by decide)).trans hx29,
    (hpres .x30 (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩

private inductive ErrDone (s : MachineState) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }}))

private theorem exec_err (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE compilerWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pe}))
    (hx1 : s.getReg .x1 = HALT_ADDR) : ErrDone s := by
  rcases mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hc{pe})) with
    ⟨s1, hs1, h1p, h1c, _, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pe + 1}) := by rw [h1p, hpc]; rfl
  have hx1' : s1.getReg .x1 = HALT_ADDR := (reg_ne h1r .x1 (by decide)).trans hx1
  have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [h1c.trans hsc, h1p']; exact hc{pe + 1}) (by rw [hx1']; rfl)
  rw [MachineState.setReg_x0] at hs2r
  rcases mk_step_pc hs2r with ⟨s2, hs2, h2p, _, _, h2co, h2r⟩
  exact ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    by rw [h2p, hx1']; rfl, (h2r .x10).trans ((reg_eq h1r).trans (by rfl)),
    by rw [h2co, h1co, CostVec.add_assoc]; exact CostVec.le_refl _⟩

private inductive CheckRes (payload : List Word) (s0 : MachineState) (pcEnd : Nat)
    (aluB memB brB : Nat) (P : Prop) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := aluB + 1, mem := memB, branch := brB + 1, mulDiv := 0 }}))
      (hfail : ¬ P)
  | ok (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcEnd))
      (hcore : CoreEnv payload s')
      (hpres : ∀ r, r ≠ .x6 → s'.getReg r = s0.getReg r)
      (hcost : s'.cost.le (s0.cost + {{ alu := aluB, mem := memB, branch := brB, mulDiv := 0 }}))
      (hP : P)

private theorem check_init {{payload : List Word}} {{s0 : MachineState}} {{pc0 : Nat}}
    (hcore : CoreEnv payload s0)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * pc0)) :
    CheckRes payload s0 pc0 0 0 0 True :=
  .ok 0 s0 (stepN_zero s0) hpc hcore (fun _ _ => rfl) (CostVec.le_add_right s0.cost _) trivial

private theorem check_step_reg {{payload : List Word}} {{s0 : MachineState}}
    {{pcOff idx aluB memB brB : Nat}} {{rExp : Reg}} {{expVal : Word}} {{off : BitVec 13}} {{P : Prop}}
    (hst : CheckRes payload s0 pcOff aluB memB brB P)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hrExp : ∀ s, CoreEnv payload s → s.getReg rExp = expVal) (hne6 : rExp ≠ .x6)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.LD .x6 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) =
      some (encode (.BNE .x6 rExp off)))
    (heven : off.toNat % 2 = 0)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) + BitVec.signExtend 64 off = CODE_BASE + BitVec.ofNat 64 (4 * {pe})) :
    CheckRes payload s0 (pcOff + 2) aluB (memB + 1) (brB + 1) (P ∧ payload[idx]'hidx = expVal) := by
  rcases hst with ⟨st, se, hre, hpe, hx10e, hcoe, hfail⟩ | ⟨st, s, hr, hpc, hcore, hpres, hco, hP⟩
  · exact .err st se hre hpe hx10e
      (CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_succ _, Nat.le_refl _⟩))
      (fun h => hfail h.1)
  · have haddr : s.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = IN_BASE + BitVec.ofNat 64 (8 * idx) := by
      rw [hcore.2.2.2.1, himm]
    rcases mk_step_reg (by decide)
      (step_LD s .x6 .x10 (BitVec.ofNat 12 (8 * idx)) (by rw [hcore.1, hpc]; exact hc0)
        (by rw [haddr]; exact inBase_valid_dword idx (Nat.lt_of_lt_of_le hidx hmax))) with
      ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
    have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
    have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcore.1
    have hx6 : s1.getReg .x6 = payload[idx]'hidx :=
      (reg_eq h1r).trans (by rw [hcore.2.1, haddr]; exact readDword_initPureMem payload idx hidx hmax)
    have hrexp : s1.getReg rExp = expVal := (reg_ne h1r rExp hne6).trans (hrExp s hcore)
    rcases mk_step_pc
      (step_BNE s1 .x6 rExp off (by rw [h1c', h1p']; exact hc1) heven (fun _ => by rw [h1p', htgt]; rfl)) with
      ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
    have hrun2 : stepN (st + 2) s0 = some s2 :=
      stepN_trans hr (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero])
    have hco2 : s2.cost.le (s0.cost + {{ alu := aluB, mem := memB + 1, branch := brB + 1, mulDiv := 0 }}) := by
      rw [h2co, h1co]
      obtain ⟨ha, hm, hb, hd⟩ := hco
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    cases hne : (s1.getReg .x6 != s1.getReg rExp) with
    | true =>
      have hx1_2 : s2.getReg .x1 = HALT_ADDR := (h2r .x1).trans ((reg_ne h1r .x1 (by decide)).trans hcore.2.2.1)
      rcases exec_err s2 (h2c.trans h1c') (by rw [h2p, hne, h1p', htgt]; rfl) hx1_2 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err ((st + 2) + ste) se (stepN_trans hrun2 hre) hpe hx10e
        (costVec_le_add_le hco2 hcoe ⟨by simp only [CostVec.add_alu]; omega, by simp only [CostVec.add_mem]; omega, by simp only [CostVec.add_branch]; omega, by simp only [CostVec.add_mulDiv]; omega⟩)
        (fun h => by rw [hx6, hrexp, h.2, bne_self_eq_false] at hne; exact Bool.noConfusion hne)
    | false =>
      have heq : payload[idx]'hidx = expVal := by rw [hx6, hrexp] at hne; simpa [bne] using hne
      have hpres2 : ∀ r, r ≠ .x6 → s2.getReg r = s0.getReg r :=
        fun r hr6 => (h2r r).trans ((reg_ne h1r r hr6).trans (hpres r hr6))
      exact .ok (st + 2) s2 hrun2 (by rw [h2p, hne, h1p', hp2]; rfl)
        (coreEnv_of_pres hcore (h2c.trans h1c) (h2m.trans h1m) (fun r _ h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (h2r r).trans (reg_ne h1r r h6)))
        hpres2 hco2 ⟨hP, heq⟩

private theorem check_step_xori {{payload : List Word}} {{s0 : MachineState}}
    {{pcOff idx aluB memB brB : Nat}} {{imm : BitVec 12}} {{expVal : Word}} {{off : BitVec 13}} {{P : Prop}}
    (hst : CheckRes payload s0 pcOff aluB memB brB P)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx))
    (hval : BitVec.signExtend 64 imm = expVal)
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.LD .x6 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) =
      some (encode (.XORI .x6 .x6 imm)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) =
      some (encode (.BNE .x6 .x0 off)))
    (heven : off.toNat % 2 = 0)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) + BitVec.signExtend 64 off = CODE_BASE + BitVec.ofNat 64 (4 * {pe})) :
    CheckRes payload s0 (pcOff + 3) (aluB + 1) (memB + 1) (brB + 1) (P ∧ payload[idx]'hidx = expVal) := by
  rcases hst with ⟨st, se, hre, hpe, hx10e, hcoe, hfail⟩ | ⟨st, s, hr, hpc, hcore, hpres, hco, hP⟩
  · exact .err st se hre hpe hx10e
      (CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_refl _⟩))
      (fun h => hfail h.1)
  · have haddr : s.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = IN_BASE + BitVec.ofNat 64 (8 * idx) := by
      rw [hcore.2.2.2.1, himm]
    rcases mk_step_reg (by decide)
      (step_LD s .x6 .x10 (BitVec.ofNat 12 (8 * idx)) (by rw [hcore.1, hpc]; exact hc0)
        (by rw [haddr]; exact inBase_valid_dword idx (Nat.lt_of_lt_of_le hidx hmax))) with
      ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
    have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
    have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcore.1
    have hx6_1 : s1.getReg .x6 = payload[idx]'hidx :=
      (reg_eq h1r).trans (by rw [hcore.2.1, haddr]; exact readDword_initPureMem payload idx hidx hmax)
    rcases mk_step_reg (by decide) (step_XORI s1 .x6 .x6 imm (by rw [h1c', h1p']; exact hc1)) with
      ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
    have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
    have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
    have hx6_2 : s2.getReg .x6 = (payload[idx]'hidx) ^^^ expVal :=
      (reg_eq h2r).trans (by rw [hx6_1, hval])
    rcases mk_step_pc
      (step_BNE s2 .x6 .x0 off (by rw [h2c', h2p']; exact hc2) heven (fun _ => by rw [h2p', htgt]; rfl)) with
      ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
    have hrun3 : stepN (st + 3) s0 = some s3 :=
      stepN_trans hr (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero])
    have hco3 : s3.cost.le (s0.cost + {{ alu := aluB + 1, mem := memB + 1, branch := brB + 1, mulDiv := 0 }}) := by
      rw [h3co, h2co, h1co]; obtain ⟨ha, hm, hb, hd⟩ := hco
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    cases hne : (s2.getReg .x6 != s2.getReg .x0) with
    | true =>
      have hx1_3 : s3.getReg .x1 = HALT_ADDR :=
        (h3r .x1).trans ((reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hcore.2.2.1))
      rcases exec_err s3 (h3c.trans h2c') (by rw [h3p, hne, h2p', htgt]; rfl) hx1_3 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err ((st + 3) + ste) se (stepN_trans hrun3 hre) hpe hx10e
        (costVec_le_add_le hco3 hcoe ⟨by simp only [CostVec.add_alu]; omega, by simp only [CostVec.add_mem]; omega, by simp only [CostVec.add_branch]; omega, by simp only [CostVec.add_mulDiv]; omega⟩)
        (fun h => by rw [hx6_2, MachineState.getReg_x0, h.2, BitVec.xor_self] at hne; exact Bool.noConfusion hne)
    | false =>
      have heq : payload[idx]'hidx = expVal := by
        rw [hx6_2, MachineState.getReg_x0] at hne
        have hz : ((payload[idx]'hidx) ^^^ expVal) = 0#64 := by simpa [bne] using hne
        exact xor_eq_zero_iff.mp hz
      have hpres3 : ∀ r, r ≠ .x6 → s3.getReg r = s0.getReg r :=
        fun r hr6 => (h3r r).trans ((reg_ne h2r r hr6).trans ((reg_ne h1r r hr6).trans (hpres r hr6)))
      exact .ok (st + 3) s3 hrun3 (by rw [h3p, hne, h2p', hp3]; rfl)
        (coreEnv_of_pres hcore (h3c.trans (h2c.trans h1c)) (h3m.trans (h2m.trans h1m))
          (fun r _ h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (h3r r).trans ((reg_ne h2r r h6).trans (reg_ne h1r r h6))))
        hpres3 hco3 ⟨hP, heq⟩

private inductive BudgetLinRes (payload : List Word) (hlen : 28 ≤ payload.length)
    (s0 : MachineState) (pcEnd : Nat) (reqLin reqCon : Nat) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 1, mem := 0, branch := 3, mulDiv := 1 }}))
      (hfail : ¬ (reqLin * (payload[payload.length - 4]'(by omega)).toNat ≤ (payload[payload.length - 5]'(by omega)).toNat ∧
                  reqCon ≤ (payload[payload.length - 1]'(by omega)).toNat))
  | ok (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcEnd))
      (htail : TailEnv payload hlen s')
      (hcost : s'.cost = s0.cost + {{ alu := 0, mem := 0, branch := 2, mulDiv := 1 }})
      (hlin : reqLin * (payload[payload.length - 4]'(by omega)).toNat ≤ (payload[payload.length - 5]'(by omega)).toNat)
      (hcon : reqCon ≤ (payload[payload.length - 1]'(by omega)).toNat)

private theorem exec_budget_lin {{payload : List Word}} {{hlen : 28 ≤ payload.length}}
    {{s0 : MachineState}} {{pcOff reqLin reqCon : Nat}} {{rLin rCon : Reg}} {{off1 off2 : BitVec 13}}
    (htail : TailEnv payload hlen s0)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
    (hrLin : s0.getReg rLin = BitVec.ofNat 64 reqLin) (hrCon : s0.getReg rCon = BitVec.ofNat 64 reqCon)
    (hreqL : reqLin ≤ 16) (hreqC : reqCon ≤ 16) (hne5 : rCon ≠ .x5)
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.MUL .x5 rLin .x29)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) =
      some (encode (.BLTU .x28 .x5 off1)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) =
      some (encode (.BLTU .x30 rCon off2)))
    (he1 : off1.toNat % 2 = 0) (he2 : off2.toNat % 2 = 0)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (ht1 : (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) + BitVec.signExtend 64 off1 = CODE_BASE + BitVec.ofNat 64 (4 * {pe}))
    (ht2 : (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) + BitVec.signExtend 64 off2 = CODE_BASE + BitVec.ofNat 64 (4 * {pe})) :
    BudgetLinRes payload hlen s0 (pcOff + 3) reqLin reqCon := by
  have hcore := htail.1
  have hx28 := htail.2.2.2.1
  have hx29 := htail.2.2.2.2.1
  have hx30 := htail.2.2.2.2.2.1
  have hdhi := htail.2.2.2.2.2.2.2.2.2
  rcases mk_step_reg (by decide) (step_MUL s0 .x5 rLin .x29 (by rw [hcore.1, hpc]; exact hc0)) with
    ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcore.1
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 reqLin * payload[payload.length - 4]'(by omega) :=
    (reg_eq h1r).trans (by rw [hrLin, hx29])
  have hx28_1 : s1.getReg .x28 = payload[payload.length - 5]'(by omega) := (reg_ne h1r .x28 (by decide)).trans hx28
  have hmul_to : (BitVec.ofNat 64 reqLin * payload[payload.length - 4]'(by omega)).toNat =
      reqLin * (payload[payload.length - 4]'(by omega)).toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : reqLin < 2 ^ 64)]
    have hmul_le : reqLin * (payload[payload.length - 4]'(by omega)).toNat ≤ 16 * 65536 := Nat.mul_le_mul hreqL hdhi
    exact Nat.mod_eq_of_lt (by omega)
  rcases mk_step_pc
    (step_BLTU s1 .x28 .x5 off1 (by rw [h1c', h1p']; exact hc1) he1 (fun _ => by rw [h1p', ht1]; rfl)) with
    ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  cases hlt1 : BitVec.ult (s1.getReg .x28) (s1.getReg .x5) with
  | true =>
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := (h2r .x1).trans ((reg_ne h1r .x1 (by decide)).trans hcore.2.2.1)
    rcases exec_err s2 (h2c.trans h1c') (by rw [h2p, hlt1, h1p', ht1]; rfl) hx1_2 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
    exact .err (2 + ste) se (stepN_trans (by rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]) hre) hpe hx10e
      (by rw [h2co, h1co] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
      (fun h => by rw [hx28_1, hx5_1] at hlt1; have := of_decide_eq_true hlt1; rw [hmul_to] at this; omega)
  | false =>
    have hlin : reqLin * (payload[payload.length - 4]'(by omega)).toNat ≤ (payload[payload.length - 5]'(by omega)).toNat := by
      rw [hx28_1, hx5_1] at hlt1; have := Nat.le_of_not_lt (of_decide_eq_false hlt1); rw [hmul_to] at this; exact this
    have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, hlt1, h1p', hp2]; rfl
    have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
    have hx30_2 : s2.getReg .x30 = payload[payload.length - 1]'(by omega) := (h2r .x30).trans ((reg_ne h1r .x30 (by decide)).trans hx30)
    have hrC_2 : s2.getReg rCon = BitVec.ofNat 64 reqCon := (h2r rCon).trans ((reg_ne h1r rCon hne5).trans hrCon)
    rcases mk_step_pc
      (step_BLTU s2 .x30 rCon off2 (by rw [h2c', h2p']; exact hc2) he2 (fun _ => by rw [h2p', ht2]; rfl)) with
      ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
    have hrun3 : stepN 3 s0 = some s3 :=
      by rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
    cases hlt2 : BitVec.ult (s2.getReg .x30) (s2.getReg rCon) with
    | true =>
      have hx1_3 : s3.getReg .x1 = HALT_ADDR := (h3r .x1).trans ((h2r .x1).trans ((reg_ne h1r .x1 (by decide)).trans hcore.2.2.1))
      rcases exec_err s3 (h3c.trans h2c') (by rw [h3p, hlt2, h2p', ht2]; rfl) hx1_3 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err (3 + ste) se (stepN_trans hrun3 hre) hpe hx10e
        (by rw [h3co, h2co, h1co] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
        (fun h => by
          rw [hx30_2, hrC_2] at hlt2
          have := of_decide_eq_true hlt2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega)
    | false =>
      have hcon : reqCon ≤ (payload[payload.length - 1]'(by omega)).toNat := by
        rw [hx30_2, hrC_2] at hlt2
        have := Nat.le_of_not_lt (of_decide_eq_false hlt2)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hpres3 : ∀ r, r ≠ .x5 → s3.getReg r = s0.getReg r :=
        fun r hr5 => (h3r r).trans ((h2r r).trans (reg_ne h1r r hr5))
      have htail3 : TailEnv payload hlen s3 := by
        rcases htail with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
        refine ⟨coreEnv_of_pres hc (h3c.trans (h2c.trans h1c)) (h3m.trans (h2m.trans h1m))
          (fun r h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres3 r h5),
          (hpres3 .x27 (by decide)).trans hx27, (hpres3 .x8 (by decide)).trans hx8,
          (hpres3 .x28 (by decide)).trans hx28, (hpres3 .x29 (by decide)).trans hx29,
          (hpres3 .x30 (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩
      exact .ok 3 s3 hrun3 (by rw [h3p, hlt2, h2p', hp3]; rfl) htail3
        (by rw [h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc]; rfl) hlin hcon

/-! ### Target-Word Emit Combinators and Shared CostBound Tail -/

private inductive EmitState (s0 : MachineState) (w18 : Word)
    (pcOff slot aluC memC : Nat) (ws : List Word) : Prop where
  | mk (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
      (hcode : s.code = loadWords CODE_BASE compilerWords)
      (hx1 : s.getReg .x1 = HALT_ADDR)
      (hx16 : s.getReg .x16 = OUT_BASE)
      (hx18 : s.getReg .x18 = w18)
      (hx20 : s.getReg .x20 = 1#64)
      (hpres : ∀ r, r ≠ .x5 → r ≠ .x6 → s.getReg r = s0.getReg r)
      (hcost : s.cost = s0.cost + {{ alu := aluC, mem := memC, branch := 0, mulDiv := 0 }})
      (hout : OutMatches s.mem slot ws)

private theorem emit_init (s0 : MachineState) (w18 : Word) (pcOff slot : Nat)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx18 : s0.getReg .x18 = w18) (hx20 : s0.getReg .x20 = 1#64) :
    EmitState s0 w18 pcOff slot 0 0 [] :=
  ⟨0, s0, stepN_zero s0, hpc, hcode, hx1, hx16, hx18, hx20, fun _ _ _ => rfl,
   (CostVec.add_zero s0.cost).symm, outMatches_nil s0.mem slot⟩

private theorem exec_emit_solo {{s0 : MachineState}} {{w18 val : Word}}
    {{pcOff slot aluC memC : Nat}} {{ws : List Word}} {{h0 : BitVec 20}} {{l0 : BitVec 12}}
    (hst : EmitState s0 w18 pcOff (slot + 1) aluC memC ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hval : immU64 h0 + BitVec.signExtend 64 l0 = val)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) :
    EmitState s0 w18 (pcOff + 3) slot (aluC + 2) (memC + 1) (val :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hx20, hpres, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  have hx16_2 : s2.getReg .x16 = OUT_BASE := (reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)
  have hx5_2 : s2.getReg .x5 = val := (reg_eq h2r).trans (by rw [reg_eq h1r, hval])
  have haddr : s2.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by rw [hx16_2, himm]
  rcases mk_step_mem (step_SD s2 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h2c', h2p']; exact hc2)
    (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  refine ⟨st + 3, s3, stepN_trans hrun (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]),
    by rw [h3p, h2p', hp3], h3c.trans h2c',
    (h3r .x1).trans ((reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hx1)),
    (h3r .x16).trans hx16_2,
    (h3r .x18).trans ((reg_ne h2r .x18 (by decide)).trans ((reg_ne h1r .x18 (by decide)).trans hx18)),
    (h3r .x20).trans ((reg_ne h2r .x20 (by decide)).trans ((reg_ne h1r .x20 (by decide)).trans hx20)),
    fun r hr5 hr6 => (h3r r).trans ((reg_ne h2r r hr5).trans ((reg_ne h1r r hr5).trans (hpres r hr5 hr6))),
    by rw [h3co, h2co, h1co, hcost]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h3m, h2m.trans h1m, haddr, hx5_2]; exact outMatches_cons hbound hout

private theorem exec_emit_pair_or {{s0 : MachineState}} {{w18 packed : Word}}
    {{pcOff slot aluC memC : Nat}} {{ws : List Word}} {{h0 h1 : BitVec 20}} {{l0 l1 : BitVec 12}}
    (hst : EmitState s0 w18 pcOff (slot + 1) aluC memC ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.LUI .x6 h1)))
    (hc3 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) = some (encode (.ADDI .x6 .x6 l1)))
    (hc4 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4))) = some (encode (.SLLI .x6 .x6 32#6)))
    (hc5 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5))) = some (encode (.OR .x5 .x5 .x6)))
    (hc6 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hval : ((immU64 h0 + BitVec.signExtend 64 l0) ||| ((immU64 h1 + BitVec.signExtend 64 l1) <<< 32)) = packed)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (hp4 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)))
    (hp5 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)))
    (hp6 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)))
    (hp7 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 7))) :
    EmitState s0 w18 (pcOff + 7) slot (aluC + 6) (memC + 1) (packed :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hx20, hpres, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_LUI s2 .x6 h1 (by rw [h2c', h2p']; exact hc2)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) := by rw [h3p, h2p', hp3]
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 l1 (by rw [h3c', h3p']; exact hc3)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) := by rw [h4p, h3p', hp4]
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  rcases mk_step_reg (by decide) (step_SLLI s4 .x6 .x6 32#6 (by rw [h4c', h4p']; exact hc4)) with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)) := by rw [h5p, h4p', hp5]
  have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
  rcases mk_step_reg (by decide) (step_OR s5 .x5 .x5 .x6 (by rw [h5c', h5p']; exact hc5)) with ⟨s6, hs6, h6p, h6c, h6m, h6co, h6r⟩
  have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)) := by rw [h6p, h5p', hp6]
  have h6c' : s6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
  have hx5_5 : s5.getReg .x5 = immU64 h0 + BitVec.signExtend 64 l0 :=
    (reg_ne h5r .x5 (by decide)).trans ((reg_ne h4r .x5 (by decide)).trans ((reg_ne h3r .x5 (by decide)).trans ((reg_eq h2r).trans (by rw [reg_eq h1r]))))
  have hx6_5 : s5.getReg .x6 = (immU64 h1 + BitVec.signExtend 64 l1) <<< 32 :=
    (reg_eq h5r).trans (by rw [reg_eq h4r, reg_eq h3r]; rfl)
  have hx5_6 : s6.getReg .x5 = packed := (reg_eq h6r).trans (by rw [hx5_5, hx6_5, hval])
  have hpres6 : ∀ r, r ≠ .x5 → r ≠ .x6 → s6.getReg r = s.getReg r := fun r hr5 hr6 =>
    (reg_ne h6r r hr5).trans ((reg_ne h5r r hr6).trans ((reg_ne h4r r hr6).trans ((reg_ne h3r r hr6).trans ((reg_ne h2r r hr5).trans (reg_ne h1r r hr5)))))
  have hx16_6 : s6.getReg .x16 = OUT_BASE := (hpres6 .x16 (by decide) (by decide)).trans hx16
  have haddr : s6.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by rw [hx16_6, himm]
  rcases mk_step_mem (step_SD s6 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h6c', h6p']; exact hc6)
    (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with ⟨s7, hs7, h7p, h7c, h7m, h7co, h7r⟩
  refine ⟨st + 7, s7, stepN_trans hrun (by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3, stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]),
    by rw [h7p, h6p', hp7], h7c.trans h6c',
    (h7r .x1).trans ((hpres6 .x1 (by decide) (by decide)).trans hx1), (h7r .x16).trans hx16_6,
    (h7r .x18).trans ((hpres6 .x18 (by decide) (by decide)).trans hx18),
    (h7r .x20).trans ((hpres6 .x20 (by decide) (by decide)).trans hx20),
    fun r hr5 hr6 => (h7r r).trans ((hpres6 r hr5 hr6).trans (hpres r hr5 hr6)),
    by rw [h7co, h6co, h5co, h4co, h3co, h2co, h1co, hcost]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h7m, h6m.trans (h5m.trans (h4m.trans (h3m.trans (h2m.trans h1m)))), haddr, hx5_6]; exact outMatches_cons hbound hout

private theorem exec_emit_pair_xor {{s0 : MachineState}} {{w18 packed : Word}}
    {{pcOff slot aluC memC : Nat}} {{ws : List Word}} {{h0 h1 : BitVec 20}} {{l0 l1 : BitVec 12}}
    (hst : EmitState s0 w18 pcOff (slot + 1) aluC memC ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.LUI .x6 h1)))
    (hc3 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) = some (encode (.ADDI .x6 .x6 l1)))
    (hc4 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4))) = some (encode (.SLLI .x6 .x6 32#6)))
    (hc5 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5))) = some (encode (.XOR .x5 .x5 .x6)))
    (hc6 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hval : ((immU64 h0 + BitVec.signExtend 64 l0) ^^^ ((immU64 h1 + BitVec.signExtend 64 l1) <<< 32)) = packed)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (hp4 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)))
    (hp5 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)))
    (hp6 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)))
    (hp7 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 7))) :
    EmitState s0 w18 (pcOff + 7) slot (aluC + 6) (memC + 1) (packed :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hx20, hpres, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_LUI s2 .x6 h1 (by rw [h2c', h2p']; exact hc2)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) := by rw [h3p, h2p', hp3]
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 l1 (by rw [h3c', h3p']; exact hc3)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) := by rw [h4p, h3p', hp4]
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  rcases mk_step_reg (by decide) (step_SLLI s4 .x6 .x6 32#6 (by rw [h4c', h4p']; exact hc4)) with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)) := by rw [h5p, h4p', hp5]
  have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
  rcases mk_step_reg (by decide) (step_XOR s5 .x5 .x5 .x6 (by rw [h5c', h5p']; exact hc5)) with ⟨s6, hs6, h6p, h6c, h6m, h6co, h6r⟩
  have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)) := by rw [h6p, h5p', hp6]
  have h6c' : s6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
  have hx5_5 : s5.getReg .x5 = immU64 h0 + BitVec.signExtend 64 l0 :=
    (reg_ne h5r .x5 (by decide)).trans ((reg_ne h4r .x5 (by decide)).trans ((reg_ne h3r .x5 (by decide)).trans ((reg_eq h2r).trans (by rw [reg_eq h1r]))))
  have hx6_5 : s5.getReg .x6 = (immU64 h1 + BitVec.signExtend 64 l1) <<< 32 :=
    (reg_eq h5r).trans (by rw [reg_eq h4r, reg_eq h3r]; rfl)
  have hx5_6 : s6.getReg .x5 = packed := (reg_eq h6r).trans (by rw [hx5_5, hx6_5, hval])
  have hpres6 : ∀ r, r ≠ .x5 → r ≠ .x6 → s6.getReg r = s.getReg r := fun r hr5 hr6 =>
    (reg_ne h6r r hr5).trans ((reg_ne h5r r hr6).trans ((reg_ne h4r r hr6).trans ((reg_ne h3r r hr6).trans ((reg_ne h2r r hr5).trans (reg_ne h1r r hr5)))))
  have hx16_6 : s6.getReg .x16 = OUT_BASE := (hpres6 .x16 (by decide) (by decide)).trans hx16
  have haddr : s6.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by rw [hx16_6, himm]
  rcases mk_step_mem (step_SD s6 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h6c', h6p']; exact hc6)
    (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with ⟨s7, hs7, h7p, h7c, h7m, h7co, h7r⟩
  refine ⟨st + 7, s7, stepN_trans hrun (by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3, stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]),
    by rw [h7p, h6p', hp7], h7c.trans h6c',
    (h7r .x1).trans ((hpres6 .x1 (by decide) (by decide)).trans hx1), (h7r .x16).trans hx16_6,
    (h7r .x18).trans ((hpres6 .x18 (by decide) (by decide)).trans hx18),
    (h7r .x20).trans ((hpres6 .x20 (by decide) (by decide)).trans hx20),
    fun r hr5 hr6 => (h7r r).trans ((hpres6 r hr5 hr6).trans (hpres r hr5 hr6)),
    by rw [h7co, h6co, h5co, h4co, h3co, h2co, h1co, hcost]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h7m, h6m.trans (h5m.trans (h4m.trans (h3m.trans (h2m.trans h1m)))), haddr, hx5_6]; exact outMatches_cons hbound hout

private theorem exec_emit_var_hi {{s0 : MachineState}} {{w18 loVal : Word}}
    {{pcOff slot aluC memC : Nat}} {{ws : List Word}} {{h0 : BitVec 20}} {{l0 : BitVec 12}}
    (hst : EmitState s0 w18 pcOff (slot + 1) aluC memC ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.SLLI .x6 .x18 32#6)))
    (hc3 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) = some (encode (.OR .x5 .x5 .x6)))
    (hc4 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hval : immU64 h0 + BitVec.signExtend 64 l0 = loVal)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (hp4 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)))
    (hp5 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5))) :
    EmitState s0 w18 (pcOff + 5) slot (aluC + 4) (memC + 1) ((loVal ||| (w18 <<< 32)) :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hx20, hpres, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_SLLI s2 .x6 .x18 32#6 (by rw [h2c', h2p']; exact hc2)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) := by rw [h3p, h2p', hp3]
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_OR s3 .x5 .x5 .x6 (by rw [h3c', h3p']; exact hc3)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) := by rw [h4p, h3p', hp4]
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  have hx5_3 : s3.getReg .x5 = loVal := (reg_ne h3r .x5 (by decide)).trans ((reg_eq h2r).trans (by rw [reg_eq h1r, hval]))
  have hx6_3 : s3.getReg .x6 = w18 <<< 32 := (reg_eq h3r).trans (by rw [reg_ne h2r .x18 (by decide), reg_ne h1r .x18 (by decide), hx18]; rfl)
  have hx5_4 : s4.getReg .x5 = loVal ||| (w18 <<< 32) := (reg_eq h4r).trans (by rw [hx5_3, hx6_3])
  have hpres4 : ∀ r, r ≠ .x5 → r ≠ .x6 → s4.getReg r = s.getReg r := fun r hr5 hr6 =>
    (reg_ne h4r r hr5).trans ((reg_ne h3r r hr6).trans ((reg_ne h2r r hr5).trans (reg_ne h1r r hr5)))
  have hx16_4 : s4.getReg .x16 = OUT_BASE := (hpres4 .x16 (by decide) (by decide)).trans hx16
  have haddr : s4.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by rw [hx16_4, himm]
  rcases mk_step_mem (step_SD s4 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h4c', h4p']; exact hc4)
    (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  refine ⟨st + 5, s5, stepN_trans hrun (by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]),
    by rw [h5p, h4p', hp5], h5c.trans h4c',
    (h5r .x1).trans ((hpres4 .x1 (by decide) (by decide)).trans hx1), (h5r .x16).trans hx16_4,
    (h5r .x18).trans ((hpres4 .x18 (by decide) (by decide)).trans hx18),
    (h5r .x20).trans ((hpres4 .x20 (by decide) (by decide)).trans hx20),
    fun r hr5 hr6 => (h5r r).trans ((hpres4 r hr5 hr6).trans (hpres r hr5 hr6)),
    by rw [h5co, h4co, h3co, h2co, h1co, hcost]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h5m, h4m.trans (h3m.trans (h2m.trans h1m)), haddr, hx5_4]; exact outMatches_cons hbound hout

private theorem exec_emit_var_lo {{s0 : MachineState}} {{w18 hiVal : Word}}
    {{pcOff slot aluC memC : Nat}} {{ws : List Word}} {{h1 : BitVec 20}} {{l1 : BitVec 12}}
    (hst : EmitState s0 w18 pcOff (slot + 1) aluC memC ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x6 h1)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x6 .x6 l1)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.SLLI .x6 .x6 32#6)))
    (hc3 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) = some (encode (.OR .x5 .x18 .x6)))
    (hc4 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hval : ((immU64 h1 + BitVec.signExtend 64 l1) <<< 32) = hiVal)
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (hp4 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)))
    (hp5 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5))) :
    EmitState s0 w18 (pcOff + 5) slot (aluC + 4) (memC + 1) ((w18 ||| hiVal) :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hx20, hpres, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x6 h1 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x6 .x6 l1 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_SLLI s2 .x6 .x6 32#6 (by rw [h2c', h2p']; exact hc2)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) := by rw [h3p, h2p', hp3]
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_OR s3 .x5 .x18 .x6 (by rw [h3c', h3p']; exact hc3)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) := by rw [h4p, h3p', hp4]
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  have hx6_3 : s3.getReg .x6 = hiVal := (reg_eq h3r).trans (by rw [reg_eq h2r, reg_eq h1r, ← hval]; rfl)
  have hx18_3 : s3.getReg .x18 = w18 := (reg_ne h3r .x18 (by decide)).trans ((reg_ne h2r .x18 (by decide)).trans ((reg_ne h1r .x18 (by decide)).trans hx18))
  have hx5_4 : s4.getReg .x5 = w18 ||| hiVal := (reg_eq h4r).trans (by rw [hx18_3, hx6_3])
  have hpres4 : ∀ r, r ≠ .x5 → r ≠ .x6 → s4.getReg r = s.getReg r := fun r hr5 hr6 =>
    (reg_ne h4r r hr5).trans ((reg_ne h3r r hr6).trans ((reg_ne h2r r hr6).trans (reg_ne h1r r hr6)))
  have hx16_4 : s4.getReg .x16 = OUT_BASE := (hpres4 .x16 (by decide) (by decide)).trans hx16
  have haddr : s4.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by rw [hx16_4, himm]
  rcases mk_step_mem (step_SD s4 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h4c', h4p']; exact hc4)
    (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  refine ⟨st + 5, s5, stepN_trans hrun (by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]),
    by rw [h5p, h4p', hp5], h5c.trans h4c',
    (h5r .x1).trans ((hpres4 .x1 (by decide) (by decide)).trans hx1), (h5r .x16).trans hx16_4,
    (h5r .x18).trans ((hpres4 .x18 (by decide) (by decide)).trans hx18),
    (h5r .x20).trans ((hpres4 .x20 (by decide) (by decide)).trans hx20),
    fun r hr5 hr6 => (h5r r).trans ((hpres4 r hr5 hr6).trans (hpres r hr5 hr6)),
    by rw [h5co, h4co, h3co, h2co, h1co, hcost]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h5m, h4m.trans (h3m.trans (h2m.trans h1m)), haddr, hx5_4]; exact outMatches_cons hbound hout

private inductive TailSDState (s0 : MachineState) (pcOff slot memC : Nat) (ws : List Word) : Prop where
  | mk (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
      (hcode : s.code = loadWords CODE_BASE compilerWords)
      (hreg : ∀ r, s.getReg r = s0.getReg r)
      (hcost : s.cost = s0.cost + {{ alu := 0, mem := memC, branch := 0, mulDiv := 0 }})
      (hout : OutMatches s.mem slot ws)

private theorem exec_tail_sd {{s0 : MachineState}} {{reg : Reg}} {{val : Word}}
    {{pcOff slot memC : Nat}} {{ws : List Word}}
    (hst : TailSDState s0 pcOff (slot + 1) memC ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hc : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.SD .x16 reg (BitVec.ofNat 12 (8 * slot)))))
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hval : s0.getReg reg = val) (hx16 : s0.getReg .x16 = OUT_BASE := by assumption) :
    TailSDState s0 (pcOff + 1) slot (memC + 1) (val :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hreg, hcost, hout⟩
  have haddr : s.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by
    rw [hreg .x16, hx16, himm]
  rcases mk_step_mem (step_SD s .x16 reg (BitVec.ofNat 12 (8 * slot)) (by rw [hcode, hpc]; exact hc)
    (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  refine ⟨st + 1, s1, stepN_trans hrun (by rw [stepN_one]; exact hs1), by rw [h1p, hpc, hp1],
    h1c.trans hcode, fun r => (h1r r).trans (hreg r),
    by rw [h1co, hcost]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h1m, haddr, hreg reg, hval]; exact outMatches_cons hbound hout

private inductive EmitDone (s0 : MachineState) (outLen : Nat) (outWs : List Word)
    (aluB memB brB : Nat) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = BitVec.ofNat 64 outLen)
      (hcost : s'.cost = s0.cost + {{ alu := aluB, mem := memB, branch := brB, mulDiv := 0 }})
      (hout : readOutWords s'.mem outLen = outWs)

private theorem exec_emit_cost_ret (s0 : MachineState) {{packed : List Word}}
    (c5 c6 c7 c8 c9 c12 c13 c14 c15 c17 c31 : Word)
    (hout : OutMatches s0.mem 21 packed)
    (hp_len : packed.length ≤ 16)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cr}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx20 : s0.getReg .x20 = 1#64) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (21 + packed.length))
    (h5 : s0.getReg .x5 = c5) (h6 : s0.getReg .x6 = c6) (h7 : s0.getReg .x7 = c7)
    (h8 : s0.getReg .x8 = c8) (h9 : s0.getReg .x9 = c9) (h12 : s0.getReg .x12 = c12)
    (h13 : s0.getReg .x13 = c13) (h14 : s0.getReg .x14 = c14) (h15 : s0.getReg .x15 = c15)
    (h17 : s0.getReg .x17 = c17) (h31 : s0.getReg .x31 = c31) :
    EmitDone s0 (21 + packed.length)
      ([c5, 1#64, c6, 0#64, c7, c8, 1#64, c9, 0#64, c12,
        c13, 1#64, c14, 0#64, c15, c17, 1#64, 0#64, 0#64, 0#64, c31] ++ packed) 1 21 1 := by
  have hinit : TailSDState s0 {p_cr} 21 0 packed :=
    ⟨0, s0, stepN_zero s0, hpc, hcode, fun _ => rfl, (CostVec.add_zero s0.cost).symm, hout⟩
{chr(10).join(cost_sd_lines)}
  rcases hcs20 with ⟨st, s1, hr1, hp1, hc1, hreg1, hco1, hout1⟩
  rcases mk_step_reg (by decide) (step_ADDI s1 .x10 .x0 0#12 (by rw [hc1, hp1]; exact hc{p_cr_ret})) with
    ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cr_ret + 1}) := by rw [h2p, hp1]; rfl
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := (reg_ne h2r .x1 (by decide)).trans ((hreg1 .x1).trans hx1)
  have hret := step_JALR s2 .x0 .x1 0#12 (by rw [h2c.trans hc1, h2p']; exact hc{p_cr_ret + 1}) (by rw [hx1_2]; rfl)
  rw [MachineState.setReg_x0] at hret
  rcases mk_step_pc hret with ⟨s3, hs3, h3p, _, h3m, h3co, h3r⟩
  refine ⟨st + 2, s3, stepN_trans hr1 (by rw [stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]),
    by rw [h3p, hx1_2]; rfl,
    (h3r .x10).trans ((reg_eq h2r).trans (by rfl)),
    (h3r .x11).trans ((reg_ne h2r .x11 (by decide)).trans ((hreg1 .x11).trans hx11)),
    by rw [h3co, h2co, hco1]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  rw [h3m, h2m]
  have hlen : ([c5, 1#64, c6, 0#64, c7, c8, 1#64, c9, 0#64, c12,
    c13, 1#64, c14, 0#64, c15, c17, 1#64, 0#64, 0#64, 0#64, c31] ++ packed).length = 21 + packed.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [← hlen]
  exact readOutWords_of_outMatches hout1

private theorem exec_emit_lin_cost_ret (s0 : MachineState) {{packed : List Word}}
    (c5 c7 c8 c13 c15 c17 c31 : Word) (hout : OutMatches s0.mem 21 packed) (hp_len : packed.length ≤ 16)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_lcr}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx20 : s0.getReg .x20 = 1#64) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (21 + packed.length))
    (h5 : s0.getReg .x5 = c5) (h7 : s0.getReg .x7 = c7) (h8 : s0.getReg .x8 = c8)
    (h13 : s0.getReg .x13 = c13) (h15 : s0.getReg .x15 = c15) (h17 : s0.getReg .x17 = c17)
    (h31 : s0.getReg .x31 = c31) :
    EmitDone s0 (21 + packed.length)
      ([c5, 1#64, 0#64, 0#64, c7, c8, 1#64, 0#64, 0#64, 0#64,
        c13, 1#64, 0#64, 0#64, c15, c17, 1#64, 0#64, 0#64, 0#64, c31] ++ packed) 5 21 1 := by
  rcases mk_step_reg (by decide) (step_ADDI s0 .x6 .x0 0#12 (by rw [hcode, hpc]; exact hc{p_lcr})) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_lcr + 1}) := by rw [h1p, hpc]; rfl
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x9 .x0 0#12 (by rw [h1c', h1p']; exact hc{p_lcr + 1})) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_lcr + 2}) := by rw [h2p, h1p']; rfl
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_ADDI s2 .x12 .x0 0#12 (by rw [h2c', h2p']; exact hc{p_lcr + 2})) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_lcr + 3}) := by rw [h3p, h2p']; rfl
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI s3 .x14 .x0 0#12 (by rw [h3c', h3p']; exact hc{p_lcr + 3})) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have hpres : ∀ r, r ≠ .x6 → r ≠ .x9 → r ≠ .x12 → r ≠ .x14 → s4.getReg r = s0.getReg r := fun r a b c d =>
    (reg_ne h4r r d).trans ((reg_ne h3r r c).trans ((reg_ne h2r r b).trans (reg_ne h1r r a)))
  rcases exec_emit_cost_ret s4 c5 0#64 c7 c8 0#64 0#64 c13 0#64 c15 c17 c31
      (by rw [h4m.trans (h3m.trans (h2m.trans h1m))]; exact hout) hp_len
      (h4c.trans h3c') (by rw [h4p, h3p']; rfl)
      ((hpres .x1 (by decide) (by decide) (by decide) (by decide)).trans hx1)
      ((hpres .x16 (by decide) (by decide) (by decide) (by decide)).trans hx16)
      ((hpres .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20)
      ((hpres .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hpres .x5 (by decide) (by decide) (by decide) (by decide)).trans h5)
      ((reg_ne h4r .x6 (by decide)).trans ((reg_ne h3r .x6 (by decide)).trans ((reg_ne h2r .x6 (by decide)).trans ((reg_eq h1r).trans (by rfl)))))
      ((hpres .x7 (by decide) (by decide) (by decide) (by decide)).trans h7)
      ((hpres .x8 (by decide) (by decide) (by decide) (by decide)).trans h8)
      ((reg_ne h4r .x9 (by decide)).trans ((reg_ne h3r .x9 (by decide)).trans ((reg_eq h2r).trans (by rfl))))
      ((reg_ne h4r .x12 (by decide)).trans ((reg_eq h3r).trans (by rfl)))
      ((hpres .x13 (by decide) (by decide) (by decide) (by decide)).trans h13)
      ((reg_eq h4r).trans (by rfl))
      ((hpres .x15 (by decide) (by decide) (by decide) (by decide)).trans h15)
      ((hpres .x17 (by decide) (by decide) (by decide) (by decide)).trans h17)
      ((hpres .x31 (by decide) (by decide) (by decide) (by decide)).trans h31) with
    ⟨st, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
  exact ⟨4 + st, sf, stepN_trans (by rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]) hrf,
    hpf, hx10f, hx11f, by rw [hcf, h4co, h3co, h2co, h1co]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), houtf⟩

private theorem exec_emit_single_lin_cost_ret (s0 : MachineState) {{packed : List Word}}
    (c5 c7 c13 c15 c31 : Word) (hout : OutMatches s0.mem 21 packed) (hp_len : packed.length ≤ 16)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_slcr}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx20 : s0.getReg .x20 = 1#64) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (21 + packed.length))
    (h5 : s0.getReg .x5 = c5) (h7 : s0.getReg .x7 = c7)
    (h13 : s0.getReg .x13 = c13) (h15 : s0.getReg .x15 = c15)
    (h31 : s0.getReg .x31 = c31) :
    EmitDone s0 (21 + packed.length)
      ([c5, 1#64, 0#64, 0#64, c7, 1#64, 1#64, 0#64, 0#64, 0#64,
        c13, 1#64, 0#64, 0#64, c15, 0#64, 1#64, 0#64, 0#64, 0#64, c31] ++ packed) 7 21 1 := by
  rcases mk_step_reg (by decide) (step_ADDI s0 .x8 .x0 1#12 (by rw [hcode, hpc]; exact hc{p_slcr})) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_slcr + 1}) := by rw [h1p, hpc]; rfl
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x17 .x0 0#12 (by rw [h1c', h1p']; exact hc{p_slcr + 1})) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have hpres : ∀ r, r ≠ .x8 → r ≠ .x17 → s2.getReg r = s0.getReg r := fun r a b => (reg_ne h2r r b).trans (reg_ne h1r r a)
  rcases exec_emit_lin_cost_ret s2 c5 c7 1#64 c13 c15 0#64 c31
      (by rw [h2m.trans h1m]; exact hout) hp_len
      (h2c.trans h1c') (by rw [h2p, h1p']; rfl)
      ((hpres .x1 (by decide) (by decide)).trans hx1) ((hpres .x16 (by decide) (by decide)).trans hx16)
      ((hpres .x20 (by decide) (by decide)).trans hx20) ((hpres .x11 (by decide) (by decide)).trans hx11)
      ((hpres .x5 (by decide) (by decide)).trans h5) ((hpres .x7 (by decide) (by decide)).trans h7)
      ((reg_ne h2r .x8 (by decide)).trans ((reg_eq h1r).trans (by rfl)))
      ((hpres .x13 (by decide) (by decide)).trans h13) ((hpres .x15 (by decide) (by decide)).trans h15)
      ((reg_eq h2r).trans (by rfl)) ((hpres .x31 (by decide) (by decide)).trans h31) with ⟨st, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
  exact ⟨2 + st, sf, stepN_trans (by rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]) hrf,
    hpf, hx10f, hx11f, by rw [hcf, h2co, h1co]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), houtf⟩

private theorem exec_emit_sum_count_head (s0 : MachineState) {{tail : List Word}}
    (c13 c31 : Word) (hout : OutMatches s0.mem 23 tail) (htlen : tail.length = 3)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sch}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx20 : s0.getReg .x20 = 1#64) (h13 : s0.getReg .x13 = c13) (h31 : s0.getReg .x31 = c31) :
    EmitDone s0 26
      ([2#64, 1#64, 0#64, 0#64, 4#64, 1#64, 1#64, 0#64, 0#64, 0#64,
        c13, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, c31,
        0x0035959300000293#64, 0x00053e8300b505b3#64] ++ tail) 23 23 2 := by
  have hinit : EmitState s0 (s0.getReg .x18) {p_sch} 23 0 0 tail :=
    ⟨0, s0, stepN_zero s0, hpc, hcode, hx1, hx16, rfl, hx20, fun _ _ _ => rfl, (CostVec.add_zero s0.cost).symm, hout⟩
  have he1 := exec_emit_pair_or (slot := 22) (packed := 0x00053e8300b505b3#64) hinit (by simp [htlen, MAX_ARRAY_LEN]) rfl
    hc{p_sch} hc{p_sch + 1} hc{p_sch + 2} hc{p_sch + 3} hc{p_sch + 4} hc{p_sch + 5} hc{p_sch + 6} rfl rfl rfl rfl rfl rfl rfl rfl
  have he2 := exec_emit_pair_or (slot := 21) (packed := 0x0035959300000293#64) he1 (by simp [htlen, MAX_ARRAY_LEN]) rfl
    hc{p_sch + 7} hc{p_sch + 8} hc{p_sch + 9} hc{p_sch + 10} hc{p_sch + 11} hc{p_sch + 12} hc{p_sch + 13} rfl rfl rfl rfl rfl rfl rfl rfl
  rcases he2 with ⟨st0, s, hr0, hp0, hc0, hx1_0, hx16_0, _, hx20_0, hpres0, hco0, hout0⟩
  rcases mk_step_reg (by decide) (step_ADDI s .x11 .x0 26#12 (by rw [hc0, hp0]; exact hc{p_sca})) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sca + 1}) := by rw [h1p, hp0]; rfl
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hc0
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x0 2#12 (by rw [h1c', h1p']; exact hc{p_sca + 1})) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sca + 2}) := by rw [h2p, h1p']; rfl
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_ADDI s2 .x7 .x0 4#12 (by rw [h2c', h2p']; exact hc{p_sca + 2})) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sca + 3}) := by rw [h3p, h2p']; rfl
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI s3 .x15 .x0 1#12 (by rw [h3c', h3p']; exact hc{p_sca + 3})) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sca + 4}) := by rw [h4p, h3p']; rfl
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  have hjr := step_JAL s4 .x0 {sc.fmt_bv(21, (p_slcr - (p_sca + 4)) * 4)} (by rw [h4c', h4p']; exact hc{p_sca + 4}) (by decide) (by rw [h4p']; rfl)
  rw [MachineState.setReg_x0] at hjr
  rcases mk_step_pc hjr with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  have hpres5 : ∀ r, r ≠ .x11 → r ≠ .x5 → r ≠ .x7 → r ≠ .x15 → s5.getReg r = s.getReg r := fun r a b c d =>
    (h5r r).trans ((reg_ne h4r r d).trans ((reg_ne h3r r c).trans ((reg_ne h2r r b).trans (reg_ne h1r r a))))
  rcases exec_emit_single_lin_cost_ret s5
      2#64 4#64 c13 1#64 c31
      (by rw [h5m.trans (h4m.trans (h3m.trans (h2m.trans h1m)))]; exact hout0) (by simp [htlen])
      (h5c.trans h4c') (by rw [h5p, h4p']; rfl)
      ((hpres5 .x1 (by decide) (by decide) (by decide) (by decide)).trans hx1_0)
      ((hpres5 .x16 (by decide) (by decide) (by decide) (by decide)).trans hx16_0)
      ((hpres5 .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20_0)
      (by rw [h5r .x11, reg_ne h4r .x11 (by decide), reg_ne h3r .x11 (by decide), reg_ne h2r .x11 (by decide), reg_eq h1r]; simp [htlen])
      ((h5r .x5).trans ((reg_ne h4r .x5 (by decide)).trans ((reg_ne h3r .x5 (by decide)).trans ((reg_eq h2r).trans (by rfl)))))
      ((h5r .x7).trans ((reg_ne h4r .x7 (by decide)).trans ((reg_eq h3r).trans (by rfl))))
      ((hpres5 .x13 (by decide) (by decide) (by decide) (by decide)).trans ((hpres0 .x13 (by decide) (by decide)).trans h13))
      ((h5r .x15).trans ((reg_eq h4r).trans (by rfl)))
      ((hpres5 .x31 (by decide) (by decide) (by decide) (by decide)).trans ((hpres0 .x31 (by decide) (by decide)).trans h31)) with ⟨st1, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
  have hlen26 : 21 + (0x0035959300000293#64 :: 0x00053e8300b505b3#64 :: tail).length = 26 := by simp [htlen]
  rw [hlen26] at hx11f houtf
  refine ⟨(st0 + 5) + st1, sf,
    stepN_trans (stepN_trans hr0 (by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero])) hrf,
    hpf, hx10f, hx11f, by rw [hcf, h5co, h4co, h3co, h2co, h1co, hco0]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), ?_⟩
  simpa [List.cons_append] using houtf

private inductive CmpSelRes (s0 : MachineState) (op : CmpOp) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd}))
      (hcode : s'.code = loadWords CODE_BASE compilerWords)
      (hx1 : s'.getReg .x1 = HALT_ADDR) (hx11 : s'.getReg .x11 = s0.getReg .x11)
      (hx16 : s'.getReg .x16 = OUT_BASE) (hx20 : s'.getReg .x20 = 1#64)
      (hx18 : s'.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false)))
      (hcost : s'.cost.le (s0.cost + {{ alu := 2, mem := 0, branch := 6, mulDiv := 0 }}))

private theorem exec_select_cmp_base (s0 : MachineState) (opW : Word) (hop : opW.toNat ≤ 5)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx5 : s0.getReg .x5 = opW)
    (hx20 : s0.getReg .x20 = 1#64) (hx21 : s0.getReg .x21 = 2#64)
    (hx22 : s0.getReg .x22 = 3#64) (hx23 : s0.getReg .x23 = 4#64) :
    CmpSelRes s0 (cmpOfWord opW) := by
  have hload : ∀ (s : MachineState) (p : Nat) (h : BitVec 20) (l : BitVec 12) (op : CmpOp)
      (hcd : s.code = loadWords CODE_BASE compilerWords) (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * p))
      (hx1s : s.getReg .x1 = HALT_ADDR) (hx11s : s.getReg .x11 = s0.getReg .x11)
      (hx16s : s.getReg .x16 = OUT_BASE) (hx20s : s.getReg .x20 = 1#64)
      (hco : s.cost.le (s0.cost + {{ alu := 0, mem := 0, branch := 5, mulDiv := 0 }}))
      (h1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * p)) = some (encode (.LUI .x18 h)))
      (h2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (p + 1))) = some (encode (.ADDI .x18 .x18 l)))
      (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * p) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (p + 1)))
      (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (p + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (p + 2)))
      (hv : immU64 h + BitVec.signExtend 64 l = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false))),
      ∃ s', stepN 2 s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (p + 2)) ∧
        s'.code = loadWords CODE_BASE compilerWords ∧ s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x11 = s0.getReg .x11 ∧ s'.getReg .x16 = OUT_BASE ∧ s'.getReg .x20 = 1#64 ∧
        s'.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false)) ∧
        s'.cost.le (s0.cost + {{ alu := 2, mem := 0, branch := 5, mulDiv := 0 }}) := by
    intro s p h l op hcd hp hx1s hx11s hx16s hx20s hco h1 h2 hp1 hp2 hv
    rcases mk_step_reg (by decide) (step_LUI s .x18 h (by rw [hcd, hp]; exact h1)) with ⟨sa, hsa, hap, hac, _, haco, har⟩
    have hap' : sa.pc = CODE_BASE + BitVec.ofNat 64 (4 * (p + 1)) := by rw [hap, hp, hp1]
    have hac' : sa.code = loadWords CODE_BASE compilerWords := hac.trans hcd
    rcases mk_step_reg (by decide) (step_ADDI sa .x18 .x18 l (by rw [hac', hap']; exact h2)) with ⟨sb, hsb, hbp, hbc, _, hbco, hbr⟩
    refine ⟨sb, by rw [stepN_cons 1 s sa hsa, stepN_cons 0 sa sb hsb, stepN_zero], by rw [hbp, hap', hp2],
      hbc.trans hac', (reg_ne hbr .x1 (by decide)).trans ((reg_ne har .x1 (by decide)).trans hx1s),
      (reg_ne hbr .x11 (by decide)).trans ((reg_ne har .x11 (by decide)).trans hx11s),
      (reg_ne hbr .x16 (by decide)).trans ((reg_ne har .x16 (by decide)).trans hx16s),
      (reg_ne hbr .x20 (by decide)).trans ((reg_ne har .x20 (by decide)).trans hx20s),
      (reg_eq hbr).trans (by rw [reg_eq har, hv]), ?_⟩
    rw [hbco, haco]; obtain ⟨ha, hm, hb, hd⟩ := hco; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  have hfin_jal : ∀ (st : Nat) (s : MachineState) (p : Nat) (off : BitVec 21) (op : CmpOp)
      (hr : stepN st s0 = some s) (hcd : s.code = loadWords CODE_BASE compilerWords)
      (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * p))
      (hx1s : s.getReg .x1 = HALT_ADDR) (hx11s : s.getReg .x11 = s0.getReg .x11)
      (hx16s : s.getReg .x16 = OUT_BASE) (hx20s : s.getReg .x20 = 1#64)
      (hx18s : s.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false)))
      (hco : s.cost.le (s0.cost + {{ alu := 2, mem := 0, branch := 5, mulDiv := 0 }}))
      (hj : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * p)) = some (encode (.JAL .x0 off)))
      (he : off.toNat % 2 = 0)
      (ht : (CODE_BASE + BitVec.ofNat 64 (4 * p)) + BitVec.signExtend 64 off = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd})),
      CmpSelRes s0 op := by
    intro st s p off op hr hcd hp hx1s hx11s hx16s hx20s hx18s hco hj he ht
    have hjr := step_JAL s .x0 off (by rw [hcd, hp]; exact hj) he (by rw [hp, ht]; rfl)
    rw [MachineState.setReg_x0] at hjr
    rcases mk_step_pc hjr with ⟨sf, hsf, hfp, hfc, _, hfco, hfr⟩
    refine ⟨st + 1, sf, stepN_trans hr (by rw [stepN_one]; exact hsf), by rw [hfp, hp, ht], hfc.trans hcd,
      (hfr .x1).trans hx1s, (hfr .x11).trans hx11s, (hfr .x16).trans hx16s, (hfr .x20).trans hx20s, (hfr .x18).trans hx18s, ?_⟩
    rw [hfco]; obtain ⟨ha, hm, hb, hd⟩ := hco; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  rcases mk_step_pc (step_BEQ s0 .x5 .x0 {sc.fmt_bv(13, (op_pcs[0] - p_scb) * 4)} (by rw [hcode, hpc]; exact hc{p_scb}) (by decide) (fun _ => by rw [hpc]; rfl)) with ⟨b1, hb1, hb1p, hb1c, _, hb1co, hb1r⟩
  rcases cmp_of_le5 hop with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨sf, hrf, hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, hcof⟩ :=
      hload b1 {op_pcs[0]} _ _ .eq (hb1c.trans hcode) (by rw [hb1p, hx5, MachineState.getReg_x0, hpc]; rfl)
        ((hb1r .x1).trans hx1) (hb1r .x11) ((hb1r .x16).trans hx16) ((hb1r .x20).trans hx20)
        (by rw [hb1co]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
        hc{op_pcs[0]} hc{op_pcs[0] + 1} rfl rfl rfl
    exact hfin_jal 3 sf {op_pcs[0] + 2} _ .eq (stepN_trans (by rw [stepN_one]; exact hb1) hrf) hcf hpf hx1f hx11f hx16f hx20f hx18f hcof hc{op_pcs[0] + 2} (by decide) rfl
  · have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 1}) := by rw [hb1p, hx5, MachineState.getReg_x0, hpc]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcode
    rcases mk_step_pc (step_BEQ b1 .x5 .x20 {sc.fmt_bv(13, (op_pcs[1] - (p_scb + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_scb + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, _, hb2co, hb2r⟩
    obtain ⟨sf, hrf, hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, hcof⟩ :=
      hload b2 {op_pcs[1]} _ _ .ne (hb2c.trans hb1c') (by rw [hb2p, hb1r .x5, hx5, hb1r .x20, hx20, hb1p']; rfl)
        ((hb2r .x1).trans ((hb1r .x1).trans hx1)) ((hb2r .x11).trans (hb1r .x11)) ((hb2r .x16).trans ((hb1r .x16).trans hx16)) ((hb2r .x20).trans ((hb1r .x20).trans hx20))
        (by rw [hb2co, hb1co, CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
        hc{op_pcs[1]} hc{op_pcs[1] + 1} rfl rfl rfl
    exact hfin_jal 4 sf {op_pcs[1] + 2} _ .ne (stepN_trans (by rw [stepN_cons 1 s0 b1 hb1, stepN_cons 0 b1 b2 hb2, stepN_zero]) hrf) hcf hpf hx1f hx11f hx16f hx20f hx18f hcof hc{op_pcs[1] + 2} (by decide) rfl
  · have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 1}) := by rw [hb1p, hx5, MachineState.getReg_x0, hpc]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcode
    rcases mk_step_pc (step_BEQ b1 .x5 .x20 {sc.fmt_bv(13, (op_pcs[1] - (p_scb + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_scb + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, _, hb2co, hb2r⟩
    have hb2p' : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 2}) := by rw [hb2p, hb1r .x5, hx5, hb1r .x20, hx20, hb1p']; rfl
    have hb2c' : b2.code = loadWords CODE_BASE compilerWords := hb2c.trans hb1c'
    rcases mk_step_pc (step_BEQ b2 .x5 .x21 {sc.fmt_bv(13, (op_pcs[2] - (p_scb + 2)) * 4)} (by rw [hb2c', hb2p']; exact hc{p_scb + 2}) (by decide) (fun _ => by rw [hb2p']; rfl)) with ⟨b3, hb3, hb3p, hb3c, _, hb3co, hb3r⟩
    obtain ⟨sf, hrf, hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, hcof⟩ :=
      hload b3 {op_pcs[2]} _ _ .lt (hb3c.trans hb2c') (by rw [hb3p, hb2r .x5, hb1r .x5, hx5, hb2r .x21, hb1r .x21, hx21, hb2p']; rfl)
        ((hb3r .x1).trans ((hb2r .x1).trans ((hb1r .x1).trans hx1))) ((hb3r .x11).trans ((hb2r .x11).trans (hb1r .x11)))
        ((hb3r .x16).trans ((hb2r .x16).trans ((hb1r .x16).trans hx16))) ((hb3r .x20).trans ((hb2r .x20).trans ((hb1r .x20).trans hx20)))
        (by rw [hb3co, hb2co, hb1co, CostVec.add_assoc, CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
        hc{op_pcs[2]} hc{op_pcs[2] + 1} rfl rfl rfl
    exact hfin_jal 5 sf {op_pcs[2] + 2} _ .lt (stepN_trans (by rw [stepN_cons 2 s0 b1 hb1, stepN_cons 1 b1 b2 hb2, stepN_cons 0 b2 b3 hb3, stepN_zero]) hrf) hcf hpf hx1f hx11f hx16f hx20f hx18f hcof hc{op_pcs[2] + 2} (by decide) rfl
  · have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 1}) := by rw [hb1p, hx5, MachineState.getReg_x0, hpc]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcode
    rcases mk_step_pc (step_BEQ b1 .x5 .x20 {sc.fmt_bv(13, (op_pcs[1] - (p_scb + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_scb + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, _, hb2co, hb2r⟩
    have hb2p' : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 2}) := by rw [hb2p, hb1r .x5, hx5, hb1r .x20, hx20, hb1p']; rfl
    have hb2c' : b2.code = loadWords CODE_BASE compilerWords := hb2c.trans hb1c'
    rcases mk_step_pc (step_BEQ b2 .x5 .x21 {sc.fmt_bv(13, (op_pcs[2] - (p_scb + 2)) * 4)} (by rw [hb2c', hb2p']; exact hc{p_scb + 2}) (by decide) (fun _ => by rw [hb2p']; rfl)) with ⟨b3, hb3, hb3p, hb3c, _, hb3co, hb3r⟩
    have hb3p' : b3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 3}) := by rw [hb3p, hb2r .x5, hb1r .x5, hx5, hb2r .x21, hb1r .x21, hx21, hb2p']; rfl
    have hb3c' : b3.code = loadWords CODE_BASE compilerWords := hb3c.trans hb2c'
    rcases mk_step_pc (step_BEQ b3 .x5 .x22 {sc.fmt_bv(13, (op_pcs[3] - (p_scb + 3)) * 4)} (by rw [hb3c', hb3p']; exact hc{p_scb + 3}) (by decide) (fun _ => by rw [hb3p']; rfl)) with ⟨b4, hb4, hb4p, hb4c, _, hb4co, hb4r⟩
    obtain ⟨sf, hrf, hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, hcof⟩ :=
      hload b4 {op_pcs[3]} _ _ .le (hb4c.trans hb3c') (by rw [hb4p, hb3r .x5, hb2r .x5, hb1r .x5, hx5, hb3r .x22, hb2r .x22, hb1r .x22, hx22, hb3p']; rfl)
        ((hb4r .x1).trans ((hb3r .x1).trans ((hb2r .x1).trans ((hb1r .x1).trans hx1))))
        ((hb4r .x11).trans ((hb3r .x11).trans ((hb2r .x11).trans (hb1r .x11))))
        ((hb4r .x16).trans ((hb3r .x16).trans ((hb2r .x16).trans ((hb1r .x16).trans hx16))))
        ((hb4r .x20).trans ((hb3r .x20).trans ((hb2r .x20).trans ((hb1r .x20).trans hx20))))
        (by rw [hb4co, hb3co, hb2co, hb1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
        hc{op_pcs[3]} hc{op_pcs[3] + 1} rfl rfl rfl
    exact hfin_jal 6 sf {op_pcs[3] + 2} _ .le (stepN_trans (by rw [stepN_cons 3 s0 b1 hb1, stepN_cons 2 b1 b2 hb2, stepN_cons 1 b2 b3 hb3, stepN_cons 0 b3 b4 hb4, stepN_zero]) hrf) hcf hpf hx1f hx11f hx16f hx20f hx18f hcof hc{op_pcs[3] + 2} (by decide) rfl
  · have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 1}) := by rw [hb1p, hx5, MachineState.getReg_x0, hpc]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcode
    rcases mk_step_pc (step_BEQ b1 .x5 .x20 {sc.fmt_bv(13, (op_pcs[1] - (p_scb + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_scb + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, _, hb2co, hb2r⟩
    have hb2p' : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 2}) := by rw [hb2p, hb1r .x5, hx5, hb1r .x20, hx20, hb1p']; rfl
    have hb2c' : b2.code = loadWords CODE_BASE compilerWords := hb2c.trans hb1c'
    rcases mk_step_pc (step_BEQ b2 .x5 .x21 {sc.fmt_bv(13, (op_pcs[2] - (p_scb + 2)) * 4)} (by rw [hb2c', hb2p']; exact hc{p_scb + 2}) (by decide) (fun _ => by rw [hb2p']; rfl)) with ⟨b3, hb3, hb3p, hb3c, _, hb3co, hb3r⟩
    have hb3p' : b3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 3}) := by rw [hb3p, hb2r .x5, hb1r .x5, hx5, hb2r .x21, hb1r .x21, hx21, hb2p']; rfl
    have hb3c' : b3.code = loadWords CODE_BASE compilerWords := hb3c.trans hb2c'
    rcases mk_step_pc (step_BEQ b3 .x5 .x22 {sc.fmt_bv(13, (op_pcs[3] - (p_scb + 3)) * 4)} (by rw [hb3c', hb3p']; exact hc{p_scb + 3}) (by decide) (fun _ => by rw [hb3p']; rfl)) with ⟨b4, hb4, hb4p, hb4c, _, hb4co, hb4r⟩
    have hb4p' : b4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 4}) := by rw [hb4p, hb3r .x5, hb2r .x5, hb1r .x5, hx5, hb3r .x22, hb2r .x22, hb1r .x22, hx22, hb3p']; rfl
    have hb4c' : b4.code = loadWords CODE_BASE compilerWords := hb4c.trans hb3c'
    rcases mk_step_pc (step_BEQ b4 .x5 .x23 {sc.fmt_bv(13, (op_pcs[4] - (p_scb + 4)) * 4)} (by rw [hb4c', hb4p']; exact hc{p_scb + 4}) (by decide) (fun _ => by rw [hb4p']; rfl)) with ⟨b5, hb5, hb5p, hb5c, _, hb5co, hb5r⟩
    obtain ⟨sf, hrf, hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, hcof⟩ :=
      hload b5 {op_pcs[4]} _ _ .gt (hb5c.trans hb4c') (by rw [hb5p, hb4r .x5, hb3r .x5, hb2r .x5, hb1r .x5, hx5, hb4r .x23, hb3r .x23, hb2r .x23, hb1r .x23, hx23, hb4p']; rfl)
        ((hb5r .x1).trans ((hb4r .x1).trans ((hb3r .x1).trans ((hb2r .x1).trans ((hb1r .x1).trans hx1)))))
        ((hb5r .x11).trans ((hb4r .x11).trans ((hb3r .x11).trans ((hb2r .x11).trans (hb1r .x11)))))
        ((hb5r .x16).trans ((hb4r .x16).trans ((hb3r .x16).trans ((hb2r .x16).trans ((hb1r .x16).trans hx16)))))
        ((hb5r .x20).trans ((hb4r .x20).trans ((hb3r .x20).trans ((hb2r .x20).trans ((hb1r .x20).trans hx20)))))
        (by rw [hb5co, hb4co, hb3co, hb2co, hb1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; exact CostVec.le_refl _)
        hc{op_pcs[4]} hc{op_pcs[4] + 1} rfl rfl rfl
    exact ⟨7, sf, stepN_trans (by rw [stepN_cons 4 s0 b1 hb1, stepN_cons 3 b1 b2 hb2, stepN_cons 2 b2 b3 hb3, stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5, stepN_zero]) hrf,
      hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, CostVec.le_trans hcof (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)⟩
  · have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 1}) := by rw [hb1p, hx5, MachineState.getReg_x0, hpc]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcode
    rcases mk_step_pc (step_BEQ b1 .x5 .x20 {sc.fmt_bv(13, (op_pcs[1] - (p_scb + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_scb + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, _, hb2co, hb2r⟩
    have hb2p' : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 2}) := by rw [hb2p, hb1r .x5, hx5, hb1r .x20, hx20, hb1p']; rfl
    have hb2c' : b2.code = loadWords CODE_BASE compilerWords := hb2c.trans hb1c'
    rcases mk_step_pc (step_BEQ b2 .x5 .x21 {sc.fmt_bv(13, (op_pcs[2] - (p_scb + 2)) * 4)} (by rw [hb2c', hb2p']; exact hc{p_scb + 2}) (by decide) (fun _ => by rw [hb2p']; rfl)) with ⟨b3, hb3, hb3p, hb3c, _, hb3co, hb3r⟩
    have hb3p' : b3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 3}) := by rw [hb3p, hb2r .x5, hb1r .x5, hx5, hb2r .x21, hb1r .x21, hx21, hb2p']; rfl
    have hb3c' : b3.code = loadWords CODE_BASE compilerWords := hb3c.trans hb2c'
    rcases mk_step_pc (step_BEQ b3 .x5 .x22 {sc.fmt_bv(13, (op_pcs[3] - (p_scb + 3)) * 4)} (by rw [hb3c', hb3p']; exact hc{p_scb + 3}) (by decide) (fun _ => by rw [hb3p']; rfl)) with ⟨b4, hb4, hb4p, hb4c, _, hb4co, hb4r⟩
    have hb4p' : b4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_scb + 4}) := by rw [hb4p, hb3r .x5, hb2r .x5, hb1r .x5, hx5, hb3r .x22, hb2r .x22, hb1r .x22, hx22, hb3p']; rfl
    have hb4c' : b4.code = loadWords CODE_BASE compilerWords := hb4c.trans hb3c'
    rcases mk_step_pc (step_BEQ b4 .x5 .x23 {sc.fmt_bv(13, (op_pcs[4] - (p_scb + 4)) * 4)} (by rw [hb4c', hb4p']; exact hc{p_scb + 4}) (by decide) (fun _ => by rw [hb4p']; rfl)) with ⟨b5, hb5, hb5p, hb5c, _, hb5co, hb5r⟩
    obtain ⟨sf, hrf, hpf, hcf, hx1f, hx11f, hx16f, hx20f, hx18f, hcof⟩ :=
      hload b5 {p_scb + 5} _ _ .ge (hb5c.trans hb4c') (by rw [hb5p, hb4r .x5, hb3r .x5, hb2r .x5, hb1r .x5, hx5, hb4r .x23, hb3r .x23, hb2r .x23, hb1r .x23, hx23, hb4p']; rfl)
        ((hb5r .x1).trans ((hb4r .x1).trans ((hb3r .x1).trans ((hb2r .x1).trans ((hb1r .x1).trans hx1)))))
        ((hb5r .x11).trans ((hb4r .x11).trans ((hb3r .x11).trans ((hb2r .x11).trans (hb1r .x11)))))
        ((hb5r .x16).trans ((hb4r .x16).trans ((hb3r .x16).trans ((hb2r .x16).trans ((hb1r .x16).trans hx16)))))
        ((hb5r .x20).trans ((hb4r .x20).trans ((hb3r .x20).trans ((hb2r .x20).trans ((hb1r .x20).trans hx20)))))
        (by rw [hb5co, hb4co, hb3co, hb2co, hb1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; exact CostVec.le_refl _)
        hc{p_scb + 5} hc{p_scb + 6} rfl rfl rfl
    exact hfin_jal 7 sf {p_scb + 7} _ .ge (stepN_trans (by rw [stepN_cons 4 s0 b1 hb1, stepN_cons 3 b1 b2 hb2, stepN_cons 2 b2 b3 hb3, stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5, stepN_zero]) hrf) hcf hpf hx1f hx11f hx16f hx20f hx18f hcof hc{p_scb + 7} (by decide) rfl
"""


def core_reg_proof(val: int) -> str:
    """Returns Lean proof term of `∀ s, CoreEnv payload s → s.getReg rExp = val#64`."""
    if val == 0: return "(fun s _ => s.getReg_x0)"
    if val == 1: return "(fun _ hc => hc.2.2.2.2.2.2.1)"
    if val == 2: return "(fun _ hc => hc.2.2.2.2.2.2.2.1)"
    if val == 3: return "(fun _ hc => hc.2.2.2.2.2.2.2.2.1)"
    if val == 4: return "(fun _ hc => hc.2.2.2.2.2.2.2.2.2.1)"
    if val == 5: return "(fun _ hc => hc.2.2.2.2.2.2.2.2.2.2.1)"
    if val == 6: return "(fun _ hc => hc.2.2.2.2.2.2.2.2.2.2.2.1)"
    if val == 7: return "(fun _ hc => hc.2.2.2.2.2.2.2.2.2.2.2.2.1)"
    if val == 8: return "(fun _ hc => hc.2.2.2.2.2.2.2.2.2.2.2.2.2)"
    raise ValueError(f"not a const reg value: {val}")


def emit_check_chunk_theorems(
    prefix: str,
    records: List[CheckRec],
    min_len: int,
    chunk_sz: int = 12,
) -> Tuple[str, List[Tuple[str, int, int, int, int, int, List[CheckRec]]]]:
    """Emit chunked `CheckRes` theorems (at most `chunk_sz` words per theorem for O(N) proof terms).
    Returns `(lean_code, chunk_infos)` where each entry is `(thm_name, pc_start, pc_end, aluB, memB, brB, recs)`.
    """
    chunks = [records[i:i + chunk_sz] for i in range(0, len(records), chunk_sz)]
    out: List[str] = []
    infos: List[Tuple[str, int, int, int, int, int, List[CheckRec]]] = []
    for ci, ch in enumerate(chunks):
        pc_start = ch[0].pc
        last = ch[-1]
        pc_end = last.pc + (2 if last.kind == "reg" else 3)
        alu_b = sum(1 for r in ch if r.kind == "xori")
        mem_b = len(ch)
        br_b = len(ch)
        # Build conjunction type: True ∧ (payload[i0] = v0) ∧ ...
        prop = "True"
        for r in ch:
            prop = f"({prop} ∧ payload[{r.idx}]'(by omega) = {r.val}#64)"
        thm_name = f"exec_{prefix}_chk{ci}"
        lines = [
            f"private theorem {thm_name} (payload : List Word) (hlen : {min_len} ≤ payload.length)",
            f"    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)",
            f"    (hcore : CoreEnv payload s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc_start})) :",
            f"    CheckRes payload s0 {pc_end} {alu_b} {mem_b} {br_b} {prop} := by",
            f"  have h0 := check_init hcore hpc",
        ]
        for k, r in enumerate(ch):
            prev = f"h{k}"
            nxt = f"h{k + 1}"
            if r.kind == "reg":
                lines.append(
                    f"  have {nxt} := check_step_reg (idx := {r.idx}) (expVal := {r.val}#64) {prev} "
                    f"(by omega) hmax {core_reg_proof(r.val)} (by decide) rfl hc{r.pc} hc{r.pc + 1} (by decide) rfl rfl rfl"
                )
            else:
                lines.append(
                    f"  have {nxt} := check_step_xori (idx := {r.idx}) (expVal := {r.val}#64) {prev} "
                    f"(by omega) hmax rfl rfl hc{r.pc} hc{r.pc + 1} hc{r.pc + 2} (by decide) rfl rfl rfl rfl"
                )
        lines.append(f"  exact h{len(ch)}")
        out.append("\n".join(lines))
        infos.append((thm_name, pc_start, pc_end, alu_b, mem_b, br_b, ch))
    return "\n\n".join(out) + "\n", infos


def emit_emit_lines(recs: List[EmitRec], init_var: str = "hinit", len_expr: str = "0") -> Tuple[List[str], str]:
    lines: List[str] = []
    prev = init_var
    for k, r in enumerate(recs):
        nxt = f"he{k + 1}"
        if r.kind == "solo":
            lines.append(
                f"  have {nxt} := exec_emit_solo (slot := {r.slot}) (val := 0x{r.packed:016x}#64) {prev} "
                f"(by simp [MAX_ARRAY_LEN]) rfl hc{r.pc} hc{r.pc + 1} hc{r.pc + 2} rfl rfl rfl rfl"
            )
        elif r.kind == "pair_or":
            lines.append(
                f"  have {nxt} := exec_emit_pair_or (slot := {r.slot}) (packed := 0x{r.packed:016x}#64) {prev} "
                f"(by simp [MAX_ARRAY_LEN]) rfl hc{r.pc} hc{r.pc + 1} hc{r.pc + 2} hc{r.pc + 3} hc{r.pc + 4} hc{r.pc + 5} hc{r.pc + 6} "
                f"rfl rfl rfl rfl rfl rfl rfl rfl"
            )
        elif r.kind == "pair_xor":
            lines.append(
                f"  have {nxt} := exec_emit_pair_xor (slot := {r.slot}) (packed := 0x{r.packed:016x}#64) {prev} "
                f"(by simp [MAX_ARRAY_LEN]) rfl hc{r.pc} hc{r.pc + 1} hc{r.pc + 2} hc{r.pc + 3} hc{r.pc + 4} hc{r.pc + 5} hc{r.pc + 6} "
                f"rfl rfl rfl rfl rfl rfl rfl rfl"
            )
        elif r.kind == "var_hi":
            lines.append(
                f"  have {nxt} := exec_emit_var_hi (slot := {r.slot}) (loVal := 0x{r.lo_val:016x}#64) {prev} "
                f"(by simp [MAX_ARRAY_LEN]) rfl hc{r.pc} hc{r.pc + 1} hc{r.pc + 2} hc{r.pc + 3} hc{r.pc + 4} rfl rfl rfl rfl rfl rfl"
            )
        elif r.kind == "var_lo":
            lines.append(
                f"  have {nxt} := exec_emit_var_lo (slot := {r.slot}) (hiVal := 0x{(r.hi_val << 32):016x}#64) {prev} "
                f"(by simp [MAX_ARRAY_LEN]) rfl hc{r.pc} hc{r.pc + 1} hc{r.pc + 2} hc{r.pc + 3} hc{r.pc + 4} rfl rfl rfl rfl rfl rfl"
            )
        else:
            raise ValueError(f"unknown emit kind {r.kind}")
        prev = nxt
    return lines, prev


def unpack_conj_pattern(recs: List[CheckRec]) -> str:
    """Build rcases pattern matching `(((True ∧ hw_a) ∧ hw_b) ∧ ...)`."""
    pat = "_"
    for r in recs:
        pat = f"⟨{pat}, hw{r.idx}⟩"
    return pat


def emit_drop_proof(length: int, fixed_map: Dict[int, str], var_terms: Dict[int, Tuple[str, str]]) -> str:
    """Emit O(N) proof `payload = [v0, ..., v_{L-1}]` using `drop_step`.
    `fixed_map[i]` is the Lean proof term of `payload[i] = val_i`.
    `var_terms[i]` is `(val_term, proof_term)` for variable indices (default `(payload[i]'..., rfl)`).
    """
    lines = [f"  have hd{length} : payload.drop {length} = [] := List.drop_eq_nil_of_le (by omega)"]
    for k in range(length - 1, -1, -1):
        if k in var_terms:
            vterm, pterm = var_terms[k]
            lines.append(f"  have hd{k} := drop_step (k := {k}) (v := {vterm}) (by omega) {pterm} hd{k + 1}")
        elif k in fixed_map:
            lines.append(f"  have hd{k} := drop_step (k := {k}) (by omega) {fixed_map[k]} hd{k + 1}")
        else:
            lines.append(f"  have hd{k} := drop_step (k := {k}) (v := payload[{k}]'(by omega)) (by omega) rfl hd{k + 1}")
    lines.append(f"  have hpay_eq := list_eq_of_drop0 hd0")
    return "\n".join(lines)


def emit_decode_out_theorems() -> str:
    sum_packed = sc.pack_inst_words(sc.TARGET_SUM_WORDS)
    dot_packed = sc.pack_inst_words(sc.TARGET_DOT_WORDS)
    bs_packed = sc.pack_inst_words(sc.TARGET_BSEARCH_WORDS)

    def fmt64(xs: List[int]) -> str:
        return ", ".join(f"0x{x:016x}#64" for x in xs)

    cnt_w = sc.target_count_words(0)
    cont_w = sc.target_contains_words(0)
    first_w = sc.target_first_words(0)
    tf = sc.TARGET_EXT_FIXED

    return f"""
/-! ## Exact `decodeCompilerOutWire` Lemmas (All 8 Pure Families) -/

private theorem decodeOut_sum :
    decodeCompilerOutWire
      [2#64, 1#64, 0#64, 0#64, 4#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       1#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 9#64,
       {fmt64(sum_packed)}] = some (sumWords, sumBound) := rfl

private theorem decodeOut_count (op : CmpOp) :
    decodeCompilerOutWire
      [2#64, 1#64, 0#64, 0#64, 4#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 10#64,
       0x{sc.pack_u32_pair(cnt_w[0], cnt_w[1]):016x}#64,
       0x{sc.pack_u32_pair(cnt_w[2], cnt_w[3]):016x}#64,
       BitVec.zeroExtend 64 (encode (cmpBranchInstr op 8#13 true)) ||| 0x{(cnt_w[5] << 32):016x}#64,
       0x{sc.pack_u32_pair(cnt_w[6], cnt_w[7]):016x}#64,
       0x{sc.pack_u32_pair(cnt_w[8], cnt_w[9]):016x}#64] = some (countWords op, countBound) := by
  cases op <;> rfl

private theorem decodeOut_ext (isMax isLarge : Bool) :
    decodeCompilerOutWire
      [3#64, 1#64, 0#64, 0#64, 3#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 15#64,
       0x{sc.pack_u32_pair(tf[0], tf[1]):016x}#64,
       0x{sc.pack_u32_pair(tf[2], tf[3]):016x}#64,
       0x{sc.pack_u32_pair(tf[4], tf[5]):016x}#64,
       0x{tf[6]:016x}#64 ||| (BitVec.zeroExtend 64 (encode (extremumW7Instr isMax isLarge)) <<< 32),
       0x{sc.pack_u32_pair(tf[8], tf[9]):016x}#64,
       0x{sc.pack_u32_pair(tf[10], tf[11]):016x}#64,
       0x{sc.pack_u32_pair(tf[12], tf[13]):016x}#64,
       0x{tf[14]:016x}#64] = some (extremumWords isMax isLarge, extremumBound) := by
  cases isMax <;> cases isLarge <;> rfl

private theorem decodeOut_contains (op : CmpOp) :
    decodeCompilerOutWire
      [1#64, 1#64, 0#64, 0#64, 3#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 10#64,
       0x{sc.pack_u32_pair(cont_w[0], cont_w[1]):016x}#64,
       0x{cont_w[2]:016x}#64 ||| (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 20#13 false)) <<< 32),
       0x{sc.pack_u32_pair(cont_w[4], cont_w[5]):016x}#64,
       0x{sc.pack_u32_pair(cont_w[6], cont_w[7]):016x}#64,
       0x{sc.pack_u32_pair(cont_w[8], cont_w[9]):016x}#64] = some (containsWords op, containsBound) := by
  cases op <;> rfl

private theorem decodeOut_dot :
    decodeCompilerOutWire
      [3#64, 1#64, 0#64, 0#64, 5#64, 2#64, 1#64, 0#64, 0#64, 0#64,
       1#64, 1#64, 0#64, 0#64, 1#64, 1#64, 1#64, 0#64, 0#64, 0#64, 13#64,
       {fmt64(dot_packed)}] = some (dotWords, dotBound) := rfl

private theorem decodeOut_first (op : CmpOp) :
    decodeCompilerOutWire
      [1#64, 1#64, 0#64, 0#64, 5#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 10#64,
       0x{sc.pack_u32_pair(first_w[0], first_w[1]):016x}#64,
       0x{sc.pack_u32_pair(first_w[2], first_w[3]):016x}#64,
       BitVec.zeroExtend 64 (encode (cmpBranchInstr op 12#13 false)) ||| 0x{(first_w[5] << 32):016x}#64,
       0x{sc.pack_u32_pair(first_w[6], first_w[7]):016x}#64,
       0x{sc.pack_u32_pair(first_w[8], first_w[9]):016x}#64] = some (firstWords op, firstBound) := by
  cases op <;> rfl

private theorem decodeOut_bsearch :
    decodeCompilerOutWire
      [0#64, 1#64, 5#64, 0#64, 8#64, 0#64, 1#64, 1#64, 0#64, 1#64,
       0#64, 1#64, 4#64, 0#64, 5#64, 0#64, 1#64, 0#64, 0#64, 0#64, 17#64,
       {fmt64(bs_packed)}] = some (bsearchWords, bsearchBound) := rfl
"""


def emit_headers_and_dispatch(asm: sc.Assembler, meta: BuildMeta) -> str:
    pe = asm.labels["err"]
    ptc = asm.labels["tail_check"]
    psa = asm.labels["single_array_header"]
    psb = asm.labels["sa_bounds"]
    psl = asm.labels["single_lin_header"]
    psd = asm.labels["sl_dispatch"]
    p_dot = asm.labels["fam_dot"]
    p_bs = asm.labels["fam_bsearch"]
    p_sc = asm.labels["fam_sum_count"]
    p_ec = asm.labels["fam_ext_contains"]
    p_first = asm.labels["fam_first"]

    sa_chk_code, sa_chk_infos = emit_check_chunk_theorems("sa_hdr", meta.checks["sa_hdr"], 28)
    sl_chk_code, sl_chk_infos = emit_check_chunk_theorems("sl_hdr", meta.checks["sl_hdr"], 28)
    assert len(sa_chk_infos) == 1 and len(sl_chk_infos) == 1
    assert sa_chk_infos[0][2] == psb
    assert sl_chk_infos[0][2] == psd

    return f"""
/-! ## Entry, Shared Tail Check, Single-Array Header, and Length Dispatch -/

{sa_chk_code}
{sl_chk_code}

private inductive EntryTailRes (payload : List Word) (s0 : MachineState) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 14, mem := 5, branch := 6, mulDiv := 0 }}))
      (hfail : ¬ (28 ≤ payload.length ∧
                  payload[0]! = 0#64 ∧
                  (payload[payload.length - 6]!).toNat ≤ 2 ∧
                  1 ≤ (payload[payload.length - 4]!).toNat ∧
                  (payload[payload.length - 4]!).toNat ≤ 65536))
  | dot (steps : Nat) (s' : MachineState) (hlen : payload.length = 42)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot}))
      (htail : TailEnv payload (by omega) s')
      (hcost : s'.cost.le (s0.cost + {{ alu := 13, mem := 5, branch := 6, mulDiv := 0 }}))
  | single (steps : Nat) (s' : MachineState) (hlen : 28 ≤ payload.length) (hne42 : payload.length ≠ 42)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psa}))
      (htail : TailEnv payload hlen s')
      (hcost : s'.cost.le (s0.cost + {{ alu := 13, mem := 5, branch := 6, mulDiv := 0 }}))

private theorem exec_entry_tail (payload : List Word)
    (h1len : 1 ≤ payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    EntryTailRes payload (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) := by
  let s0 := initMachineState compilerWords payload 0#64 0#64 0#64 0#64
  rcases mk_step_reg (by decide) (step_ADDI s0 .x20 .x0 1#12 (by rw [initMachineState_code, initMachineState_pc]; exact hc0)) with ⟨p1, hp1s, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : p1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [h1p, initMachineState_pc]
  have h1c' : p1.code = loadWords CODE_BASE compilerWords := h1c
  rcases mk_step_reg (by decide) (step_ADDI p1 .x21 .x0 2#12 (by rw [h1c', h1p']; exact hc1)) with ⟨p2, hp2s, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : p2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [h2p, h1p']; rfl
  have h2c' : p2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_ADDI p2 .x22 .x0 3#12 (by rw [h2c', h2p']; exact hc2)) with ⟨p3, hp3s, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : p3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [h3p, h2p']; rfl
  have h3c' : p3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI p3 .x23 .x0 4#12 (by rw [h3c', h3p']; exact hc3)) with ⟨p4, hp4s, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : p4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [h4p, h3p']; rfl
  have h4c' : p4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  rcases mk_step_reg (by decide) (step_ADDI p4 .x19 .x0 5#12 (by rw [h4c', h4p']; exact hc4)) with ⟨p5, hp5s, h5p, h5c, h5m, h5co, h5r⟩
  have h5p' : p5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [h5p, h4p']; rfl
  have h5c' : p5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
  rcases mk_step_reg (by decide) (step_ADDI p5 .x26 .x0 6#12 (by rw [h5c', h5p']; exact hc5)) with ⟨p6, hp6s, h6p, h6c, h6m, h6co, h6r⟩
  have h6p' : p6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [h6p, h5p']; rfl
  have h6c' : p6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
  rcases mk_step_reg (by decide) (step_ADDI p6 .x24 .x0 7#12 (by rw [h6c', h6p']; exact hc6)) with ⟨p7, hp7s, h7p, h7c, h7m, h7co, h7r⟩
  have h7p' : p7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [h7p, h6p']; rfl
  have h7c' : p7.code = loadWords CODE_BASE compilerWords := h7c.trans h6c'
  rcases mk_step_reg (by decide) (step_ADDI p7 .x25 .x0 8#12 (by rw [h7c', h7p']; exact hc7)) with ⟨p8, hp8s, h8p, h8c, h8m, h8co, h8r⟩
  have h8p' : p8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [h8p, h7p']; rfl
  have h8c' : p8.code = loadWords CODE_BASE compilerWords := h8c.trans h7c'
  have h8m' : p8.mem = initMemWords IN_BASE payload := h8m.trans (h7m.trans (h6m.trans (h5m.trans (h4m.trans (h3m.trans (h2m.trans h1m))))))
  have hpres8 : ∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x19 → r ≠ .x26 → r ≠ .x24 → r ≠ .x25 → p8.getReg r = s0.getReg r :=
    fun r a b c d e f g h => (reg_ne h8r r h).trans ((reg_ne h7r r g).trans ((reg_ne h6r r f).trans ((reg_ne h5r r e).trans ((reg_ne h4r r d).trans ((reg_ne h3r r c).trans ((reg_ne h2r r b).trans (reg_ne h1r r a)))))))
  have hcore8 : CoreEnv payload p8 := by
    refine ⟨h8c', h8m',
      (hpres8 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (initMachineState_x1 _ _ _ _ _ _),
      (hpres8 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (initMachineState_x10 _ _ _ _ _ _),
      (hpres8 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (initMachineState_x11 _ _ _ _ _ _),
      (hpres8 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (initMachineState_x16 _ _ _ _ _ _),
      (reg_ne h8r .x20 (by decide)).trans ((reg_ne h7r .x20 (by decide)).trans ((reg_ne h6r .x20 (by decide)).trans ((reg_ne h5r .x20 (by decide)).trans ((reg_ne h4r .x20 (by decide)).trans ((reg_ne h3r .x20 (by decide)).trans ((reg_ne h2r .x20 (by decide)).trans ((reg_eq h1r).trans (by rfl)))))))),
      (reg_ne h8r .x21 (by decide)).trans ((reg_ne h7r .x21 (by decide)).trans ((reg_ne h6r .x21 (by decide)).trans ((reg_ne h5r .x21 (by decide)).trans ((reg_ne h4r .x21 (by decide)).trans ((reg_ne h3r .x21 (by decide)).trans ((reg_eq h2r).trans (by rfl))))))),
      (reg_ne h8r .x22 (by decide)).trans ((reg_ne h7r .x22 (by decide)).trans ((reg_ne h6r .x22 (by decide)).trans ((reg_ne h5r .x22 (by decide)).trans ((reg_ne h4r .x22 (by decide)).trans ((reg_eq h3r).trans (by rfl)))))),
      (reg_ne h8r .x23 (by decide)).trans ((reg_ne h7r .x23 (by decide)).trans ((reg_ne h6r .x23 (by decide)).trans ((reg_ne h5r .x23 (by decide)).trans ((reg_eq h4r).trans (by rfl))))),
      (reg_ne h8r .x19 (by decide)).trans ((reg_ne h7r .x19 (by decide)).trans ((reg_ne h6r .x19 (by decide)).trans ((reg_eq h5r).trans (by rfl)))),
      (reg_ne h8r .x26 (by decide)).trans ((reg_ne h7r .x26 (by decide)).trans ((reg_eq h6r).trans (by rfl))),
      (reg_ne h8r .x24 (by decide)).trans ((reg_eq h7r).trans (by rfl)),
      (reg_eq h8r).trans (by rfl)⟩
  have hrun8 : stepN 8 s0 = some p8 := by
    rw [stepN_cons 7 s0 p1 hp1s, stepN_cons 6 p1 p2 hp2s, stepN_cons 5 p2 p3 hp3s, stepN_cons 4 p3 p4 hp4s,
        stepN_cons 3 p4 p5 hp5s, stepN_cons 2 p5 p6 hp6s, stepN_cons 1 p6 p7 hp7s, stepN_cons 0 p7 p8 hp8s, stepN_zero]
  have hco8 : p8.cost = s0.cost + {{ alu := 8, mem := 0, branch := 0, mulDiv := 0 }} := by
    rw [h8co, h7co, h6co, h5co, h4co, h3co, h2co, h1co]; rfl
  -- Check w[0] == 0
  have hchk0 := check_step_reg (idx := 0) (expVal := 0#64) (check_init hcore8 h8p') (by omega) hmax (fun s _ => s.getReg_x0) (by decide) rfl hc8 hc9 (by decide) rfl rfl rfl
  rcases hchk0 with ⟨st0, se, hre, hpe, hx10e, hcoe, hfail⟩ | ⟨st0, s1, hr1, hp1, hcore1, _, hco1, ⟨_, hw0⟩⟩
  · exact .err (8 + st0) se (stepN_trans hrun8 hre) hpe hx10e
      (by rw [hco8, CostVec.add_assoc] at hcoe; exact CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
      (fun ⟨hl, hz, _⟩ => hfail ⟨trivial, by rw [← getElem!_pos payload 0 (by omega)]; exact hz⟩)
  · have hrun_a : stepN (8 + st0) s0 = some s1 := stepN_trans hrun8 hr1
    have hco_a : s1.cost.le (s0.cost + {{ alu := 8, mem := 1, branch := 1, mulDiv := 0 }}) := by
      rw [hco8] at hco1; exact CostVec.le_trans hco1 (by rw [CostVec.add_assoc]; exact CostVec.le_refl _)
    -- Check payload.length >= 28
    rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x0 28#12 (by rw [hcore1.1, hp1]; exact hc10)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
    have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [h2p, hp1]; rfl
    have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans hcore1.1
    have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne h2r .x11 (by decide)).trans hcore1.2.2.2.2.1
    have hx5_2 : s2.getReg .x5 = 28#64 := (reg_eq h2r).trans (by rfl)
    rcases mk_step_pc (step_BLTU s2 .x11 .x5 {sc.fmt_bv(13, (pe - 11) * 4)} (by rw [h2c', h2p']; exact hc11) (by decide) (fun _ => by rw [h2p']; rfl)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
    have hrun_b : stepN ((8 + st0) + 2) s0 = some s3 := stepN_trans hrun_a (by rw [stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero])
    have hco_b : s3.cost.le (s0.cost + {{ alu := 9, mem := 1, branch := 2, mulDiv := 0 }}) := by
      rw [h3co, h2co]; obtain ⟨ha, hm, hb, hd⟩ := hco_a; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    cases hlt28 : BitVec.ult (s2.getReg .x11) (s2.getReg .x5) with
    | true =>
      have hx1_3 : s3.getReg .x1 = HALT_ADDR := (h3r .x1).trans ((reg_ne h2r .x1 (by decide)).trans hcore1.2.2.1)
      rcases exec_err s3 (h3c.trans h2c') (by rw [h3p, hlt28, h2p']; rfl) hx1_3 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err (((8 + st0) + 2) + ste) se (stepN_trans hrun_b hre) hpe hx10e
        (costVec_le_add_le hco_b hcoe ⟨by decide, by decide, by decide, by decide⟩)
        (fun ⟨hl, _⟩ => by rw [hx11_2, hx5_2, bv64_ult_ofNat payload.length 28 hmax (by decide)] at hlt28; have := of_decide_eq_true hlt28; omega)
    | false =>
      have hlen28 : 28 ≤ payload.length := by
        rw [hx11_2, hx5_2, bv64_ult_ofNat payload.length 28 hmax (by decide)] at hlt28; have := of_decide_eq_false hlt28; omega
      have hcore3 : CoreEnv payload s3 := coreEnv_of_pres hcore1 (h3c.trans h2c) (h3m.trans h2m) (fun r h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (h3r r).trans (reg_ne h2r r h5))
      have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc}) := by rw [h3p, hlt28, h2p']; rfl
      -- tail_check: SLLI x27, x11, 3; ADD x27, x10, x27; LD x8, x27, -48; BLTU x21, x8, err
      rcases mk_step_reg (by decide) (step_SLLI s3 .x27 .x11 3#6 (by rw [hcore3.1, h3p']; exact hc{ptc})) with ⟨t1, ht1, ht1p, ht1c, ht1m, ht1co, ht1r⟩
      have ht1p' : t1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 1}) := by rw [ht1p, h3p']; rfl
      have ht1c' : t1.code = loadWords CODE_BASE compilerWords := ht1c.trans hcore3.1
      rcases mk_step_reg (by decide) (step_ADD t1 .x27 .x10 .x27 (by rw [ht1c', ht1p']; exact hc{ptc + 1})) with ⟨t2, ht2, ht2p, ht2c, ht2m, ht2co, ht2r⟩
      have ht2p' : t2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 2}) := by rw [ht2p, ht1p']; rfl
      have ht2c' : t2.code = loadWords CODE_BASE compilerWords := ht2c.trans ht1c'
      have hx27_2 : t2.getReg .x27 = IN_BASE + BitVec.ofNat 64 (8 * payload.length) := by
        rw [reg_eq ht2r, reg_ne ht1r .x10 (by decide), hcore3.2.2.2.1, reg_eq ht1r, hcore3.2.2.2.2.1]
        exact congrArg (IN_BASE + ·) (sll3_mul8 payload.length hmax)
      have ha_tie : t2.getReg .x27 + BitVec.signExtend 64 {sc.fmt_bv(12, -48)} = IN_BASE + BitVec.ofNat 64 (8 * (payload.length - 6)) := by
        rw [hx27_2]; exact ptr_sub_const payload.length 6 _ rfl (by omega) hmax (by decide)
      rcases mk_step_reg (by decide) (step_LD t2 .x8 .x27 {sc.fmt_bv(12, -48)} (by rw [ht2c', ht2p']; exact hc{ptc + 2}) (by rw [ha_tie]; exact inBase_valid_dword (payload.length - 6) (by omega))) with ⟨t3, ht3, ht3p, ht3c, ht3m, ht3co, ht3r⟩
      have ht3p' : t3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 3}) := by rw [ht3p, ht2p']; rfl
      have ht3c' : t3.code = loadWords CODE_BASE compilerWords := ht3c.trans ht2c'
      have hx8_3 : t3.getReg .x8 = payload[payload.length - 6]'(by omega) :=
        (reg_eq ht3r).trans (by rw [ht2m.trans ht1m, hcore3.2.1, ha_tie]; exact readDword_initPureMem payload (payload.length - 6) (by omega) hmax)
      have hx21_3 : t3.getReg .x21 = 2#64 := (reg_ne ht3r .x21 (by decide)).trans ((reg_ne ht2r .x21 (by decide)).trans ((reg_ne ht1r .x21 (by decide)).trans hcore3.2.2.2.2.2.2.2.1))
      rcases mk_step_pc (step_BLTU t3 .x21 .x8 {sc.fmt_bv(13, (pe - (ptc + 3)) * 4)} (by rw [ht3c', ht3p']; exact hc{ptc + 3}) (by decide) (fun _ => by rw [ht3p']; rfl)) with ⟨t4, ht4, ht4p, ht4c, ht4m, ht4co, ht4r⟩
      have hrun_t4 : stepN (((8 + st0) + 2) + 4) s0 = some t4 :=
        stepN_trans hrun_b (by rw [stepN_cons 3 s3 t1 ht1, stepN_cons 2 t1 t2 ht2, stepN_cons 1 t2 t3 ht3, stepN_cons 0 t3 t4 ht4, stepN_zero])
      have hco_t4 : t4.cost.le (s0.cost + {{ alu := 11, mem := 2, branch := 3, mulDiv := 0 }}) := by
        rw [ht4co, ht3co, ht2co, ht1co]; obtain ⟨ha, hm, hb, hd⟩ := hco_b; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases htie_bad : BitVec.ult (t3.getReg .x21) (t3.getReg .x8) with
      | true =>
        have hx1_t4 : t4.getReg .x1 = HALT_ADDR := (ht4r .x1).trans ((reg_ne ht3r .x1 (by decide)).trans ((reg_ne ht2r .x1 (by decide)).trans ((reg_ne ht1r .x1 (by decide)).trans hcore3.2.2.1)))
        rcases exec_err t4 (ht4c.trans ht3c') (by rw [ht4p, htie_bad, ht3p']; rfl) hx1_t4 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
        exact .err ((((8 + st0) + 2) + 4) + ste) se (stepN_trans hrun_t4 hre) hpe hx10e
          (costVec_le_add_le hco_t4 hcoe ⟨by decide, by decide, by decide, by decide⟩)
          (fun ⟨_, _, htle, _⟩ => by rw [hx21_3, hx8_3] at htie_bad; have := of_decide_eq_true htie_bad; rw [getElem!_pos payload (payload.length - 6) (by omega)] at htle; change 2 < _ at this; omega)
      | false =>
        have htie_ok : (payload[payload.length - 6]'(by omega)).toNat ≤ 2 := by
          rw [hx21_3, hx8_3] at htie_bad; have := Nat.le_of_not_lt (of_decide_eq_false htie_bad); exact this
        have ht4p' : t4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 4}) := by rw [ht4p, htie_bad, ht3p']; rfl
        have ht4c' : t4.code = loadWords CODE_BASE compilerWords := ht4c.trans ht3c'
        have ht4m' : t4.mem = initMemWords IN_BASE payload := ht4m.trans (ht3m.trans (ht2m.trans (ht1m.trans hcore3.2.1)))
        have hx27_4 : t4.getReg .x27 = IN_BASE + BitVec.ofNat 64 (8 * payload.length) := (ht4r .x27).trans ((reg_ne ht3r .x27 (by decide)).trans hx27_2)
        have ha_ln : t4.getReg .x27 + BitVec.signExtend 64 {sc.fmt_bv(12, -40)} = IN_BASE + BitVec.ofNat 64 (8 * (payload.length - 5)) := by
          rw [hx27_4]; exact ptr_sub_const payload.length 5 _ rfl (by omega) hmax (by decide)
        rcases mk_step_reg (by decide) (step_LD t4 .x28 .x27 {sc.fmt_bv(12, -40)} (by rw [ht4c', ht4p']; exact hc{ptc + 4}) (by rw [ha_ln]; exact inBase_valid_dword (payload.length - 5) (by omega))) with ⟨t5, ht5, ht5p, ht5c, ht5m, ht5co, ht5r⟩
        have ht5p' : t5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 5}) := by rw [ht5p, ht4p']; rfl
        have ht5c' : t5.code = loadWords CODE_BASE compilerWords := ht5c.trans ht4c'
        have hx27_5 : t5.getReg .x27 = IN_BASE + BitVec.ofNat 64 (8 * payload.length) := (reg_ne ht5r .x27 (by decide)).trans hx27_4
        have ha_ld : t5.getReg .x27 + BitVec.signExtend 64 {sc.fmt_bv(12, -32)} = IN_BASE + BitVec.ofNat 64 (8 * (payload.length - 4)) := by
          rw [hx27_5]; exact ptr_sub_const payload.length 4 _ rfl (by omega) hmax (by decide)
        rcases mk_step_reg (by decide) (step_LD t5 .x29 .x27 {sc.fmt_bv(12, -32)} (by rw [ht5c', ht5p']; exact hc{ptc + 5}) (by rw [ha_ld]; exact inBase_valid_dword (payload.length - 4) (by omega))) with ⟨t6, ht6, ht6p, ht6c, ht6m, ht6co, ht6r⟩
        have ht6p' : t6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 6}) := by rw [ht6p, ht5p']; rfl
        have ht6c' : t6.code = loadWords CODE_BASE compilerWords := ht6c.trans ht5c'
        have hx27_6 : t6.getReg .x27 = IN_BASE + BitVec.ofNat 64 (8 * payload.length) := (reg_ne ht6r .x27 (by decide)).trans hx27_5
        have ha_cn : t6.getReg .x27 + BitVec.signExtend 64 {sc.fmt_bv(12, -8)} = IN_BASE + BitVec.ofNat 64 (8 * (payload.length - 1)) := by
          rw [hx27_6]; exact ptr_sub_const payload.length 1 _ rfl (by omega) hmax (by decide)
        rcases mk_step_reg (by decide) (step_LD t6 .x30 .x27 {sc.fmt_bv(12, -8)} (by rw [ht6c', ht6p']; exact hc{ptc + 6}) (by rw [ha_cn]; exact inBase_valid_dword (payload.length - 1) (by omega))) with ⟨t7, ht7, ht7p, ht7c, ht7m, ht7co, ht7r⟩
        have ht7p' : t7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 7}) := by rw [ht7p, ht6p']; rfl
        have ht7c' : t7.code = loadWords CODE_BASE compilerWords := ht7c.trans ht6c'
        have hx28_7 : t7.getReg .x28 = payload[payload.length - 5]'(by omega) :=
          (reg_ne ht7r .x28 (by decide)).trans ((reg_ne ht6r .x28 (by decide)).trans ((reg_eq ht5r).trans (by rw [ht4m', ha_ln]; exact readDword_initPureMem payload (payload.length - 5) (by omega) hmax)))
        have hx29_7 : t7.getReg .x29 = payload[payload.length - 4]'(by omega) :=
          (reg_ne ht7r .x29 (by decide)).trans ((reg_eq ht6r).trans (by rw [ht5m, ht4m', ha_ld]; exact readDword_initPureMem payload (payload.length - 4) (by omega) hmax))
        have hx30_7 : t7.getReg .x30 = payload[payload.length - 1]'(by omega) :=
          (reg_eq ht7r).trans (by rw [ht6m, ht5m, ht4m', ha_cn]; exact readDword_initPureMem payload (payload.length - 1) (by omega) hmax)
        have hpres_t7 : ∀ r, r ≠ .x27 → r ≠ .x8 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t7.getReg r = s3.getReg r := fun r a b c d e =>
          (reg_ne ht7r r e).trans ((reg_ne ht6r r d).trans ((reg_ne ht5r r c).trans ((ht4r r).trans ((reg_ne ht3r r b).trans ((reg_ne ht2r r a).trans (reg_ne ht1r r a))))))
        rcases mk_step_pc (step_BEQ t7 .x29 .x0 {sc.fmt_bv(13, (pe - (ptc + 7)) * 4)} (by rw [ht7c', ht7p']; exact hc{ptc + 7}) (by decide) (fun _ => by rw [ht7p']; rfl)) with ⟨t8, ht8, ht8p, ht8c, ht8m, ht8co, ht8r⟩
        have hrun_t8 : stepN ((((8 + st0) + 2) + 4) + 4) s0 = some t8 :=
          stepN_trans hrun_t4 (by rw [stepN_cons 3 t4 t5 ht5, stepN_cons 2 t5 t6 ht6, stepN_cons 1 t6 t7 ht7, stepN_cons 0 t7 t8 ht8, stepN_zero])
        have hco_t8 : t8.cost.le (s0.cost + {{ alu := 11, mem := 5, branch := 4, mulDiv := 0 }}) := by
          rw [ht8co, ht7co, ht6co, ht5co]; obtain ⟨ha, hm, hb, hd⟩ := hco_t4; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
        cases hden0 : (t7.getReg .x29 == t7.getReg .x0) with
        | true =>
          have hx1_t8 : t8.getReg .x1 = HALT_ADDR := (ht8r .x1).trans ((hpres_t7 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcore3.2.2.1)
          rcases exec_err t8 (ht8c.trans ht7c') (by rw [ht8p, hden0, ht7p']; rfl) hx1_t8 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
          exact .err (((((8 + st0) + 2) + 4) + 4) + ste) se (stepN_trans hrun_t8 hre) hpe hx10e
            (costVec_le_add_le hco_t8 hcoe ⟨by decide, by decide, by decide, by decide⟩)
            (fun ⟨_, _, _, hd1, _⟩ => by rw [hx29_7, MachineState.getReg_x0] at hden0; rw [getElem!_pos payload (payload.length - 4) (by omega), eq_of_beq hden0] at hd1; exact absurd hd1 (by decide))
        | false =>
          have hden1 : 1 ≤ (payload[payload.length - 4]'(by omega)).toNat :=
            pos_of_ne_zero (fun h => by rw [hx29_7, MachineState.getReg_x0, h] at hden0; exact Bool.noConfusion hden0)
          have ht8p' : t8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 8}) := by rw [ht8p, hden0, ht7p']; rfl
          have ht8c' : t8.code = loadWords CODE_BASE compilerWords := ht8c.trans ht7c'
          rcases mk_step_reg (by decide) (step_LUI t8 .x5 16#20 (by rw [ht8c', ht8p']; exact hc{ptc + 8})) with ⟨t9, ht9, ht9p, ht9c, ht9m, ht9co, ht9r⟩
          have ht9p' : t9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 9}) := by rw [ht9p, ht8p']; rfl
          have ht9c' : t9.code = loadWords CODE_BASE compilerWords := ht9c.trans ht8c'
          have hx5_9 : t9.getReg .x5 = 65536#64 := (reg_eq ht9r).trans (by rfl)
          have hx29_9 : t9.getReg .x29 = payload[payload.length - 4]'(by omega) := (reg_ne ht9r .x29 (by decide)).trans ((ht8r .x29).trans hx29_7)
          rcases mk_step_pc (step_BLTU t9 .x5 .x29 {sc.fmt_bv(13, (pe - (ptc + 9)) * 4)} (by rw [ht9c', ht9p']; exact hc{ptc + 9}) (by decide) (fun _ => by rw [ht9p']; rfl)) with ⟨t10, ht10, ht10p, ht10c, ht10m, ht10co, ht10r⟩
          have hrun_t10 : stepN (((((8 + st0) + 2) + 4) + 4) + 2) s0 = some t10 :=
            stepN_trans hrun_t8 (by rw [stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10, stepN_zero])
          have hco_t10 : t10.cost.le (s0.cost + {{ alu := 12, mem := 5, branch := 5, mulDiv := 0 }}) := by
            rw [ht10co, ht9co]; obtain ⟨ha, hm, hb, hd⟩ := hco_t8; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          cases hdenhi : BitVec.ult (t9.getReg .x5) (t9.getReg .x29) with
          | true =>
            have hx1_t10 : t10.getReg .x1 = HALT_ADDR := (ht10r .x1).trans ((reg_ne ht9r .x1 (by decide)).trans ((ht8r .x1).trans ((hpres_t7 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcore3.2.2.1)))
            rcases exec_err t10 (ht10c.trans ht9c') (by rw [ht10p, hdenhi, ht9p']; rfl) hx1_t10 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
            exact .err ((((((8 + st0) + 2) + 4) + 4) + 2) + ste) se (stepN_trans hrun_t10 hre) hpe hx10e
              (costVec_le_add_le hco_t10 hcoe ⟨by decide, by decide, by decide, by decide⟩)
              (fun ⟨_, _, _, _, hdhi⟩ => by rw [hx5_9, hx29_9] at hdenhi; have := of_decide_eq_true hdenhi; rw [getElem!_pos payload (payload.length - 4) (by omega)] at hdhi; change 65536 < _ at this; omega)
          | false =>
            have hden_le : (payload[payload.length - 4]'(by omega)).toNat ≤ 65536 := by
              rw [hx5_9, hx29_9] at hdenhi; exact Nat.le_of_not_lt (of_decide_eq_false hdenhi)
            have ht10p' : t10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 10}) := by rw [ht10p, hdenhi, ht9p']; rfl
            have ht10c' : t10.code = loadWords CODE_BASE compilerWords := ht10c.trans ht9c'
            rcases mk_step_reg (by decide) (step_ADDI t10 .x5 .x0 42#12 (by rw [ht10c', ht10p']; exact hc{ptc + 10})) with ⟨t11, ht11, ht11p, ht11c, ht11m, ht11co, ht11r⟩
            have ht11p' : t11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptc + 11}) := by rw [ht11p, ht10p']; rfl
            have ht11c' : t11.code = loadWords CODE_BASE compilerWords := ht11c.trans ht10c'
            have hx11_11 : t11.getReg .x11 = BitVec.ofNat 64 payload.length :=
              (reg_ne ht11r .x11 (by decide)).trans ((ht10r .x11).trans ((reg_ne ht9r .x11 (by decide)).trans ((ht8r .x11).trans ((hpres_t7 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcore3.2.2.2.2.1))))
            have hx5_11 : t11.getReg .x5 = 42#64 := (reg_eq ht11r).trans (by rfl)
            rcases mk_step_pc (step_BEQ t11 .x11 .x5 {sc.fmt_bv(13, (p_dot - (ptc + 11)) * 4)} (by rw [ht11c', ht11p']; exact hc{ptc + 11}) (by decide) (fun _ => by rw [ht11p']; rfl)) with ⟨t12, ht12, ht12p, ht12c, ht12m, ht12co, ht12r⟩
            have hrun_t12 : stepN ((((((8 + st0) + 2) + 4) + 4) + 2) + 2) s0 = some t12 :=
              stepN_trans hrun_t10 (by rw [stepN_cons 1 t10 t11 ht11, stepN_cons 0 t11 t12 ht12, stepN_zero])
            have hco_t12 : t12.cost.le (s0.cost + {{ alu := 13, mem := 5, branch := 6, mulDiv := 0 }}) := by
              rw [ht12co, ht11co]; obtain ⟨ha, hm, hb, hd⟩ := hco_t10; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
            have hpres_t12 : ∀ r, r ≠ .x5 → r ≠ .x27 → r ≠ .x8 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t12.getReg r = s3.getReg r :=
              fun r h5 a b c d e => (ht12r r).trans ((reg_ne ht11r r h5).trans ((ht10r r).trans ((reg_ne ht9r r h5).trans ((ht8r r).trans (hpres_t7 r a b c d e)))))
            have hcore12 : CoreEnv payload t12 :=
              coreEnv_of_pres hcore3
                (ht12c.trans (ht11c.trans (ht10c.trans (ht9c.trans (ht8c.trans (ht7c.trans (ht6c.trans (ht5c.trans (ht4c.trans (ht3c.trans (ht2c.trans ht1c)))))))))))
                (ht12m.trans (ht11m.trans (ht10m.trans (ht9m.trans (ht8m.trans (ht7m.trans (ht6m.trans (ht5m.trans (ht4m.trans (ht3m.trans (ht2m.trans ht1m)))))))))))
                (fun r h5 _ _ h8 _ _ _ _ _ _ _ h27 h28 h29 h30 _ => hpres_t12 r h5 h27 h8 h28 h29 h30)
            have htail12 : TailEnv payload hlen28 t12 :=
              ⟨hcore12,
               (ht12r .x27).trans ((reg_ne ht11r .x27 (by decide)).trans ((ht10r .x27).trans ((reg_ne ht9r .x27 (by decide)).trans ((ht8r .x27).trans ((reg_ne ht7r .x27 (by decide)).trans hx27_6))))),
               (ht12r .x8).trans ((reg_ne ht11r .x8 (by decide)).trans ((ht10r .x8).trans ((reg_ne ht9r .x8 (by decide)).trans ((ht8r .x8).trans ((reg_ne ht7r .x8 (by decide)).trans ((reg_ne ht6r .x8 (by decide)).trans ((reg_ne ht5r .x8 (by decide)).trans ((ht4r .x8).trans hx8_3)))))))),
               (ht12r .x28).trans ((reg_ne ht11r .x28 (by decide)).trans ((ht10r .x28).trans ((reg_ne ht9r .x28 (by decide)).trans ((ht8r .x28).trans hx28_7)))),
               (ht12r .x29).trans ((reg_ne ht11r .x29 (by decide)).trans ((ht10r .x29).trans hx29_9)),
               (ht12r .x30).trans ((reg_ne ht11r .x30 (by decide)).trans ((ht10r .x30).trans ((reg_ne ht9r .x30 (by decide)).trans ((ht8r .x30).trans hx30_7)))),
               hw0, htie_ok, hden1, hden_le⟩
            cases h42 : (t11.getReg .x11 == t11.getReg .x5) with
            | true =>
              have hlen42 : payload.length = 42 := by
                rw [hx11_11, hx5_11] at h42
                have h := congrArg BitVec.toNat (eq_of_beq h42)
                rw [bv64_toNat_ofNat_lt payload.length hmax] at h; exact h
              exact .dot _ t12 hlen42 hrun_t12 (by rw [ht12p, h42, ht11p']; rfl) htail12 hco_t12
            | false =>
              have hne42 : payload.length ≠ 42 := by
                intro heq; rw [hx11_11, hx5_11, heq] at h42; exact Bool.noConfusion h42
              exact .single _ t12 hlen28 hne42 hrun_t12 (by rw [ht12p, h42, ht11p']; rfl) htail12 hco_t12

private inductive SingleArrRes (payload : List Word) (hlen : 28 ≤ payload.length) (s0 : MachineState) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 3, mem := 5, branch := 7, mulDiv := 0 }}))
      (hfail : ¬ (payload[1]'(by omega) = 1#64 ∧ payload[5]'(by omega) = 1#64 ∧ payload[6]'(by omega) = 0#64 ∧
                  1 ≤ (payload[2]'(by omega)).toNat ∧ (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat ∧
                  (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN))
  | bsearch (steps : Nat) (s' : MachineState) (hlen76 : payload.length = 76)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs}))
      (htail : TailEnv payload hlen s')
      (hcost : s'.cost.le (s0.cost + {{ alu := 2, mem := 5, branch := 7, mulDiv := 0 }}))
      (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64) (hw6 : payload[6]'(by omega) = 0#64)
      (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
      (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
      (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
  | lin (steps : Nat) (s' : MachineState) (hne76 : payload.length ≠ 76)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psl}))
      (htail : TailEnv payload hlen s')
      (hcost : s'.cost.le (s0.cost + {{ alu := 2, mem := 5, branch := 7, mulDiv := 0 }}))
      (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64) (hw6 : payload[6]'(by omega) = 0#64)
      (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
      (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
      (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)

private theorem exec_single_array_header (payload : List Word) (hlen : 28 ≤ payload.length)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload hlen s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psa})) :
    SingleArrRes payload hlen s0 := by
  rcases exec_sa_hdr_chk0 payload hlen hmax s0 htail.1 hpc with
    ⟨st0, se, hre, hpe, hx10e, hcoe, hfail⟩ | ⟨st0, s1, hr1, hp1, hcore1, hpres1, hco1, ⟨⟨⟨_, hw1⟩, hw5⟩, hw6⟩⟩
  · exact .err st0 se hre hpe hx10e
      (CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
      (fun ⟨a, b, c, _⟩ => hfail ⟨⟨⟨trivial, a⟩, b⟩, c⟩)
  · have htail1 : TailEnv payload hlen s1 := tailEnv_of_x6_pres htail (hcore1.1.trans htail.1.1.symm) (hcore1.2.1.trans htail.1.2.1.symm) hpres1
    have ha2 : s1.getReg .x10 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * 2) := by rw [hcore1.2.2.2.1]; rfl
    rcases mk_step_reg (by decide) (step_LD s1 .x5 .x10 16#12 (by rw [hcore1.1, hp1]; exact hc{psb})
      (by rw [ha2]; exact inBase_valid_dword 2 (by decide))) with ⟨b1, hb1, hb1p, hb1c, hb1m, hb1co, hb1r⟩
    have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 1}) := by rw [hb1p, hp1]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcore1.1
    have hx5_1 : b1.getReg .x5 = payload[2]'(by omega) := (reg_eq hb1r).trans (by rw [hcore1.2.1, ha2]; exact readDword_initPureMem payload 2 (by omega) hmax)
    have ha3 : b1.getReg .x10 + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * 3) := by rw [reg_ne hb1r .x10 (by decide), hcore1.2.2.2.1]; rfl
    rcases mk_step_reg (by decide) (step_LD b1 .x6 .x10 24#12 (by rw [hb1c', hb1p']; exact hc{psb + 1})
      (by rw [ha3]; exact inBase_valid_dword 3 (by decide))) with ⟨b2, hb2, hb2p, hb2c, hb2m, hb2co, hb2r⟩
    have hb2p' : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 2}) := by rw [hb2p, hb1p']; rfl
    have hb2c' : b2.code = loadWords CODE_BASE compilerWords := hb2c.trans hb1c'
    have hx5_2 : b2.getReg .x5 = payload[2]'(by omega) := (reg_ne hb2r .x5 (by decide)).trans hx5_1
    have hx6_2 : b2.getReg .x6 = payload[3]'(by omega) := (reg_eq hb2r).trans (by rw [hb1m, hcore1.2.1, ha3]; exact readDword_initPureMem payload 3 (by omega) hmax)
    rcases mk_step_pc (step_BEQ b2 .x5 .x0 {sc.fmt_bv(13, (pe - (psb + 2)) * 4)} (by rw [hb2c', hb2p']; exact hc{psb + 2}) (by decide) (fun _ => by rw [hb2p']; rfl)) with ⟨b3, hb3, hb3p, hb3c, hb3m, hb3co, hb3r⟩
    have hrun3 : stepN (st0 + 3) s0 = some b3 := stepN_trans hr1 (by rw [stepN_cons 2 s1 b1 hb1, stepN_cons 1 b1 b2 hb2, stepN_cons 0 b2 b3 hb3, stepN_zero])
    have hco3 : b3.cost.le (s0.cost + {{ alu := 0, mem := 5, branch := 4, mulDiv := 0 }}) := by
      rw [hb3co, hb2co, hb1co]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    cases hmin0 : (b2.getReg .x5 == b2.getReg .x0) with
    | true =>
      have hx1_3 : b3.getReg .x1 = HALT_ADDR := (hb3r .x1).trans ((reg_ne hb2r .x1 (by decide)).trans ((reg_ne hb1r .x1 (by decide)).trans hcore1.2.2.1))
      rcases exec_err b3 (hb3c.trans hb2c') (by rw [hb3p, hmin0, hb2p']; rfl) hx1_3 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err ((st0 + 3) + ste) se (stepN_trans hrun3 hre) hpe hx10e
        (costVec_le_add_le hco3 hcoe ⟨by decide, by decide, by decide, by decide⟩)
        (fun ⟨_, _, _, h1m, _⟩ => by rw [hx5_2, MachineState.getReg_x0] at hmin0; rw [eq_of_beq hmin0] at h1m; exact absurd h1m (by decide))
    | false =>
      have h1min : 1 ≤ (payload[2]'(by omega)).toNat := pos_of_ne_zero (fun h => by rw [hx5_2, MachineState.getReg_x0, h] at hmin0; exact Bool.noConfusion hmin0)
      have hb3p' : b3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 3}) := by rw [hb3p, hmin0, hb2p']; rfl
      have hb3c' : b3.code = loadWords CODE_BASE compilerWords := hb3c.trans hb2c'
      rcases mk_step_pc (step_BLTU b3 .x6 .x5 {sc.fmt_bv(13, (pe - (psb + 3)) * 4)} (by rw [hb3c', hb3p']; exact hc{psb + 3}) (by decide) (fun _ => by rw [hb3p']; rfl)) with ⟨b4, hb4, hb4p, hb4c, hb4m, hb4co, hb4r⟩
      have hrun4 : stepN ((st0 + 3) + 1) s0 = some b4 := stepN_trans hrun3 (by rw [stepN_one]; exact hb4)
      have hco4 : b4.cost.le (s0.cost + {{ alu := 0, mem := 5, branch := 5, mulDiv := 0 }}) := by
        rw [hb4co]; obtain ⟨ha, hm, hb, hd⟩ := hco3; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases hgt : BitVec.ult (b3.getReg .x6) (b3.getReg .x5) with
      | true =>
        have hx1_4 : b4.getReg .x1 = HALT_ADDR := (hb4r .x1).trans ((hb3r .x1).trans ((reg_ne hb2r .x1 (by decide)).trans ((reg_ne hb1r .x1 (by decide)).trans hcore1.2.2.1)))
        rcases exec_err b4 (hb4c.trans hb3c') (by rw [hb4p, hgt, hb3p']; rfl) hx1_4 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
        exact .err (((st0 + 3) + 1) + ste) se (stepN_trans hrun4 hre) hpe hx10e
          (costVec_le_add_le hco4 hcoe ⟨by decide, by decide, by decide, by decide⟩)
          (fun ⟨_, _, _, _, hle, _⟩ => by rw [hb3r .x6, hb3r .x5, hx6_2, hx5_2] at hgt; have := of_decide_eq_true hgt; omega)
      | false =>
        have hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by
          rw [hb3r .x6, hb3r .x5, hx6_2, hx5_2] at hgt; exact Nat.le_of_not_lt (of_decide_eq_false hgt)
        have hb4p' : b4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 4}) := by rw [hb4p, hgt, hb3p']; rfl
        have hb4c' : b4.code = loadWords CODE_BASE compilerWords := hb4c.trans hb3c'
        rcases mk_step_reg (by decide) (step_ADDI b4 .x7 .x0 1024#12 (by rw [hb4c', hb4p']; exact hc{psb + 4})) with ⟨b5, hb5, hb5p, hb5c, hb5m, hb5co, hb5r⟩
        have hb5p' : b5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 5}) := by rw [hb5p, hb4p']; rfl
        have hb5c' : b5.code = loadWords CODE_BASE compilerWords := hb5c.trans hb4c'
        have hx7_5 : b5.getReg .x7 = 1024#64 := (reg_eq hb5r).trans (by rfl)
        have hx6_5 : b5.getReg .x6 = payload[3]'(by omega) := (reg_ne hb5r .x6 (by decide)).trans ((hb4r .x6).trans ((hb3r .x6).trans hx6_2))
        rcases mk_step_pc (step_BLTU b5 .x7 .x6 {sc.fmt_bv(13, (pe - (psb + 5)) * 4)} (by rw [hb5c', hb5p']; exact hc{psb + 5}) (by decide) (fun _ => by rw [hb5p']; rfl)) with ⟨b6, hb6, hb6p, hb6c, hb6m, hb6co, hb6r⟩
        have hrun6 : stepN (((st0 + 3) + 1) + 2) s0 = some b6 := stepN_trans hrun4 (by rw [stepN_cons 1 b4 b5 hb5, stepN_cons 0 b5 b6 hb6, stepN_zero])
        have hco6 : b6.cost.le (s0.cost + {{ alu := 1, mem := 5, branch := 6, mulDiv := 0 }}) := by
          rw [hb6co, hb5co]; obtain ⟨ha, hm, hb, hd⟩ := hco4; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
        cases hhi : BitVec.ult (b5.getReg .x7) (b5.getReg .x6) with
        | true =>
          have hx1_6 : b6.getReg .x1 = HALT_ADDR := (hb6r .x1).trans ((reg_ne hb5r .x1 (by decide)).trans ((hb4r .x1).trans ((hb3r .x1).trans ((reg_ne hb2r .x1 (by decide)).trans ((reg_ne hb1r .x1 (by decide)).trans hcore1.2.2.1)))))
          rcases exec_err b6 (hb6c.trans hb5c') (by rw [hb6p, hhi, hb5p']; rfl) hx1_6 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
          exact .err ((((st0 + 3) + 1) + 2) + ste) se (stepN_trans hrun6 hre) hpe hx10e
            (costVec_le_add_le hco6 hcoe ⟨by decide, by decide, by decide, by decide⟩)
            (fun ⟨_, _, _, _, _, hm⟩ => by rw [hx7_5, hx6_5] at hhi; have := of_decide_eq_true hhi; change 1024 < _ at this; unfold MAX_ARRAY_LEN at hm; omega)
        | false =>
          have hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN := by
            rw [hx7_5, hx6_5] at hhi; exact Nat.le_of_not_lt (of_decide_eq_false hhi)
          have hb6p' : b6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 6}) := by rw [hb6p, hhi, hb5p']; rfl
          have hb6c' : b6.code = loadWords CODE_BASE compilerWords := hb6c.trans hb5c'
          rcases mk_step_reg (by decide) (step_ADDI b6 .x5 .x0 76#12 (by rw [hb6c', hb6p']; exact hc{psb + 6})) with ⟨b7, hb7, hb7p, hb7c, hb7m, hb7co, hb7r⟩
          have hb7p' : b7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psb + 7}) := by rw [hb7p, hb6p']; rfl
          have hb7c' : b7.code = loadWords CODE_BASE compilerWords := hb7c.trans hb6c'
          have hpres7 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → b7.getReg r = s1.getReg r := fun r h5 h6 h7 =>
            (reg_ne hb7r r h5).trans ((hb6r r).trans ((reg_ne hb5r r h7).trans ((hb4r r).trans ((hb3r r).trans ((reg_ne hb2r r h6).trans (reg_ne hb1r r h5))))))
          have hx11_7 : b7.getReg .x11 = BitVec.ofNat 64 payload.length := (hpres7 .x11 (by decide) (by decide) (by decide)).trans hcore1.2.2.2.2.1
          have hx5_7 : b7.getReg .x5 = 76#64 := (reg_eq hb7r).trans (by rfl)
          rcases mk_step_pc (step_BEQ b7 .x11 .x5 {sc.fmt_bv(13, (p_bs - (psb + 7)) * 4)} (by rw [hb7c', hb7p']; exact hc{psb + 7}) (by decide) (fun _ => by rw [hb7p']; rfl)) with ⟨b8, hb8, hb8p, hb8c, hb8m, hb8co, hb8r⟩
          have hrun8 : stepN ((((st0 + 3) + 1) + 2) + 2) s0 = some b8 := stepN_trans hrun6 (by rw [stepN_cons 1 b6 b7 hb7, stepN_cons 0 b7 b8 hb8, stepN_zero])
          have hco8 : b8.cost.le (s0.cost + {{ alu := 2, mem := 5, branch := 7, mulDiv := 0 }}) := by
            rw [hb8co, hb7co]; obtain ⟨ha, hm, hb, hd⟩ := hco6; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          have hpres8 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → b8.getReg r = s1.getReg r := fun r h5 h6 h7 => (hb8r r).trans (hpres7 r h5 h6 h7)
          have htail8 : TailEnv payload hlen b8 := by
            rcases htail1 with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
            refine ⟨coreEnv_of_pres hc (hb8c.trans (hb7c.trans (hb6c.trans (hb5c.trans (hb4c.trans (hb3c.trans (hb2c.trans hb1c)))))))
              (hb8m.trans (hb7m.trans (hb6m.trans (hb5m.trans (hb4m.trans (hb3m.trans (hb2m.trans hb1m)))))))
              (fun r h5 h6 h7 _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres8 r h5 h6 h7),
              (hpres8 .x27 (by decide) (by decide) (by decide)).trans hx27,
              (hpres8 .x8 (by decide) (by decide) (by decide)).trans hx8,
              (hpres8 .x28 (by decide) (by decide) (by decide)).trans hx28,
              (hpres8 .x29 (by decide) (by decide) (by decide)).trans hx29,
              (hpres8 .x30 (by decide) (by decide) (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩
          cases h76 : (b7.getReg .x11 == b7.getReg .x5) with
          | true =>
            have hlen76 : payload.length = 76 := by
              rw [hx11_7, hx5_7] at h76
              have h := congrArg BitVec.toNat (eq_of_beq h76)
              rw [bv64_toNat_ofNat_lt payload.length hmax] at h; exact h
            exact .bsearch _ b8 hlen76 hrun8 (by rw [hb8p, h76, hb7p']; rfl) htail8 hco8 hw1 hw5 hw6 h1min hlemm hmaxm
          | false =>
            have hne76 : payload.length ≠ 76 := fun heq => by rw [hx11_7, hx5_7, heq] at h76; exact Bool.noConfusion h76
            exact .lin _ b8 hne76 hrun8 (by rw [hb8p, h76, hb7p']; rfl) htail8 hco8 hw1 hw5 hw6 h1min hlemm hmaxm

private inductive SingleLinRes (payload : List Word) (hlen : 28 ≤ payload.length) (s0 : MachineState) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 6, mem := 1, branch := 7, mulDiv := 0 }}))
      (hfail : ¬ (payload[7]'(by omega) = 0#64 ∧
                  (payload.length = 28 ∨ payload.length = 32 ∨ payload.length = 36 ∨ payload.length = 41 ∨ payload.length = 65)))
  | sumCount (steps : Nat) (s' : MachineState) (hl : payload.length = 28 ∨ payload.length = 32)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sc}))
      (htail : TailEnv payload hlen s') (hw7 : payload[7]'(by omega) = 0#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 2, mem := 1, branch := 3, mulDiv := 0 }}))
  | extContains (steps : Nat) (s' : MachineState) (hl : payload.length = 36 ∨ payload.length = 41)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ec}))
      (htail : TailEnv payload hlen s') (hw7 : payload[7]'(by omega) = 0#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 4, mem := 1, branch := 5, mulDiv := 0 }}))
  | first (steps : Nat) (s' : MachineState) (hl : payload.length = 65)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_first}))
      (htail : TailEnv payload hlen s') (hw7 : payload[7]'(by omega) = 0#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 5, mem := 1, branch := 6, mulDiv := 0 }}))

private theorem exec_single_lin_header (payload : List Word) (hlen : 28 ≤ payload.length)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload hlen s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psl})) :
    SingleLinRes payload hlen s0 := by
  rcases exec_sl_hdr_chk0 payload hlen hmax s0 htail.1 hpc with
    ⟨st0, se, hre, hpe, hx10e, hcoe, hfail⟩ | ⟨st0, s1, hr1, hp1, hcore1, hpres1, hco1, ⟨_, hw7⟩⟩
  · exact .err st0 se hre hpe hx10e
      (CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
      (fun ⟨h7, _⟩ => hfail ⟨trivial, h7⟩)
  · have htail1 : TailEnv payload hlen s1 := tailEnv_of_x6_pres htail (hcore1.1.trans htail.1.1.symm) (hcore1.2.1.trans htail.1.2.1.symm) hpres1
    have hstep_cmp : ∀ (s : MachineState) (p tgt : Nat) (k : Nat) (off : BitVec 13) (hkt : k < 2048)
        (ht : TailEnv payload hlen s) (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * p))
        (h1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * p)) = some (encode (.ADDI .x5 .x0 (BitVec.ofNat 12 k))))
        (h2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (p + 1))) = some (encode (.BEQ .x11 .x5 off)))
        (he : off.toNat % 2 = 0)
        (hp1' : CODE_BASE + BitVec.ofNat 64 (4 * p) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (p + 1)))
        (hp2' : CODE_BASE + BitVec.ofNat 64 (4 * (p + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (p + 2)))
        (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * (p + 1))) + BitVec.signExtend 64 off = CODE_BASE + BitVec.ofNat 64 (4 * tgt))
        (hal : isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * tgt)) = true)
        (himm : BitVec.signExtend 64 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k),
        ∃ s', stepN 2 s = some s' ∧ TailEnv payload hlen s' ∧
          s'.cost = s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} ∧
          ((payload.length = k ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * tgt)) ∨
           (payload.length ≠ k ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (p + 2)))) := by
      intro s p tgt k off hkt ht hp h1 h2 he hp1' hp2' htgt hal himm
      rcases mk_step_reg (by decide) (step_ADDI s .x5 .x0 (BitVec.ofNat 12 k) (by rw [ht.1.1, hp]; exact h1)) with ⟨sa, hsa, hap, hac, ham, haco, har⟩
      have hap' : sa.pc = CODE_BASE + BitVec.ofNat 64 (4 * (p + 1)) := by rw [hap, hp, hp1']
      have hac' : sa.code = loadWords CODE_BASE compilerWords := hac.trans ht.1.1
      have hx11a : sa.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne har .x11 (by decide)).trans ht.1.2.2.2.2.1
      have hx5a : sa.getReg .x5 = BitVec.ofNat 64 k := (reg_eq har).trans (by rw [MachineState.getReg_x0, BitVec.zero_add, himm])
      rcases mk_step_pc (step_BEQ sa .x11 .x5 off (by rw [hac', hap']; exact h2) he (fun _ => by rw [hap', htgt]; exact hal)) with ⟨sb, hsb, hbp, hbc, hbm, hbco, hbr⟩
      have hpres : ∀ r, r ≠ .x5 → sb.getReg r = s.getReg r := fun r hr5 => (hbr r).trans (reg_ne har r hr5)
      have htb : TailEnv payload hlen sb := by
        rcases ht with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
        refine ⟨coreEnv_of_pres hc (hbc.trans hac) (hbm.trans ham) (fun r h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres r h5),
          (hpres .x27 (by decide)).trans hx27, (hpres .x8 (by decide)).trans hx8, (hpres .x28 (by decide)).trans hx28,
          (hpres .x29 (by decide)).trans hx29, (hpres .x30 (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩
      refine ⟨sb, by rw [stepN_cons 1 s sa hsa, stepN_cons 0 sa sb hsb, stepN_zero], htb, by rw [hbco, haco, CostVec.add_assoc]; rfl, ?_⟩
      cases hq : (sa.getReg .x11 == sa.getReg .x5) with
      | true =>
        have hl : payload.length = k := by
          rw [hx11a, hx5a] at hq
          have h := congrArg BitVec.toNat (eq_of_beq hq)
          rw [bv64_toNat_ofNat_lt payload.length hmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
        exact Or.inl ⟨hl, by rw [hbp, hq, hap', htgt]; rfl⟩
      | false =>
        have hne : payload.length ≠ k := fun heq => by rw [hx11a, hx5a, heq, beq_self_eq_true] at hq; exact Bool.noConfusion hq
        exact Or.inr ⟨hne, by rw [hbp, hq, hap', hp2']; rfl⟩
    obtain ⟨d1, hd1, ht1, hc1, ⟨h28, hp28⟩ | ⟨hne28, hpd1⟩⟩ :=
      hstep_cmp s1 {psd} {p_sc} 28 _ (by decide) htail1 hp1 hc{psd} hc{psd + 1} (by decide) rfl rfl rfl rfl rfl
    · exact .sumCount _ d1 (Or.inl h28) (stepN_trans hr1 hd1) hp28 ht1 hw7
        (by rw [hc1]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
    · obtain ⟨d2, hd2, ht2, hc2, ⟨h32, hp32⟩ | ⟨hne32, hpd2⟩⟩ :=
        hstep_cmp d1 {psd + 2} {p_sc} 32 _ (by decide) ht1 hpd1 hc{psd + 2} hc{psd + 3} (by decide) rfl rfl rfl rfl rfl
      · exact .sumCount _ d2 (Or.inr h32) (stepN_trans (stepN_trans hr1 hd1) hd2) hp32 ht2 hw7
          (by rw [hc2, hc1]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
      · obtain ⟨d3, hd3, ht3, hc3, ⟨h36, hp36⟩ | ⟨hne36, hpd3⟩⟩ :=
          hstep_cmp d2 {psd + 4} {p_ec} 36 _ (by decide) ht2 hpd2 hc{psd + 4} hc{psd + 5} (by decide) rfl rfl rfl rfl rfl
        · exact .extContains _ d3 (Or.inl h36) (stepN_trans (stepN_trans (stepN_trans hr1 hd1) hd2) hd3) hp36 ht3 hw7
            (by rw [hc3, hc2, hc1]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
        · obtain ⟨d4, hd4, ht4, hc4, ⟨h41, hp41⟩ | ⟨hne41, hpd4⟩⟩ :=
            hstep_cmp d3 {psd + 6} {p_ec} 41 _ (by decide) ht3 hpd3 hc{psd + 6} hc{psd + 7} (by decide) rfl rfl rfl rfl rfl
          · exact .extContains _ d4 (Or.inr h41) (stepN_trans (stepN_trans (stepN_trans (stepN_trans hr1 hd1) hd2) hd3) hd4) hp41 ht4 hw7
              (by rw [hc4, hc3, hc2, hc1]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
          · -- ADDI x5, x0, 65; BNE x11, x5, err
            rcases mk_step_reg (by decide) (step_ADDI d4 .x5 .x0 65#12 (by rw [ht4.1.1, hpd4]; exact hc{psd + 8})) with ⟨d5, hd5, hd5p, hd5c, hd5m, hd5co, hd5r⟩
            have hd5p' : d5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {psd + 9}) := by rw [hd5p, hpd4]; rfl
            have hd5c' : d5.code = loadWords CODE_BASE compilerWords := hd5c.trans ht4.1.1
            have hx11_5 : d5.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne hd5r .x11 (by decide)).trans ht4.1.2.2.2.2.1
            have hx5_5 : d5.getReg .x5 = 65#64 := (reg_eq hd5r).trans (by rfl)
            rcases mk_step_pc (step_BNE d5 .x11 .x5 {sc.fmt_bv(13, (pe - (psd + 9)) * 4)} (by rw [hd5c', hd5p']; exact hc{psd + 9}) (by decide) (fun _ => by rw [hd5p']; rfl)) with ⟨d6, hd6, hd6p, hd6c, hd6m, hd6co, hd6r⟩
            have hrun6 : stepN ((((((st0 + 2) + 2) + 2) + 2) + 2)) s0 = some d6 :=
              stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hr1 hd1) hd2) hd3) hd4)
                (by rw [stepN_cons 1 d4 d5 hd5, stepN_cons 0 d5 d6 hd6, stepN_zero])
            have hco6 : d6.cost.le (s0.cost + {{ alu := 5, mem := 1, branch := 6, mulDiv := 0 }}) := by
              rw [hd6co, hd5co, hc4, hc3, hc2, hc1]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
            cases h65 : (d5.getReg .x11 != d5.getReg .x5) with
            | true =>
              have hx1_6 : d6.getReg .x1 = HALT_ADDR := (hd6r .x1).trans ((reg_ne hd5r .x1 (by decide)).trans ht4.1.2.2.1)
              rcases exec_err d6 (hd6c.trans hd5c') (by rw [hd6p, h65, hd5p']; rfl) hx1_6 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
              exact .err _ se (stepN_trans hrun6 hre) hpe hx10e
                (costVec_le_add_le hco6 hcoe ⟨by decide, by decide, by decide, by decide⟩)
                (fun ⟨_, hlen_cases⟩ => by
                  rcases hlen_cases with h | h | h | h | h
                  · exact hne28 h
                  · exact hne32 h
                  · exact hne36 h
                  · exact hne41 h
                  · rw [hx11_5, hx5_5, h] at h65; exact Bool.noConfusion h65)
            | false =>
              have hlen65 : payload.length = 65 := by
                rw [hx11_5, hx5_5] at h65
                have heq : BitVec.ofNat 64 payload.length = 65#64 := by simpa [bne] using h65
                have h := congrArg BitVec.toNat heq
                rw [bv64_toNat_ofNat_lt payload.length hmax] at h; exact h
              have hpres6 : ∀ r, r ≠ .x5 → d6.getReg r = d4.getReg r := fun r hr5 => (hd6r r).trans (reg_ne hd5r r hr5)
              have htail6 : TailEnv payload hlen d6 := by
                rcases ht4 with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
                refine ⟨coreEnv_of_pres hc (hd6c.trans hd5c) (hd6m.trans hd5m) (fun r h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres6 r h5),
                  (hpres6 .x27 (by decide)).trans hx27, (hpres6 .x8 (by decide)).trans hx8, (hpres6 .x28 (by decide)).trans hx28,
                  (hpres6 .x29 (by decide)).trans hx29, (hpres6 .x30 (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩
              exact .first _ d6 hlen65 hrun6 (by rw [hd6p, h65, hd5p']; rfl) htail6 hw7 hco6
"""


def emit_after_cmp_emitters(asm: sc.Assembler, meta: BuildMeta) -> str:
    p_cd = asm.labels["cmp_dispatch"]
    p_ef = asm.labels["emit_first"]
    p_efb = asm.labels["emit_first_body"]
    p_efa = asm.labels["emit_first_args"]
    p_ec = asm.labels["emit_contains"]
    p_ecb = asm.labels["emit_contains_body"]
    p_eca = asm.labels["emit_contains_args"]
    p_ek = asm.labels["emit_count"]
    p_ekb = asm.labels["emit_count_body"]
    p_eka = asm.labels["emit_count_args"]
    p_slcr = asm.labels["emit_single_lin_cost_ret"]

    first_lines, first_last = emit_emit_lines(meta.emits["first"])
    cont_lines, cont_last = emit_emit_lines(meta.emits["contains"])
    cnt_lines, cnt_last = emit_emit_lines(meta.emits["count"])

    first_w = sc.target_first_words(0)
    cont_w = sc.target_contains_words(0)
    cnt_w = sc.target_count_words(0)

    return f"""
/-! ## Post-`select_cmp_base` Target Emitters (`FirstIndex`, `Contains`, `CountPred`) -/

private theorem exec_emit_first_after_sel (s0 : MachineState) (op : CmpOp)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx11 : s0.getReg .x11 = 65#64)
    (hx16 : s0.getReg .x16 = OUT_BASE) (hx20 : s0.getReg .x20 = 1#64)
    (hx18 : s0.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false))) :
    EmitDone s0 26
      [1#64, 1#64, 0#64, 0#64, 5#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 10#64,
       0x{sc.pack_u32_pair(first_w[0], first_w[1]):016x}#64,
       0x{sc.pack_u32_pair(first_w[2], first_w[3]):016x}#64,
       BitVec.zeroExtend 64 (encode (cmpBranchInstr op 12#13 false)) ||| 0x{(first_w[5] << 32):016x}#64,
       0x{sc.pack_u32_pair(first_w[6], first_w[7]):016x}#64,
       0x{sc.pack_u32_pair(first_w[8], first_w[9]):016x}#64] 45 26 4 := by
  rcases mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 32#12 (by rw [hcode, hpc]; exact hc{p_cd})) with ⟨d1, hd1, hd1p, hd1c, _, hd1co, hd1r⟩
  have hd1p' : d1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 1}) := by rw [hd1p, hpc]; rfl
  have hd1c' : d1.code = loadWords CODE_BASE compilerWords := hd1c.trans hcode
  rcases mk_step_pc (step_BEQ d1 .x11 .x5 {sc.fmt_bv(13, (p_ek - (p_cd + 1)) * 4)} (by rw [hd1c', hd1p']; exact hc{p_cd + 1}) (by decide) (fun _ => by rw [hd1p']; rfl)) with ⟨d2, hd2, hd2p, hd2c, _, hd2co, hd2r⟩
  have hd2p' : d2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 2}) := by rw [hd2p, reg_ne hd1r .x11 (by decide), hx11, reg_eq hd1r, hd1p']; rfl
  have hd2c' : d2.code = loadWords CODE_BASE compilerWords := hd2c.trans hd1c'
  rcases mk_step_reg (by decide) (step_ADDI d2 .x5 .x0 41#12 (by rw [hd2c', hd2p']; exact hc{p_cd + 2})) with ⟨d3, hd3, hd3p, hd3c, _, hd3co, hd3r⟩
  have hd3p' : d3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 3}) := by rw [hd3p, hd2p']; rfl
  have hd3c' : d3.code = loadWords CODE_BASE compilerWords := hd3c.trans hd2c'
  rcases mk_step_pc (step_BEQ d3 .x11 .x5 {sc.fmt_bv(13, (p_ec - (p_cd + 3)) * 4)} (by rw [hd3c', hd3p']; exact hc{p_cd + 3}) (by decide) (fun _ => by rw [hd3p']; rfl)) with ⟨d4, hd4, hd4p, hd4c, _, hd4co, hd4r⟩
  have hd4p' : d4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ef}) := by rw [hd4p, reg_ne hd3r .x11 (by decide), hd2r .x11, reg_ne hd1r .x11 (by decide), hx11, reg_eq hd3r, hd3p']; rfl
  have hd4c' : d4.code = loadWords CODE_BASE compilerWords := hd4c.trans hd3c'
  rcases mk_step_reg (by decide) (step_ADDI d4 .x5 .x0 0x600#12 (by rw [hd4c', hd4p']; exact hc{p_ef})) with ⟨d5, hd5, hd5p, hd5c, _, hd5co, hd5r⟩
  have hd5p' : d5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ef + 1}) := by rw [hd5p, hd4p']; rfl
  have hd5c' : d5.code = loadWords CODE_BASE compilerWords := hd5c.trans hd4c'
  rcases mk_step_reg (by decide) (step_OR d5 .x18 .x18 .x5 (by rw [hd5c', hd5p']; exact hc{p_ef + 1})) with ⟨d6, hd6, hd6p, hd6c, _, hd6co, hd6r⟩
  have hd6p' : d6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efb}) := by rw [hd6p, hd5p']; rfl
  have hd6c' : d6.code = loadWords CODE_BASE compilerWords := hd6c.trans hd5c'
  have hpres6 : ∀ r, r ≠ .x5 → r ≠ .x18 → d6.getReg r = s0.getReg r := fun r h5 h18 =>
    (reg_ne hd6r r h18).trans ((reg_ne hd5r r h5).trans ((hd4r r).trans ((reg_ne hd3r r h5).trans ((hd2r r).trans (reg_ne hd1r r h5)))))
  have hx18_6 : d6.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 12#13 false)) := by
    rw [reg_eq hd6r, reg_ne hd5r .x18 (by decide), hd4r .x18, reg_ne hd3r .x18 (by decide), hd2r .x18, reg_ne hd1r .x18 (by decide), hx18, reg_eq hd5r]
    exact cmpBranch_first_alg op
  have hrun6 : stepN 6 s0 = some d6 := by
    rw [stepN_cons 5 s0 d1 hd1, stepN_cons 4 d1 d2 hd2, stepN_cons 3 d2 d3 hd3, stepN_cons 2 d3 d4 hd4, stepN_cons 1 d4 d5 hd5, stepN_cons 0 d5 d6 hd6, stepN_zero]
  have hco6 : d6.cost = s0.cost + {{ alu := 4, mem := 0, branch := 2, mulDiv := 0 }} := by
    rw [hd6co, hd5co, hd4co, hd3co, hd2co, hd1co]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega)
  have hinit := emit_init d6 (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 12#13 false))) {p_efb} 26 hd6p' hd6c'
    ((hpres6 .x1 (by decide) (by decide)).trans hx1) ((hpres6 .x16 (by decide) (by decide)).trans hx16) hx18_6 ((hpres6 .x20 (by decide) (by decide)).trans hx20)
{chr(10).join(first_lines)}
  rcases {first_last} with ⟨st_e, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
  rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 10#12 (by rw [hce, hpe]; exact hc{p_efa})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
  have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efa + 1}) := by rw [ha1p, hpe]; rfl
  have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
  rcases mk_step_reg (by decide) (step_ADDI a1 .x11 .x0 26#12 (by rw [ha1c', ha1p']; exact hc{p_efa + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
  have ha2p' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efa + 2}) := by rw [ha2p, ha1p']; rfl
  have ha2c' : a2.code = loadWords CODE_BASE compilerWords := ha2c.trans ha1c'
  rcases mk_step_reg (by decide) (step_ADDI a2 .x5 .x0 1#12 (by rw [ha2c', ha2p']; exact hc{p_efa + 2})) with ⟨a3, ha3, ha3p, ha3c, ha3m, ha3co, ha3r⟩
  have ha3p' : a3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efa + 3}) := by rw [ha3p, ha2p']; rfl
  have ha3c' : a3.code = loadWords CODE_BASE compilerWords := ha3c.trans ha2c'
  rcases mk_step_reg (by decide) (step_ADDI a3 .x7 .x0 5#12 (by rw [ha3c', ha3p']; exact hc{p_efa + 3})) with ⟨a4, ha4, ha4p, ha4c, ha4m, ha4co, ha4r⟩
  have ha4p' : a4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efa + 4}) := by rw [ha4p, ha3p']; rfl
  have ha4c' : a4.code = loadWords CODE_BASE compilerWords := ha4c.trans ha3c'
  rcases mk_step_reg (by decide) (step_ADDI a4 .x13 .x0 2#12 (by rw [ha4c', ha4p']; exact hc{p_efa + 4})) with ⟨a5, ha5, ha5p, ha5c, ha5m, ha5co, ha5r⟩
  have ha5p' : a5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efa + 5}) := by rw [ha5p, ha4p']; rfl
  have ha5c' : a5.code = loadWords CODE_BASE compilerWords := ha5c.trans ha4c'
  rcases mk_step_reg (by decide) (step_ADDI a5 .x15 .x0 1#12 (by rw [ha5c', ha5p']; exact hc{p_efa + 5})) with ⟨a6, ha6, ha6p, ha6c, ha6m, ha6co, ha6r⟩
  have ha6p' : a6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_efa + 6}) := by rw [ha6p, ha5p']; rfl
  have ha6c' : a6.code = loadWords CODE_BASE compilerWords := ha6c.trans ha5c'
  have hjr := step_JAL a6 .x0 {sc.fmt_bv(21, (p_slcr - (p_efa + 6)) * 4)} (by rw [ha6c', ha6p']; exact hc{p_efa + 6}) (by decide) (by rw [ha6p']; rfl)
  rw [MachineState.setReg_x0] at hjr
  rcases mk_step_pc hjr with ⟨a7, ha7, ha7p, ha7c, ha7m, ha7co, ha7r⟩
  have hpresa : ∀ r, r ≠ .x31 → r ≠ .x11 → r ≠ .x5 → r ≠ .x7 → r ≠ .x13 → r ≠ .x15 → a7.getReg r = se.getReg r := fun r b1 b2 b3 b4 b5 b6 =>
    (ha7r r).trans ((reg_ne ha6r r b6).trans ((reg_ne ha5r r b5).trans ((reg_ne ha4r r b4).trans ((reg_ne ha3r r b3).trans ((reg_ne ha2r r b2).trans (reg_ne ha1r r b1))))))
  rcases exec_emit_single_lin_cost_ret a7 1#64 5#64 2#64 1#64 10#64
      (by rw [ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m)))))]; exact houte) (by simp)
      (ha7c.trans ha6c') (by rw [ha7p, ha6p']; rfl)
      ((hpresa .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1e)
      ((hpresa .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16e)
      ((hpresa .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20e)
      ((ha7r .x11).trans ((reg_ne ha6r .x11 (by decide)).trans ((reg_ne ha5r .x11 (by decide)).trans ((reg_ne ha4r .x11 (by decide)).trans ((reg_ne ha3r .x11 (by decide)).trans ((reg_eq ha2r).trans (by rfl)))))))
      ((ha7r .x5).trans ((reg_ne ha6r .x5 (by decide)).trans ((reg_ne ha5r .x5 (by decide)).trans ((reg_ne ha4r .x5 (by decide)).trans ((reg_eq ha3r).trans (by rfl))))))
      ((ha7r .x7).trans ((reg_ne ha6r .x7 (by decide)).trans ((reg_ne ha5r .x7 (by decide)).trans ((reg_eq ha4r).trans (by rfl)))))
      ((ha7r .x13).trans ((reg_ne ha6r .x13 (by decide)).trans ((reg_eq ha5r).trans (by rfl))))
      ((ha7r .x15).trans ((reg_eq ha6r).trans (by rfl)))
      ((ha7r .x31).trans ((reg_ne ha6r .x31 (by decide)).trans ((reg_ne ha5r .x31 (by decide)).trans ((reg_ne ha4r .x31 (by decide)).trans ((reg_ne ha3r .x31 (by decide)).trans ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl)))))))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
  exact ⟨((6 + st_e) + 7) + stf, sf,
    stepN_trans (stepN_trans (stepN_trans hrun6 hre) (by rw [stepN_cons 6 se a1 ha1, stepN_cons 5 a1 a2 ha2, stepN_cons 4 a2 a3 ha3, stepN_cons 3 a3 a4 ha4, stepN_cons 2 a4 a5 ha5, stepN_cons 1 a5 a6 ha6, stepN_cons 0 a6 a7 ha7, stepN_zero])) hrf,
    hpf, hx10f, hx11f, by rw [hcf, ha7co, ha6co, ha5co, ha4co, ha3co, ha2co, ha1co, hcoe, hco6]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), houtf⟩

private theorem exec_emit_contains_after_sel (s0 : MachineState) (op : CmpOp)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx11 : s0.getReg .x11 = 41#64)
    (hx16 : s0.getReg .x16 = OUT_BASE) (hx20 : s0.getReg .x20 = 1#64)
    (hx18 : s0.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false))) :
    EmitDone s0 26
      [1#64, 1#64, 0#64, 0#64, 3#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 10#64,
       0x{sc.pack_u32_pair(cont_w[0], cont_w[1]):016x}#64,
       0x{cont_w[2]:016x}#64 ||| (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 20#13 false)) <<< 32),
       0x{sc.pack_u32_pair(cont_w[4], cont_w[5]):016x}#64,
       0x{sc.pack_u32_pair(cont_w[6], cont_w[7]):016x}#64,
       0x{sc.pack_u32_pair(cont_w[8], cont_w[9]):016x}#64] 46 26 4 := by
  rcases mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 32#12 (by rw [hcode, hpc]; exact hc{p_cd})) with ⟨d1, hd1, hd1p, hd1c, _, hd1co, hd1r⟩
  have hd1p' : d1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 1}) := by rw [hd1p, hpc]; rfl
  have hd1c' : d1.code = loadWords CODE_BASE compilerWords := hd1c.trans hcode
  rcases mk_step_pc (step_BEQ d1 .x11 .x5 {sc.fmt_bv(13, (p_ek - (p_cd + 1)) * 4)} (by rw [hd1c', hd1p']; exact hc{p_cd + 1}) (by decide) (fun _ => by rw [hd1p']; rfl)) with ⟨d2, hd2, hd2p, hd2c, _, hd2co, hd2r⟩
  have hd2p' : d2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 2}) := by rw [hd2p, reg_ne hd1r .x11 (by decide), hx11, reg_eq hd1r, hd1p']; rfl
  have hd2c' : d2.code = loadWords CODE_BASE compilerWords := hd2c.trans hd1c'
  rcases mk_step_reg (by decide) (step_ADDI d2 .x5 .x0 41#12 (by rw [hd2c', hd2p']; exact hc{p_cd + 2})) with ⟨d3, hd3, hd3p, hd3c, _, hd3co, hd3r⟩
  have hd3p' : d3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 3}) := by rw [hd3p, hd2p']; rfl
  have hd3c' : d3.code = loadWords CODE_BASE compilerWords := hd3c.trans hd2c'
  rcases mk_step_pc (step_BEQ d3 .x11 .x5 {sc.fmt_bv(13, (p_ec - (p_cd + 3)) * 4)} (by rw [hd3c', hd3p']; exact hc{p_cd + 3}) (by decide) (fun _ => by rw [hd3p']; rfl)) with ⟨d4, hd4, hd4p, hd4c, _, hd4co, hd4r⟩
  have hd4p' : d4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ec}) := by rw [hd4p, reg_ne hd3r .x11 (by decide), hd2r .x11, reg_ne hd1r .x11 (by decide), hx11, reg_eq hd3r, hd3p']; rfl
  have hd4c' : d4.code = loadWords CODE_BASE compilerWords := hd4c.trans hd3c'
  rcases mk_step_reg (by decide) (step_ADDI d4 .x5 .x0 0x280#12 (by rw [hd4c', hd4p']; exact hc{p_ec})) with ⟨d5, hd5, hd5p, hd5c, _, hd5co, hd5r⟩
  have hd5p' : d5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ec + 1}) := by rw [hd5p, hd4p']; rfl
  have hd5c' : d5.code = loadWords CODE_BASE compilerWords := hd5c.trans hd4c'
  rcases mk_step_reg (by decide) (step_SLLI d5 .x5 .x5 2#6 (by rw [hd5c', hd5p']; exact hc{p_ec + 1})) with ⟨d6, hd6, hd6p, hd6c, _, hd6co, hd6r⟩
  have hd6p' : d6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ec + 2}) := by rw [hd6p, hd5p']; rfl
  have hd6c' : d6.code = loadWords CODE_BASE compilerWords := hd6c.trans hd5c'
  rcases mk_step_reg (by decide) (step_OR d6 .x18 .x18 .x5 (by rw [hd6c', hd6p']; exact hc{p_ec + 2})) with ⟨d7, hd7, hd7p, hd7c, _, hd7co, hd7r⟩
  have hd7p' : d7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ecb}) := by rw [hd7p, hd6p']; rfl
  have hd7c' : d7.code = loadWords CODE_BASE compilerWords := hd7c.trans hd6c'
  have hpres7 : ∀ r, r ≠ .x5 → r ≠ .x18 → d7.getReg r = s0.getReg r := fun r h5 h18 =>
    (reg_ne hd7r r h18).trans ((reg_ne hd6r r h5).trans ((reg_ne hd5r r h5).trans ((hd4r r).trans ((reg_ne hd3r r h5).trans ((hd2r r).trans (reg_ne hd1r r h5))))))
  have hx18_7 : d7.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 20#13 false)) := by
    rw [reg_eq hd7r, reg_ne hd6r .x18 (by decide), reg_ne hd5r .x18 (by decide), hd4r .x18, reg_ne hd3r .x18 (by decide), hd2r .x18, reg_ne hd1r .x18 (by decide), hx18, reg_eq hd6r, reg_eq hd5r]
    exact cmpBranch_contains_alg op
  have hrun7 : stepN 7 s0 = some d7 := by
    rw [stepN_cons 6 s0 d1 hd1, stepN_cons 5 d1 d2 hd2, stepN_cons 4 d2 d3 hd3, stepN_cons 3 d3 d4 hd4, stepN_cons 2 d4 d5 hd5, stepN_cons 1 d5 d6 hd6, stepN_cons 0 d6 d7 hd7, stepN_zero]
  have hco7 : d7.cost = s0.cost + {{ alu := 5, mem := 0, branch := 2, mulDiv := 0 }} := by
    rw [hd7co, hd6co, hd5co, hd4co, hd3co, hd2co, hd1co]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega)
  have hinit := emit_init d7 (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 20#13 false))) {p_ecb} 26 hd7p' hd7c'
    ((hpres7 .x1 (by decide) (by decide)).trans hx1) ((hpres7 .x16 (by decide) (by decide)).trans hx16) hx18_7 ((hpres7 .x20 (by decide) (by decide)).trans hx20)
{chr(10).join(cont_lines)}
  rcases {cont_last} with ⟨st_e, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
  rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 10#12 (by rw [hce, hpe]; exact hc{p_eca})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
  have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eca + 1}) := by rw [ha1p, hpe]; rfl
  have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
  rcases mk_step_reg (by decide) (step_ADDI a1 .x11 .x0 26#12 (by rw [ha1c', ha1p']; exact hc{p_eca + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
  have ha2p' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eca + 2}) := by rw [ha2p, ha1p']; rfl
  have ha2c' : a2.code = loadWords CODE_BASE compilerWords := ha2c.trans ha1c'
  rcases mk_step_reg (by decide) (step_ADDI a2 .x5 .x0 1#12 (by rw [ha2c', ha2p']; exact hc{p_eca + 2})) with ⟨a3, ha3, ha3p, ha3c, ha3m, ha3co, ha3r⟩
  have ha3p' : a3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eca + 3}) := by rw [ha3p, ha2p']; rfl
  have ha3c' : a3.code = loadWords CODE_BASE compilerWords := ha3c.trans ha2c'
  rcases mk_step_reg (by decide) (step_ADDI a3 .x7 .x0 3#12 (by rw [ha3c', ha3p']; exact hc{p_eca + 3})) with ⟨a4, ha4, ha4p, ha4c, ha4m, ha4co, ha4r⟩
  have ha4p' : a4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eca + 4}) := by rw [ha4p, ha3p']; rfl
  have ha4c' : a4.code = loadWords CODE_BASE compilerWords := ha4c.trans ha3c'
  rcases mk_step_reg (by decide) (step_ADDI a4 .x13 .x0 2#12 (by rw [ha4c', ha4p']; exact hc{p_eca + 4})) with ⟨a5, ha5, ha5p, ha5c, ha5m, ha5co, ha5r⟩
  have ha5p' : a5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eca + 5}) := by rw [ha5p, ha4p']; rfl
  have ha5c' : a5.code = loadWords CODE_BASE compilerWords := ha5c.trans ha4c'
  rcases mk_step_reg (by decide) (step_ADDI a5 .x15 .x0 1#12 (by rw [ha5c', ha5p']; exact hc{p_eca + 5})) with ⟨a6, ha6, ha6p, ha6c, ha6m, ha6co, ha6r⟩
  have ha6p' : a6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eca + 6}) := by rw [ha6p, ha5p']; rfl
  have ha6c' : a6.code = loadWords CODE_BASE compilerWords := ha6c.trans ha5c'
  have hjr := step_JAL a6 .x0 {sc.fmt_bv(21, (p_slcr - (p_eca + 6)) * 4)} (by rw [ha6c', ha6p']; exact hc{p_eca + 6}) (by decide) (by rw [ha6p']; rfl)
  rw [MachineState.setReg_x0] at hjr
  rcases mk_step_pc hjr with ⟨a7, ha7, ha7p, ha7c, ha7m, ha7co, ha7r⟩
  have hpresa : ∀ r, r ≠ .x31 → r ≠ .x11 → r ≠ .x5 → r ≠ .x7 → r ≠ .x13 → r ≠ .x15 → a7.getReg r = se.getReg r := fun r b1 b2 b3 b4 b5 b6 =>
    (ha7r r).trans ((reg_ne ha6r r b6).trans ((reg_ne ha5r r b5).trans ((reg_ne ha4r r b4).trans ((reg_ne ha3r r b3).trans ((reg_ne ha2r r b2).trans (reg_ne ha1r r b1))))))
  rcases exec_emit_single_lin_cost_ret a7 1#64 3#64 2#64 1#64 10#64
      (by rw [ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m)))))]; exact houte) (by simp)
      (ha7c.trans ha6c') (by rw [ha7p, ha6p']; rfl)
      ((hpresa .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1e)
      ((hpresa .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16e)
      ((hpresa .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20e)
      ((ha7r .x11).trans ((reg_ne ha6r .x11 (by decide)).trans ((reg_ne ha5r .x11 (by decide)).trans ((reg_ne ha4r .x11 (by decide)).trans ((reg_ne ha3r .x11 (by decide)).trans ((reg_eq ha2r).trans (by rfl)))))))
      ((ha7r .x5).trans ((reg_ne ha6r .x5 (by decide)).trans ((reg_ne ha5r .x5 (by decide)).trans ((reg_ne ha4r .x5 (by decide)).trans ((reg_eq ha3r).trans (by rfl))))))
      ((ha7r .x7).trans ((reg_ne ha6r .x7 (by decide)).trans ((reg_ne ha5r .x7 (by decide)).trans ((reg_eq ha4r).trans (by rfl)))))
      ((ha7r .x13).trans ((reg_ne ha6r .x13 (by decide)).trans ((reg_eq ha5r).trans (by rfl))))
      ((ha7r .x15).trans ((reg_eq ha6r).trans (by rfl)))
      ((ha7r .x31).trans ((reg_ne ha6r .x31 (by decide)).trans ((reg_ne ha5r .x31 (by decide)).trans ((reg_ne ha4r .x31 (by decide)).trans ((reg_ne ha3r .x31 (by decide)).trans ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl)))))))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
  exact ⟨((7 + st_e) + 7) + stf, sf,
    stepN_trans (stepN_trans (stepN_trans hrun7 hre) (by rw [stepN_cons 6 se a1 ha1, stepN_cons 5 a1 a2 ha2, stepN_cons 4 a2 a3 ha3, stepN_cons 3 a3 a4 ha4, stepN_cons 2 a4 a5 ha5, stepN_cons 1 a5 a6 ha6, stepN_cons 0 a6 a7 ha7, stepN_zero])) hrf,
    hpf, hx10f, hx11f, by rw [hcf, ha7co, ha6co, ha5co, ha4co, ha3co, ha2co, ha1co, hcoe, hco7]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), houtf⟩

private theorem exec_emit_count_after_sel (s0 : MachineState) (op : CmpOp)
    (hcode : s0.code = loadWords CODE_BASE compilerWords)
    (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd}))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx11 : s0.getReg .x11 = 32#64)
    (hx16 : s0.getReg .x16 = OUT_BASE) (hx20 : s0.getReg .x20 = 1#64)
    (hx18 : s0.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 0#13 false))) :
    EmitDone s0 26
      [2#64, 1#64, 0#64, 0#64, 4#64, 1#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 1#64, 0#64, 0#64, 1#64, 0#64, 1#64, 0#64, 0#64, 0#64, 10#64,
       0x{sc.pack_u32_pair(cnt_w[0], cnt_w[1]):016x}#64,
       0x{sc.pack_u32_pair(cnt_w[2], cnt_w[3]):016x}#64,
       BitVec.zeroExtend 64 (encode (cmpBranchInstr op 8#13 true)) ||| 0x{(cnt_w[5] << 32):016x}#64,
       0x{sc.pack_u32_pair(cnt_w[6], cnt_w[7]):016x}#64,
       0x{sc.pack_u32_pair(cnt_w[8], cnt_w[9]):016x}#64] 45 26 3 := by
  rcases mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 32#12 (by rw [hcode, hpc]; exact hc{p_cd})) with ⟨d1, hd1, hd1p, hd1c, _, hd1co, hd1r⟩
  have hd1p' : d1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cd + 1}) := by rw [hd1p, hpc]; rfl
  have hd1c' : d1.code = loadWords CODE_BASE compilerWords := hd1c.trans hcode
  rcases mk_step_pc (step_BEQ d1 .x11 .x5 {sc.fmt_bv(13, (p_ek - (p_cd + 1)) * 4)} (by rw [hd1c', hd1p']; exact hc{p_cd + 1}) (by decide) (fun _ => by rw [hd1p']; rfl)) with ⟨d2, hd2, hd2p, hd2c, _, hd2co, hd2r⟩
  have hd2p' : d2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ek}) := by rw [hd2p, reg_ne hd1r .x11 (by decide), hx11, reg_eq hd1r, hd1p']; rfl
  have hd2c' : d2.code = loadWords CODE_BASE compilerWords := hd2c.trans hd1c'
  rcases mk_step_reg (by decide) (step_LUI d2 .x5 1#20 (by rw [hd2c', hd2p']; exact hc{p_ek})) with ⟨d3, hd3, hd3p, hd3c, _, hd3co, hd3r⟩
  have hd3p' : d3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ek + 1}) := by rw [hd3p, hd2p']; rfl
  have hd3c' : d3.code = loadWords CODE_BASE compilerWords := hd3c.trans hd2c'
  rcases mk_step_reg (by decide) (step_ADDI d3 .x5 .x5 0x400#12 (by rw [hd3c', hd3p']; exact hc{p_ek + 1})) with ⟨d4, hd4, hd4p, hd4c, _, hd4co, hd4r⟩
  have hd4p' : d4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ek + 2}) := by rw [hd4p, hd3p']; rfl
  have hd4c' : d4.code = loadWords CODE_BASE compilerWords := hd4c.trans hd3c'
  rcases mk_step_reg (by decide) (step_XOR d4 .x18 .x18 .x5 (by rw [hd4c', hd4p']; exact hc{p_ek + 2})) with ⟨d5, hd5, hd5p, hd5c, _, hd5co, hd5r⟩
  have hd5p' : d5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ekb}) := by rw [hd5p, hd4p']; rfl
  have hd5c' : d5.code = loadWords CODE_BASE compilerWords := hd5c.trans hd4c'
  have hpres5 : ∀ r, r ≠ .x5 → r ≠ .x18 → d5.getReg r = s0.getReg r := fun r h5 h18 =>
    (reg_ne hd5r r h18).trans ((reg_ne hd4r r h5).trans ((reg_ne hd3r r h5).trans ((hd2r r).trans (reg_ne hd1r r h5))))
  have hx18_5 : d5.getReg .x18 = BitVec.zeroExtend 64 (encode (cmpBranchInstr op 8#13 true)) := by
    rw [reg_eq hd5r, reg_ne hd4r .x18 (by decide), reg_ne hd3r .x18 (by decide), hd2r .x18, reg_ne hd1r .x18 (by decide), hx18, reg_eq hd4r, reg_eq hd3r]
    exact cmpBranch_count_alg op
  have hrun5 : stepN 5 s0 = some d5 := by
    rw [stepN_cons 4 s0 d1 hd1, stepN_cons 3 d1 d2 hd2, stepN_cons 2 d2 d3 hd3, stepN_cons 1 d3 d4 hd4, stepN_cons 0 d4 d5 hd5, stepN_zero]
  have hco5 : d5.cost = s0.cost + {{ alu := 4, mem := 0, branch := 1, mulDiv := 0 }} := by
    rw [hd5co, hd4co, hd3co, hd2co, hd1co]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega)
  have hinit := emit_init d5 (BitVec.zeroExtend 64 (encode (cmpBranchInstr op 8#13 true))) {p_ekb} 26 hd5p' hd5c'
    ((hpres5 .x1 (by decide) (by decide)).trans hx1) ((hpres5 .x16 (by decide) (by decide)).trans hx16) hx18_5 ((hpres5 .x20 (by decide) (by decide)).trans hx20)
{chr(10).join(cnt_lines)}
  rcases {cnt_last} with ⟨st_e, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
  rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 10#12 (by rw [hce, hpe]; exact hc{p_eka})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
  have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_eka + 1}) := by rw [ha1p, hpe]; rfl
  have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
  rcases mk_step_reg (by decide) (step_ADDI a1 .x13 .x0 2#12 (by rw [ha1c', ha1p']; exact hc{p_eka + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
  rcases exec_emit_sum_count_head a2 2#64 10#64 (by rw [ha2m.trans ha1m]; exact houte) rfl (ha2c.trans ha1c') (by rw [ha2p, ha1p']; rfl)
      ((reg_ne ha2r .x1 (by decide)).trans ((reg_ne ha1r .x1 (by decide)).trans hx1e))
      ((reg_ne ha2r .x16 (by decide)).trans ((reg_ne ha1r .x16 (by decide)).trans hx16e))
      ((reg_ne ha2r .x20 (by decide)).trans ((reg_ne ha1r .x20 (by decide)).trans hx20e))
      ((reg_eq ha2r).trans (by rfl))
      ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
  exact ⟨((5 + st_e) + 2) + stf, sf,
    stepN_trans (stepN_trans (stepN_trans hrun5 hre) (by rw [stepN_cons 1 se a1 ha1, stepN_cons 0 a1 a2 ha2, stepN_zero])) hrf,
    hpf, hx10f, hx11f, by rw [hcf, ha2co, ha1co, hcoe, hco5]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega), houtf⟩
"""


def emit_chunk_chain_body(
    infos: List[Tuple[str, int, int, int, int, int, List[CheckRec]]],
    min_len_arg: str,
    err_wrap: str,
    body_fn,
    fail_proj_prefix: str = "",
) -> str:
    """Generates nested `rcases exec_*_chk{i} ...` over check chunks, maintaining `s_cur`, `htail_cur`, `hrun_cur`, `hco_cur`."""
    # Emit linearly using local induction-free `rcases` (at most 6 chunks for bsearch -> depth 6, super shallow!)
    lines: List[str] = []
    cur_s = "s0"
    cur_ht = "htail"
    cur_pc = "hpc"
    cur_run = None
    cur_alu = 0
    cur_mem = 0
    cur_br = 0
    indent = "  "

    for ci, (thm, pc_s, pc_e, a_b, m_b, b_b, recs) in enumerate(infos):
        pat = unpack_conj_pattern(recs)
        err_fail = f"(fun h => hfail {fail_proj_prefix}h.{ci + 1})" if fail_proj_prefix else "(fun h => absurd h id)"
        if fail_proj_prefix == "EXACT":
            # Build projection from nested tuple `(((p0 ∧ p1) ∧ p2) ...)`
            # Handled per caller
            err_fail = f"(fun h => hfail (by exact h))"
        lines.append(f"{indent}rcases {thm} payload {min_len_arg} hmax {cur_s} {cur_ht}.1 {cur_pc} with")
        lines.append(f"{indent}  ⟨stc{ci}, sec{ci}, hrec{ci}, hpec{ci}, hx10c{ci}, hcoc{ci}, hfailc{ci}⟩ | ⟨stc{ci}, sc{ci}, hrc{ci}, hpc{ci}, hcorec{ci}, hpresc{ci}, hco_ok{ci}, {pat}⟩")
        # err branch
        run_e = f"hrec{ci}" if cur_run is None else f"(stepN_trans {cur_run} hrec{ci})"
        co_e = (
            f"(CostVec.le_trans hcoc{ci} (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))"
            if cur_run is None
            else f"(costVec_le_add_le hco_acc{ci - 1} hcoc{ci} ⟨by decide, by decide, by decide, by decide⟩)"
        )
        lines.append(f"{indent}· exact {err_wrap.format(st='_', se=f'sec{ci}', hre=run_e, hpe=f'hpec{ci}', hx10=f'hx10c{ci}', hco=co_e, ci=ci)}")
        lines.append(f"{indent}· have htailc{ci} := tailEnv_of_x6_pres {cur_ht} (hcorec{ci}.1.trans {cur_ht}.1.1.symm) (hcorec{ci}.2.1.trans {cur_ht}.1.2.1.symm) hpresc{ci}")
        next_alu = cur_alu + a_b
        next_mem = cur_mem + m_b
        next_br = cur_br + b_b
        if cur_run is None:
            lines.append(f"{indent}  have hrun_acc{ci} := hrc{ci}")
            lines.append(f"{indent}  have hco_acc{ci} : sc{ci}.cost.le (s0.cost + {{ alu := {next_alu}, mem := {next_mem}, branch := {next_br}, mulDiv := 0 }}) := hco_ok{ci}")
        else:
            lines.append(f"{indent}  have hrun_acc{ci} := stepN_trans {cur_run} hrc{ci}")
            lines.append(f"{indent}  have hco_acc{ci} : sc{ci}.cost.le (s0.cost + {{ alu := {next_alu}, mem := {next_mem}, branch := {next_br}, mulDiv := 0 }}) := costVec_le_add_le hco_acc{ci - 1} hco_ok{ci} ⟨by decide, by decide, by decide, by decide⟩")
        cur_s = f"sc{ci}"
        cur_ht = f"htailc{ci}"
        cur_pc = f"hpc{ci}"
        cur_run = f"hrun_acc{ci}"
        cur_alu, cur_mem, cur_br = next_alu, next_mem, next_br
        indent += "  "

    lines.append(body_fn(indent, cur_s, cur_ht, cur_pc, cur_run, f"hco_acc{len(infos) - 1}", cur_alu, cur_mem, cur_br))
    return "\n".join(lines)


def emit_family_theorems(asm: sc.Assembler, meta: BuildMeta) -> str:
    pe = asm.labels["err"]
    p_scb = asm.labels["select_cmp_base"]
    p_sch = asm.labels["emit_sum_count_head"]
    p_slcr = asm.labels["emit_single_lin_cost_ret"]
    p_lcr = asm.labels["emit_lin_cost_ret"]
    p_cr = asm.labels["emit_cost_ret"]

    # Chunk theorems for all families
    sc_chk_code, sc_infos = emit_check_chunk_theorems("sum_count", meta.checks["sum_count"], 28)
    sum_chk_code, sum_infos = emit_check_chunk_theorems("sum", meta.checks["sum"], 28)
    cnt_chk_code, cnt_infos = emit_check_chunk_theorems("count", meta.checks["count"], 32)
    ec_chk_code, ec_infos = emit_check_chunk_theorems("ext_contains", meta.checks["ext_contains"], 36)
    ext_chk_code, ext_infos = emit_check_chunk_theorems("ext", meta.checks["ext"], 36)
    cont_chk_code, cont_infos = emit_check_chunk_theorems("contains", meta.checks["contains"], 41)
    dot_chk_code, dot_infos = emit_check_chunk_theorems("dot", meta.checks["dot"], 42)
    first_chk_code, first_infos = emit_check_chunk_theorems("first", meta.checks["first"], 65)
    bs_chk_code, bs_infos = emit_check_chunk_theorems("bsearch", meta.checks["bsearch"], 76)

    # ---------- 1. Sum (len 28) ----------
    p_sum = asm.labels["fam_sum"]
    p_sum_bud = asm.labels["sum_budget"]
    p_sum_em = asm.labels["emit_sum"]
    p_sum_args = asm.labels["emit_sum_args"]
    sum_em_lines, sum_em_last = emit_emit_lines(meta.emits["sum"])
    sum_fixed = {0: "htail.2.2.2.2.2.2.1", 1: "hw1", 5: "hw5", 6: "hw6", 7: "hw7"}
    for r in meta.checks["sum_count"] + meta.checks["sum"]:
        sum_fixed[r.idx] = f"hw{r.idx}"
    sum_drop = emit_drop_proof(28, sum_fixed, {})

    def sum_body(ind, sc_s, sc_ht, sc_pc, sc_run, sc_co, alu, mem, br):
        return f"""{ind}rcases exec_budget_lin (reqLin := 4) (reqCon := 5) {sc_ht} {sc_pc}
{ind}    {sc_ht}.1.2.2.2.2.2.2.2.2.2.1 {sc_ht}.1.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
{ind}    hc{p_sum_bud} hc{p_sum_bud + 1} hc{p_sum_bud + 2} (by decide) (by decide) rfl rfl rfl rfl rfl with
{ind}  ⟨stb, seb, hreb, hpeb, hx10b, hcob, hfailb⟩ | ⟨stb, sb, hrb, hpb, htb, hcob, hlin, hcon⟩
{ind}· exact .err _ seb (stepN_trans {sc_run} hreb) hpeb hx10b
{ind}    (costVec_le_add_le {sc_co} hcob ⟨by decide, by decide, by decide, by decide⟩)
{ind}    (fun h => hfailb h.2)
{ind}· have hinit := emit_init sb (sb.getReg .x18) {p_sum_em} 26 hpb htb.1.1 htb.1.2.2.1 htb.1.2.2.2.2.2.1 rfl htb.1.2.2.2.2.2.2.1
{chr(10).join(ind + '  ' + ln.lstrip() for ln in sum_em_lines)}
{ind}  rcases {sum_em_last} with ⟨ste, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
{ind}  rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 9#12 (by rw [hce, hpe]; exact hc{p_sum_args})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
{ind}  have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sum_args + 1}) := by rw [ha1p, hpe]; rfl
{ind}  have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
{ind}  rcases mk_step_reg (by decide) (step_ADDI a1 .x13 .x0 1#12 (by rw [ha1c', ha1p']; exact hc{p_sum_args + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
{ind}  have ha2p' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sum_args + 2}) := by rw [ha2p, ha1p']; rfl
{ind}  have ha2c' : a2.code = loadWords CODE_BASE compilerWords := ha2c.trans ha1c'
{ind}  have hjr := step_JAL a2 .x0 {sc.fmt_bv(21, (p_sch - (p_sum_args + 2)) * 4)} (by rw [ha2c', ha2p']; exact hc{p_sum_args + 2}) (by decide) (by rw [ha2p']; rfl)
{ind}  rw [MachineState.setReg_x0] at hjr
{ind}  rcases mk_step_pc hjr with ⟨a3, ha3, ha3p, ha3c, ha3m, ha3co, ha3r⟩
{ind}  rcases exec_emit_sum_count_head a3 1#64 9#64 (by rw [ha3m.trans (ha2m.trans ha1m)]; exact houte) rfl (ha3c.trans ha2c') (by rw [ha3p, ha2p']; rfl)
{ind}      ((ha3r .x1).trans ((reg_ne ha2r .x1 (by decide)).trans ((reg_ne ha1r .x1 (by decide)).trans hx1e)))
{ind}      ((ha3r .x16).trans ((reg_ne ha2r .x16 (by decide)).trans ((reg_ne ha1r .x16 (by decide)).trans hx16e)))
{ind}      ((ha3r .x20).trans ((reg_ne ha2r .x20 (by decide)).trans ((reg_ne ha1r .x20 (by decide)).trans hx20e)))
{ind}      ((ha3r .x13).trans ((reg_eq ha2r).trans (by rfl)))
{ind}      ((ha3r .x31).trans ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl)))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '  ' + ln.lstrip() for ln in sum_drop.splitlines())}
{ind}  have htie : (payload[22]'(by omega)).toNat ≤ 2 := by simpa [hlen] using htail.2.2.2.2.2.2.2.1
{ind}  have hden1 : 1 ≤ (payload[24]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}  have hlin' : 4 * (payload[24]'(by omega)).toNat ≤ (payload[23]'(by omega)).toNat := by simpa [hlen] using hlin
{ind}  have hcon' : 5 ≤ (payload[27]'(by omega)).toNat := by simpa [hlen] using hcon
{ind}  have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_sum (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[22]'(by omega)) (payload[23]'(by omega)) (payload[24]'(by omega)) (payload[25]'(by omega)) (payload[26]'(by omega)) (payload[27]'(by omega)) [] htie hden1)
{ind}  have hcost_tot : sf.cost.le (s0.cost + {{ alu := 41, mem := 33, branch := 12, mulDiv := 1 }}) := by
{ind}    rw [hcf, ha3co, ha2co, ha1co, hcoe, hcob]; obtain ⟨ha, hm, hb, hd⟩ := {sc_co}
{ind}    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}  refine .ok _ sf
{ind}    (stepN_trans (stepN_trans (stepN_trans (stepN_trans {sc_run} hrb) hre) (by rw [stepN_cons 2 se a1 ha1, stepN_cons 1 a1 a2 ha2, stepN_cons 0 a2 a3 ha3, stepN_zero])) hrf)
{ind}    hpf hx10f hcost_tot ?_
{ind}  refine ⟨_, sumWords, sumBound, hdec, ?_, sum_totalCorrect _ _ _ _, sum_withinBudget _ _ _ _ hden1 hlin' hcon', sum_nonVacuous _ _ h1min hlemm hmaxm _ _⟩
{ind}  rw [hx11f, show (BitVec.ofNat 64 26).toNat = 26 from rfl, houtf]; exact decodeOut_sum"""

    sum_valid_prop = "True"
    for r in meta.checks["sum"]:
        sum_valid_prop = f"({sum_valid_prop} ∧ payload[{r.idx}]'(by omega) = {r.val}#64)"
    sum_valid_prop = f"({sum_valid_prop} ∧ (4 * (payload[payload.length - 4]'(by omega)).toNat ≤ (payload[payload.length - 5]'(by omega)).toNat ∧ 5 ≤ (payload[payload.length - 1]'(by omega)).toNat))"
    sum_body_code = emit_chunk_chain_body(
        sum_infos, "(by omega)",
        ".err {st} {se} {hre} {hpe} {hx10} {hco} (fun h => hfailc{ci} h.1)",
        sum_body,
    )

    # ---------- 2. Count (len 32) ----------
    p_cnt = asm.labels["fam_count"]
    p_cnt_tail = asm.labels["count_tail"]
    cnt_fixed = {0: "htail.2.2.2.2.2.2.1", 1: "hw1", 5: "hw5", 6: "hw6", 7: "hw7"}
    for r in meta.checks["sum_count"] + meta.checks["count"]:
        cnt_fixed[r.idx] = f"hw{r.idx}"
    cnt_drop = emit_drop_proof(32, cnt_fixed, {})

    def cnt_body(ind, sc_s, sc_ht, sc_pc, sc_run, sc_co, alu, mem, br):
        return f"""{ind}rcases exec_budget_lin (reqLin := 5) (reqCon := 5) {sc_ht} {sc_pc}
{ind}    {sc_ht}.1.2.2.2.2.2.2.2.2.2.2.1 {sc_ht}.1.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
{ind}    hc{p_cnt_tail} hc{p_cnt_tail + 1} hc{p_cnt_tail + 2} (by decide) (by decide) rfl rfl rfl rfl rfl with
{ind}  ⟨stb, seb, hreb, hpeb, hx10b, hcob, _⟩ | ⟨stb, sb, hrb, hpb, htb, hcob, hlin, hcon⟩
{ind}· exact .err _ seb (stepN_trans {sc_run} hreb) hpeb hx10b
{ind}    (costVec_le_add_le {sc_co} hcob ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}· have ha19 : sb.getReg .x10 + BitVec.signExtend 64 {19 * 8}#12 = IN_BASE + BitVec.ofNat 64 (8 * 19) := by rw [htb.1.2.2.2.1]; rfl
{ind}  rcases mk_step_reg (by decide) (step_LD sb .x5 .x10 {19 * 8}#12 (by rw [htb.1.1, hpb]; exact hc{p_cnt_tail + 3})
{ind}    (by rw [ha19]; exact inBase_valid_dword 19 (by decide))) with ⟨o1, ho1, ho1p, ho1c, ho1m, ho1co, ho1r⟩
{ind}  have ho1p' : o1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cnt_tail + 4}) := by rw [ho1p, hpb]; rfl
{ind}  have ho1c' : o1.code = loadWords CODE_BASE compilerWords := ho1c.trans htb.1.1
{ind}  have hx5_o1 : o1.getReg .x5 = payload[19]'(by omega) := (reg_eq ho1r).trans (by rw [htb.1.2.1, ha19]; exact readDword_initPureMem payload 19 (by omega) hmax)
{ind}  have hx19_o1 : o1.getReg .x19 = 5#64 := (reg_ne ho1r .x19 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.2.1
{ind}  rcases mk_step_pc (step_BLTU o1 .x19 .x5 {sc.fmt_bv(13, (pe - (p_cnt_tail + 4)) * 4)} (by rw [ho1c', ho1p']; exact hc{p_cnt_tail + 4}) (by decide) (fun _ => by rw [ho1p']; rfl)) with ⟨o2, ho2, ho2p, ho2c, ho2m, ho2co, ho2r⟩
{ind}  have hrun_o2 : stepN _ s0 = some o2 := stepN_trans (stepN_trans {sc_run} hrb) (by rw [stepN_cons 1 sb o1 ho1, stepN_cons 0 o1 o2 ho2, stepN_zero])
{ind}  have hco_o2 : o2.cost.le (s0.cost + {{ alu := {alu}, mem := {mem + 1}, branch := {br + 3}, mulDiv := 1 }}) := by
{ind}    rw [ho2co, ho1co, hcob]; obtain ⟨ha, hm, hb, hd⟩ := {sc_co}; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}  cases hop_bad : BitVec.ult (o1.getReg .x19) (o1.getReg .x5) with
{ind}  | true =>
{ind}    have hx1_o2 : o2.getReg .x1 = HALT_ADDR := (ho2r .x1).trans ((reg_ne ho1r .x1 (by decide)).trans htb.1.2.2.1)
{ind}    rcases exec_err o2 (ho2c.trans ho1c') (by rw [ho2p, hop_bad, ho1p']; rfl) hx1_o2 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}    exact .err _ se (stepN_trans hrun_o2 hre) hpe hx10e (costVec_le_add_le hco_o2 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}  | false =>
{ind}    have hop : (payload[19]'(by omega)).toNat ≤ 5 := by rw [hx19_o1, hx5_o1] at hop_bad; exact Nat.le_of_not_lt (of_decide_eq_false hop_bad)
{ind}    have ho2p' : o2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cnt_tail + 5}) := by rw [ho2p, hop_bad, ho1p']; rfl
{ind}    have ho2c' : o2.code = loadWords CODE_BASE compilerWords := ho2c.trans ho1c'
{ind}    have hjr := step_JAL o2 .x0 {sc.fmt_bv(21, (p_scb - (p_cnt_tail + 5)) * 4)} (by rw [ho2c', ho2p']; exact hc{p_cnt_tail + 5}) (by decide) (by rw [ho2p']; rfl)
{ind}    rw [MachineState.setReg_x0] at hjr
{ind}    rcases mk_step_pc hjr with ⟨o3, ho3, ho3p, ho3c, _, ho3co, ho3r⟩
{ind}    have hpres_o3 : ∀ r, r ≠ .x5 → o3.getReg r = sb.getReg r := fun r hr5 => (ho3r r).trans ((ho2r r).trans (reg_ne ho1r r hr5))
{ind}    rcases exec_select_cmp_base o3 (payload[19]'(by omega)) hop (ho3c.trans ho2c') (by rw [ho3p, ho2p']; rfl)
{ind}        ((hpres_o3 .x1 (by decide)).trans htb.1.2.2.1) ((hpres_o3 .x16 (by decide)).trans htb.1.2.2.2.2.2.1)
{ind}        ((ho3r .x5).trans ((ho2r .x5).trans hx5_o1))
{ind}        ((hpres_o3 .x20 (by decide)).trans htb.1.2.2.2.2.2.2.1) ((hpres_o3 .x21 (by decide)).trans htb.1.2.2.2.2.2.2.2.1)
{ind}        ((hpres_o3 .x22 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.1) ((hpres_o3 .x23 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.1) with
{ind}      ⟨sts, ss, hrs, hps, hcs, hx1s, hx11s, hx16s, hx20s, hx18s, hcos⟩
{ind}    rcases exec_emit_count_after_sel ss (cmpOfWord (payload[19]'(by omega))) hcs hps hx1s
{ind}        (by rw [hx11s, hpres_o3 .x11 (by decide), htb.1.2.2.2.2.1, hlen]) hx16s hx20s hx18s with
{ind}      ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '    ' + ln.lstrip() for ln in cnt_drop.splitlines())}
{ind}    have htie : (payload[26]'(by omega)).toNat ≤ 2 := by simpa [hlen] using htail.2.2.2.2.2.2.2.1
{ind}    have hden1 : 1 ≤ (payload[28]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}    have hlin' : 5 * (payload[28]'(by omega)).toNat ≤ (payload[27]'(by omega)).toNat := by simpa [hlen] using hlin
{ind}    have hcon' : 5 ≤ (payload[31]'(by omega)).toNat := by simpa [hlen] using hcon
{ind}    have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_count (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[19]'(by omega)) (payload[26]'(by omega)) (payload[27]'(by omega)) (payload[28]'(by omega)) (payload[29]'(by omega)) (payload[30]'(by omega)) (payload[31]'(by omega)) [] hop htie hden1)
{ind}    have hcost_tot : sf.cost.le (s0.cost + {{ alu := 48, mem := 36, branch := 22, mulDiv := 1 }}) := by
{ind}      rw [hcf]; rw [ho3co] at hcos
{ind}      have h1 := costVec_le_add_sum hco_o2 (by rw [CostVec.add_assoc] at hcos; exact hcos)
{ind}      obtain ⟨ha, hm, hb, hd⟩ := h1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}    refine .ok _ sf (stepN_trans (stepN_trans (stepN_trans (stepN_trans hrun_o2 (by rw [stepN_one]; exact ho3)) hrs) hrf) (stepN_zero _))
{ind}      hpf hx10f hcost_tot ?_
{ind}    refine ⟨_, countWords (cmpOfWord (payload[19]'(by omega))), countBound, hdec, ?_,
{ind}      count_totalCorrect _ _ _ _ _, count_withinBudget _ _ _ _ _ hden1 hlin' hcon', count_nonVacuous _ _ h1min hlemm hmaxm _ _ _⟩
{ind}    rw [hx11f, show (BitVec.ofNat 64 26).toNat = 26 from rfl, houtf]; exact decodeOut_count _"""

    cnt_body_code = emit_chunk_chain_body(
        cnt_infos, "(by omega)",
        ".err {st} {se} {hre} {hpe} {hx10} {hco} (fun h => h)",
        cnt_body,
    )

    # ---------- 3. Shared sum_count ----------
    p_sc = asm.labels["fam_sum_count"]
    p_sc_br = asm.labels["sum_count_branch"]
    sc_valid_prop = "True"
    for r in meta.checks["sum_count"]:
        sc_valid_prop = f"({sc_valid_prop} ∧ payload[{r.idx}]'(by omega) = {r.val}#64)"

    # ---------- 4. Extremum (len 36) ----------
    p_ext = asm.labels["fam_ext"]
    p_ext_bud = asm.labels["ext_budget"]
    p_ext_sel = asm.labels["ext_select"]
    p_ext_ml = asm.labels["ext_min_large"]
    p_ext_tm = asm.labels["ext_try_max"]
    p_ext_xl = asm.labels["ext_max_large"]
    p_ext_em = asm.labels["emit_ext"]
    p_ext_args = asm.labels["emit_ext_args"]
    ext_em_lines, ext_em_last = emit_emit_lines(meta.emits["ext"])
    ext_fixed = {0: "htail.2.2.2.2.2.2.1", 1: "hw1", 5: "hw5", 6: "hw6", 7: "hw7"}
    for r in meta.checks["ext_contains"] + meta.checks["ext"]:
        ext_fixed[r.idx] = f"hw{r.idx}"
    ext_drop = emit_drop_proof(
        36, ext_fixed,
        {24: ("(if isMax then 7#64 else 4#64)", "h24"), 28: ("(if isMax then 4#64 else 7#64)", "h28")}
    )

    def ext_body(ind, sc_s, sc_ht, sc_pc, sc_run, sc_co, alu, mem, br):
        return f"""{ind}rcases exec_budget_lin (reqLin := 6) (reqCon := 3) {sc_ht} {sc_pc}
{ind}    {sc_ht}.1.2.2.2.2.2.2.2.2.2.2.2.1 {sc_ht}.1.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
{ind}    hc{p_ext_bud} hc{p_ext_bud + 1} hc{p_ext_bud + 2} (by decide) (by decide) rfl rfl rfl rfl rfl with
{ind}  ⟨stb, seb, hreb, hpeb, hx10b, hcob, _⟩ | ⟨stb, sb, hrb, hpb, htb, hcob, hlin, hcon⟩
{ind}· exact .err _ seb (stepN_trans {sc_run} hreb) hpeb hx10b
{ind}    (costVec_le_add_le {sc_co} hcob ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}· have htie : (payload[30]'(by omega)).toNat ≤ 2 := by simpa [hlen] using htail.2.2.2.2.2.2.2.1
{ind}  have hden1 : 1 ≤ (payload[32]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}  have hlin' : 6 * (payload[32]'(by omega)).toNat ≤ (payload[31]'(by omega)).toNat := by simpa [hlen] using hlin
{ind}  have hcon' : 3 ≤ (payload[35]'(by omega)).toNat := by simpa [hlen] using hcon
{ind}  have hsel : ∃ (sts : Nat) (ss : MachineState), stepN sts sb = some ss ∧
{ind}      ((ss.pc = HALT_ADDR ∧ ss.getReg .x10 = 1#64 ∧ ss.cost.le (sb.cost + {{ alu := 1, mem := 2, branch := 4, mulDiv := 0 }})) ∨
{ind}       (∃ isMax : Bool, ss.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_em}) ∧
{ind}        ss.code = loadWords CODE_BASE compilerWords ∧ ss.getReg .x1 = HALT_ADDR ∧ ss.getReg .x16 = OUT_BASE ∧ ss.getReg .x20 = 1#64 ∧
{ind}        ss.getReg .x18 = BitVec.zeroExtend 64 (encode (extremumW7Instr isMax (tieOfWord (payload[30]'(by omega)) == .largest))) ∧
{ind}        ss.cost.le (sb.cost + {{ alu := 2, mem := 2, branch := 5, mulDiv := 0 }}) ∧
{ind}        payload[24]'(by omega) = (if isMax then 7#64 else 4#64) ∧ payload[28]'(by omega) = (if isMax then 4#64 else 7#64))) := by
{ind}    have ha24 : sb.getReg .x10 + BitVec.signExtend 64 192#12 = IN_BASE + BitVec.ofNat 64 (8 * 24) := by rw [htb.1.2.2.2.1]; rfl
{ind}    rcases mk_step_reg (by decide) (step_LD sb .x5 .x10 192#12 (by rw [htb.1.1, hpb]; exact hc{p_ext_sel})
{ind}      (by rw [ha24]; exact inBase_valid_dword 24 (by decide))) with ⟨q1, hq1, hq1p, hq1c, hq1m, hq1co, hq1r⟩
{ind}    have hq1p' : q1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 1}) := by rw [hq1p, hpb]; rfl
{ind}    have hq1c' : q1.code = loadWords CODE_BASE compilerWords := hq1c.trans htb.1.1
{ind}    have hx5_q1 : q1.getReg .x5 = payload[24]'(by omega) := (reg_eq hq1r).trans (by rw [htb.1.2.1, ha24]; exact readDword_initPureMem payload 24 (by omega) hmax)
{ind}    have ha28 : q1.getReg .x10 + BitVec.signExtend 64 224#12 = IN_BASE + BitVec.ofNat 64 (8 * 28) := by rw [reg_ne hq1r .x10 (by decide), htb.1.2.2.2.1]; rfl
{ind}    rcases mk_step_reg (by decide) (step_LD q1 .x6 .x10 224#12 (by rw [hq1c', hq1p']; exact hc{p_ext_sel + 1})
{ind}      (by rw [ha28]; exact inBase_valid_dword 28 (by decide))) with ⟨q2, hq2, hq2p, hq2c, hq2m, hq2co, hq2r⟩
{ind}    have hq2p' : q2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 2}) := by rw [hq2p, hq1p']; rfl
{ind}    have hq2c' : q2.code = loadWords CODE_BASE compilerWords := hq2c.trans hq1c'
{ind}    have hx5_q2 : q2.getReg .x5 = payload[24]'(by omega) := (reg_ne hq2r .x5 (by decide)).trans hx5_q1
{ind}    have hx6_q2 : q2.getReg .x6 = payload[28]'(by omega) := (reg_eq hq2r).trans (by rw [hq1m, htb.1.2.1, ha28]; exact readDword_initPureMem payload 28 (by omega) hmax)
{ind}    have hpres_q2 : ∀ r, r ≠ .x5 → r ≠ .x6 → q2.getReg r = sb.getReg r := fun r h5 h6 => (reg_ne hq2r r h6).trans (reg_ne hq1r r h5)
{ind}    have hx8_q2 : q2.getReg .x8 = payload[30]'(by omega) := by rw [hpres_q2 .x8 (by decide) (by decide), htb.2.2.1]; simp [hlen]
{ind}    have hx21_q2 : q2.getReg .x21 = 2#64 := (hpres_q2 .x21 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.2.1
{ind}    have hx23_q2 : q2.getReg .x23 = 4#64 := (hpres_q2 .x23 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.1
{ind}    have hx24_q2 : q2.getReg .x24 = 7#64 := (hpres_q2 .x24 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.2.2.2.1
{ind}    rcases mk_step_pc (step_BNE q2 .x5 .x23 {sc.fmt_bv(13, (p_ext_tm - (p_ext_sel + 2)) * 4)} (by rw [hq2c', hq2p']; exact hc{p_ext_sel + 2}) (by decide) (fun _ => by rw [hq2p']; rfl)) with ⟨q3, hq3, hq3p, hq3c, _, hq3co, hq3r⟩
{ind}    have hrun3 : stepN 3 sb = some q3 := by rw [stepN_cons 2 sb q1 hq1, stepN_cons 1 q1 q2 hq2, stepN_cons 0 q2 q3 hq3, stepN_zero]
{ind}    cases hm1 : (q2.getReg .x5 != q2.getReg .x23) with
{ind}    | false =>
{ind}      have h24 : payload[24]'(by omega) = 4#64 := by rw [hx5_q2, hx23_q2] at hm1; simpa [bne] using hm1
{ind}      have hq3p' : q3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 3}) := by rw [hq3p, hm1, hq2p']; rfl
{ind}      have hq3c' : q3.code = loadWords CODE_BASE compilerWords := hq3c.trans hq2c'
{ind}      rcases mk_step_pc (step_BNE q3 .x6 .x24 {sc.fmt_bv(13, (pe - (p_ext_sel + 3)) * 4)} (by rw [hq3c', hq3p']; exact hc{p_ext_sel + 3}) (by decide) (fun _ => by rw [hq3p']; rfl)) with ⟨q4, hq4, hq4p, hq4c, _, hq4co, hq4r⟩
{ind}      cases hm2 : (q3.getReg .x6 != q3.getReg .x24) with
{ind}      | true =>
{ind}        rcases exec_err q4 (hq4c.trans hq3c') (by rw [hq4p, hm2, hq3p']; rfl) ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}        exact ⟨_, se, stepN_trans (stepN_trans hrun3 (by rw [stepN_one]; exact hq4)) hre, Or.inl ⟨hpe, hx10e, by rw [hq4co, hq3co, hq2co, hq1co] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega⟩⟩
{ind}      | false =>
{ind}        have h28 : payload[28]'(by omega) = 7#64 := by rw [hq3r .x6, hq3r .x24, hx6_q2, hx24_q2] at hm2; simpa [bne] using hm2
{ind}        have hq4p' : q4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 4}) := by rw [hq4p, hm2, hq3p']; rfl
{ind}        have hq4c' : q4.code = loadWords CODE_BASE compilerWords := hq4c.trans hq3c'
{ind}        rcases mk_step_pc (step_BEQ q4 .x8 .x21 {sc.fmt_bv(13, (p_ext_ml - (p_ext_sel + 4)) * 4)} (by rw [hq4c', hq4p']; exact hc{p_ext_sel + 4}) (by decide) (fun _ => by rw [hq4p']; rfl)) with ⟨q5, hq5, hq5p, hq5c, _, hq5co, hq5r⟩
{ind}        have hrun5 : stepN 5 sb = some q5 := stepN_trans hrun3 (by rw [stepN_cons 1 q3 q4 hq4, stepN_cons 0 q4 q5 hq5, stepN_zero])
{ind}        cases htl : (q4.getReg .x8 == q4.getReg .x21) with
{ind}        | false =>
{ind}          have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = false := by rw [tie_isLarge_iff _ htie]; rw [hq4r .x8, hq3r .x8, hx8_q2, hq4r .x21, hq3r .x21, hx21_q2] at htl; exact htl
{ind}          have hq5p' : q5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 5}) := by rw [hq5p, htl, hq4p']; rfl
{ind}          have hq5c' : q5.code = loadWords CODE_BASE compilerWords := hq5c.trans hq4c'
{ind}          rcases mk_step_reg (by decide) (step_LUI q5 .x18 _ (by rw [hq5c', hq5p']; exact hc{p_ext_sel + 5})) with ⟨q6, hq6, hq6p, hq6c, _, hq6co, hq6r⟩
{ind}          have hq6p' : q6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 6}) := by rw [hq6p, hq5p']; rfl
{ind}          have hq6c' : q6.code = loadWords CODE_BASE compilerWords := hq6c.trans hq5c'
{ind}          rcases mk_step_reg (by decide) (step_ADDI q6 .x18 .x18 _ (by rw [hq6c', hq6p']; exact hc{p_ext_sel + 6})) with ⟨q7, hq7, hq7p, hq7c, _, hq7co, hq7r⟩
{ind}          have hq7p' : q7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_sel + 7}) := by rw [hq7p, hq6p']; rfl
{ind}          have hq7c' : q7.code = loadWords CODE_BASE compilerWords := hq7c.trans hq6c'
{ind}          have hjr := step_JAL q7 .x0 {sc.fmt_bv(21, (p_ext_em - (p_ext_sel + 7)) * 4)} (by rw [hq7c', hq7p']; exact hc{p_ext_sel + 7}) (by decide) (by rw [hq7p']; rfl)
{ind}          rw [MachineState.setReg_x0] at hjr
{ind}          rcases mk_step_pc hjr with ⟨q8, hq8, hq8p, hq8c, _, hq8co, hq8r⟩
{ind}          refine ⟨_, q8, stepN_trans hrun5 (by rw [stepN_cons 2 q5 q6 hq6, stepN_cons 1 q6 q7 hq7, stepN_cons 0 q7 q8 hq8, stepN_zero]), Or.inr ⟨false, by rw [hq8p, hq7p']; rfl, hq8c.trans hq7c',
{ind}            (hq8r .x1).trans ((reg_ne hq7r .x1 (by decide)).trans ((reg_ne hq6r .x1 (by decide)).trans ((hq5r .x1).trans ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1)))))),
{ind}            (hq8r .x16).trans ((reg_ne hq7r .x16 (by decide)).trans ((reg_ne hq6r .x16 (by decide)).trans ((hq5r .x16).trans ((hq4r .x16).trans ((hq3r .x16).trans ((hpres_q2 .x16 (by decide) (by decide)).trans htb.1.2.2.2.2.2.1)))))),
{ind}            (hq8r .x20).trans ((reg_ne hq7r .x20 (by decide)).trans ((reg_ne hq6r .x20 (by decide)).trans ((hq5r .x20).trans ((hq4r .x20).trans ((hq3r .x20).trans ((hpres_q2 .x20 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.1)))))),
{ind}            by rw [htl_eq, hq8r .x18, reg_eq hq7r, reg_eq hq6r]; rfl,
{ind}            by rw [hq8co, hq7co, hq6co, hq5co, hq4co, hq3co, hq2co, hq1co]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp, h24, h28⟩⟩
{ind}        | true =>
{ind}          have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = true := by rw [tie_isLarge_iff _ htie]; rw [hq4r .x8, hq3r .x8, hx8_q2, hq4r .x21, hq3r .x21, hx21_q2] at htl; exact htl
{ind}          have hq5p' : q5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_ml}) := by rw [hq5p, htl, hq4p']; rfl
{ind}          have hq5c' : q5.code = loadWords CODE_BASE compilerWords := hq5c.trans hq4c'
{ind}          rcases mk_step_reg (by decide) (step_LUI q5 .x18 _ (by rw [hq5c', hq5p']; exact hc{p_ext_ml})) with ⟨q6, hq6, hq6p, hq6c, _, hq6co, hq6r⟩
{ind}          have hq6p' : q6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_ml + 1}) := by rw [hq6p, hq5p']; rfl
{ind}          have hq6c' : q6.code = loadWords CODE_BASE compilerWords := hq6c.trans hq5c'
{ind}          rcases mk_step_reg (by decide) (step_ADDI q6 .x18 .x18 _ (by rw [hq6c', hq6p']; exact hc{p_ext_ml + 1})) with ⟨q7, hq7, hq7p, hq7c, _, hq7co, hq7r⟩
{ind}          have hq7p' : q7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_ml + 2}) := by rw [hq7p, hq6p']; rfl
{ind}          have hq7c' : q7.code = loadWords CODE_BASE compilerWords := hq7c.trans hq6c'
{ind}          have hjr := step_JAL q7 .x0 {sc.fmt_bv(21, (p_ext_em - (p_ext_ml + 2)) * 4)} (by rw [hq7c', hq7p']; exact hc{p_ext_ml + 2}) (by decide) (by rw [hq7p']; rfl)
{ind}          rw [MachineState.setReg_x0] at hjr
{ind}          rcases mk_step_pc hjr with ⟨q8, hq8, hq8p, hq8c, _, hq8co, hq8r⟩
{ind}          refine ⟨_, q8, stepN_trans hrun5 (by rw [stepN_cons 2 q5 q6 hq6, stepN_cons 1 q6 q7 hq7, stepN_cons 0 q7 q8 hq8, stepN_zero]), Or.inr ⟨false, by rw [hq8p, hq7p']; rfl, hq8c.trans hq7c',
{ind}            (hq8r .x1).trans ((reg_ne hq7r .x1 (by decide)).trans ((reg_ne hq6r .x1 (by decide)).trans ((hq5r .x1).trans ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1)))))),
{ind}            (hq8r .x16).trans ((reg_ne hq7r .x16 (by decide)).trans ((reg_ne hq6r .x16 (by decide)).trans ((hq5r .x16).trans ((hq4r .x16).trans ((hq3r .x16).trans ((hpres_q2 .x16 (by decide) (by decide)).trans htb.1.2.2.2.2.2.1)))))),
{ind}            (hq8r .x20).trans ((reg_ne hq7r .x20 (by decide)).trans ((reg_ne hq6r .x20 (by decide)).trans ((hq5r .x20).trans ((hq4r .x20).trans ((hq3r .x20).trans ((hpres_q2 .x20 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.1)))))),
{ind}            by rw [htl_eq, hq8r .x18, reg_eq hq7r, reg_eq hq6r]; rfl,
{ind}            by rw [hq8co, hq7co, hq6co, hq5co, hq4co, hq3co, hq2co, hq1co]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp, h24, h28⟩⟩
{ind}    | true =>
{ind}      have hq3p' : q3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_tm}) := by rw [hq3p, hm1, hq2p']; rfl
{ind}      have hq3c' : q3.code = loadWords CODE_BASE compilerWords := hq3c.trans hq2c'
{ind}      rcases mk_step_pc (step_BNE q3 .x5 .x24 {sc.fmt_bv(13, (pe - p_ext_tm) * 4)} (by rw [hq3c', hq3p']; exact hc{p_ext_tm}) (by decide) (fun _ => by rw [hq3p']; rfl)) with ⟨q4, hq4, hq4p, hq4c, _, hq4co, hq4r⟩
{ind}      cases hx1 : (q3.getReg .x5 != q3.getReg .x24) with
{ind}      | true =>
{ind}        rcases exec_err q4 (hq4c.trans hq3c') (by rw [hq4p, hx1, hq3p']; rfl) ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}        exact ⟨_, se, stepN_trans (stepN_trans hrun3 (by rw [stepN_one]; exact hq4)) hre, Or.inl ⟨hpe, hx10e, by rw [hq4co, hq3co, hq2co, hq1co] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega⟩⟩
{ind}      | false =>
{ind}        have h24 : payload[24]'(by omega) = 7#64 := by rw [hq3r .x5, hq3r .x24, hx5_q2, hx24_q2] at hx1; simpa [bne] using hx1
{ind}        have hq4p' : q4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_tm + 1}) := by rw [hq4p, hx1, hq3p']; rfl
{ind}        have hq4c' : q4.code = loadWords CODE_BASE compilerWords := hq4c.trans hq3c'
{ind}        rcases mk_step_pc (step_BNE q4 .x6 .x23 {sc.fmt_bv(13, (pe - (p_ext_tm + 1)) * 4)} (by rw [hq4c', hq4p']; exact hc{p_ext_tm + 1}) (by decide) (fun _ => by rw [hq4p']; rfl)) with ⟨q5, hq5, hq5p, hq5c, _, hq5co, hq5r⟩
{ind}        cases hx2 : (q4.getReg .x6 != q4.getReg .x23) with
{ind}        | true =>
{ind}          rcases exec_err q5 (hq5c.trans hq4c') (by rw [hq5p, hx2, hq4p']; rfl) ((hq5r .x1).trans ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}          exact ⟨_, se, stepN_trans (stepN_trans hrun3 (by rw [stepN_cons 1 q3 q4 hq4, stepN_cons 0 q4 q5 hq5, stepN_zero])) hre, Or.inl ⟨hpe, hx10e, by rw [hq5co, hq4co, hq3co, hq2co, hq1co] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega⟩⟩
{ind}        | false =>
{ind}          have h28 : payload[28]'(by omega) = 4#64 := by rw [hq4r .x6, hq3r .x6, hx6_q2, hq4r .x23, hq3r .x23, hx23_q2] at hx2; simpa [bne] using hx2
{ind}          have hq5p' : q5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_tm + 2}) := by rw [hq5p, hx2, hq4p']; rfl
{ind}          have hq5c' : q5.code = loadWords CODE_BASE compilerWords := hq5c.trans hq4c'
{ind}          rcases mk_step_pc (step_BEQ q5 .x8 .x21 {sc.fmt_bv(13, (p_ext_xl - (p_ext_tm + 2)) * 4)} (by rw [hq5c', hq5p']; exact hc{p_ext_tm + 2}) (by decide) (fun _ => by rw [hq5p']; rfl)) with ⟨q6, hq6, hq6p, hq6c, _, hq6co, hq6r⟩
{ind}          have hrun6 : stepN 6 sb = some q6 := stepN_trans hrun3 (by rw [stepN_cons 2 q3 q4 hq4, stepN_cons 1 q4 q5 hq5, stepN_cons 0 q5 q6 hq6, stepN_zero])
{ind}          cases htl : (q5.getReg .x8 == q5.getReg .x21) with
{ind}          | false =>
{ind}            have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = false := by rw [tie_isLarge_iff _ htie]; rw [hq5r .x8, hq4r .x8, hq3r .x8, hx8_q2, hq5r .x21, hq4r .x21, hq3r .x21, hx21_q2] at htl; exact htl
{ind}            have hq6p' : q6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_tm + 3}) := by rw [hq6p, htl, hq5p']; rfl
{ind}            have hq6c' : q6.code = loadWords CODE_BASE compilerWords := hq6c.trans hq5c'
{ind}            rcases mk_step_reg (by decide) (step_LUI q6 .x18 _ (by rw [hq6c', hq6p']; exact hc{p_ext_tm + 3})) with ⟨q7, hq7, hq7p, hq7c, _, hq7co, hq7r⟩
{ind}            have hq7p' : q7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_tm + 4}) := by rw [hq7p, hq6p']; rfl
{ind}            have hq7c' : q7.code = loadWords CODE_BASE compilerWords := hq7c.trans hq6c'
{ind}            rcases mk_step_reg (by decide) (step_ADDI q7 .x18 .x18 _ (by rw [hq7c', hq7p']; exact hc{p_ext_tm + 4})) with ⟨q8, hq8, hq8p, hq8c, _, hq8co, hq8r⟩
{ind}            have hq8p' : q8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_tm + 5}) := by rw [hq8p, hq7p']; rfl
{ind}            have hq8c' : q8.code = loadWords CODE_BASE compilerWords := hq8c.trans hq7c'
{ind}            have hjr := step_JAL q8 .x0 {sc.fmt_bv(21, (p_ext_em - (p_ext_tm + 5)) * 4)} (by rw [hq8c', hq8p']; exact hc{p_ext_tm + 5}) (by decide) (by rw [hq8p']; rfl)
{ind}            rw [MachineState.setReg_x0] at hjr
{ind}            rcases mk_step_pc hjr with ⟨q9, hq9, hq9p, hq9c, _, hq9co, hq9r⟩
{ind}            refine ⟨_, q9, stepN_trans hrun6 (by rw [stepN_cons 2 q6 q7 hq7, stepN_cons 1 q7 q8 hq8, stepN_cons 0 q8 q9 hq9, stepN_zero]), Or.inr ⟨true, by rw [hq9p, hq8p']; rfl, hq9c.trans hq8c',
{ind}              (hq9r .x1).trans ((reg_ne hq8r .x1 (by decide)).trans ((reg_ne hq7r .x1 (by decide)).trans ((hq6r .x1).trans ((hq5r .x1).trans ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1))))))),
{ind}              (hq9r .x16).trans ((reg_ne hq8r .x16 (by decide)).trans ((reg_ne hq7r .x16 (by decide)).trans ((hq6r .x16).trans ((hq5r .x16).trans ((hq4r .x16).trans ((hq3r .x16).trans ((hpres_q2 .x16 (by decide) (by decide)).trans htb.1.2.2.2.2.2.1))))))),
{ind}              (hq9r .x20).trans ((reg_ne hq8r .x20 (by decide)).trans ((reg_ne hq7r .x20 (by decide)).trans ((hq6r .x20).trans ((hq5r .x20).trans ((hq4r .x20).trans ((hq3r .x20).trans ((hpres_q2 .x20 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.1))))))),
{ind}              by rw [htl_eq, hq9r .x18, reg_eq hq8r, reg_eq hq7r]; rfl,
{ind}              by rw [hq9co, hq8co, hq7co, hq6co, hq5co, hq4co, hq3co, hq2co, hq1co]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp, h24, h28⟩⟩
{ind}          | true =>
{ind}            have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = true := by rw [tie_isLarge_iff _ htie]; rw [hq5r .x8, hq4r .x8, hq3r .x8, hx8_q2, hq5r .x21, hq4r .x21, hq3r .x21, hx21_q2] at htl; exact htl
{ind}            have hq6p' : q6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_xl}) := by rw [hq6p, htl, hq5p']; rfl
{ind}            have hq6c' : q6.code = loadWords CODE_BASE compilerWords := hq6c.trans hq5c'
{ind}            rcases mk_step_reg (by decide) (step_LUI q6 .x18 _ (by rw [hq6c', hq6p']; exact hc{p_ext_xl})) with ⟨q7, hq7, hq7p, hq7c, _, hq7co, hq7r⟩
{ind}            have hq7p' : q7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_xl + 1}) := by rw [hq7p, hq6p']; rfl
{ind}            have hq7c' : q7.code = loadWords CODE_BASE compilerWords := hq7c.trans hq6c'
{ind}            rcases mk_step_reg (by decide) (step_ADDI q7 .x18 .x18 _ (by rw [hq7c', hq7p']; exact hc{p_ext_xl + 1})) with ⟨q8, hq8, hq8p, hq8c, _, hq8co, hq8r⟩
{ind}            refine ⟨_, q8, stepN_trans hrun6 (by rw [stepN_cons 1 q6 q7 hq7, stepN_cons 0 q7 q8 hq8, stepN_zero]), Or.inr ⟨true, by rw [hq8p, hq7p']; rfl, hq8c.trans hq7c',
{ind}              (reg_ne hq8r .x1 (by decide)).trans ((reg_ne hq7r .x1 (by decide)).trans ((hq6r .x1).trans ((hq5r .x1).trans ((hq4r .x1).trans ((hq3r .x1).trans ((hpres_q2 .x1 (by decide) (by decide)).trans htb.1.2.2.1)))))),
{ind}              (reg_ne hq8r .x16 (by decide)).trans ((reg_ne hq7r .x16 (by decide)).trans ((hq6r .x16).trans ((hq5r .x16).trans ((hq4r .x16).trans ((hq3r .x16).trans ((hpres_q2 .x16 (by decide) (by decide)).trans htb.1.2.2.2.2.2.1)))))),
{ind}              (reg_ne hq8r .x20 (by decide)).trans ((reg_ne hq7r .x20 (by decide)).trans ((hq6r .x20).trans ((hq5r .x20).trans ((hq4r .x20).trans ((hq3r .x20).trans ((hpres_q2 .x20 (by decide) (by decide)).trans htb.1.2.2.2.2.2.2.1)))))),
{ind}              by rw [htl_eq, reg_eq hq8r, reg_eq hq7r]; rfl,
{ind}              by rw [hq8co, hq7co, hq6co, hq5co, hq4co, hq3co, hq2co, hq1co]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp, h24, h28⟩⟩
{ind}  rcases hsel with ⟨sts, ss, hrs, ⟨hpe, hx10e, hcoe⟩ | ⟨isMax, hps, hcs, hx1s, hx16s, hx20s, hx18s, hcos, h24, h28⟩⟩
{ind}  · exact .err _ ss (stepN_trans (stepN_trans {sc_run} hrb) hrs) hpe hx10e
{ind}      (by rw [hcob] at hcoe; exact costVec_le_add_le {sc_co} (by rw [CostVec.add_assoc] at hcoe; exact hcoe) ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}  · have hinit := emit_init ss _ {p_ext_em} 29 hps hcs hx1s hx16s hx18s hx20s
{chr(10).join(ind + '    ' + ln.lstrip() for ln in ext_em_lines)}
{ind}    rcases {ext_em_last} with ⟨ste, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
{ind}    rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 15#12 (by rw [hce, hpe]; exact hc{p_ext_args})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
{ind}    have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_args + 1}) := by rw [ha1p, hpe]; rfl
{ind}    have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
{ind}    rcases mk_step_reg (by decide) (step_ADDI a1 .x11 .x0 29#12 (by rw [ha1c', ha1p']; exact hc{p_ext_args + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
{ind}    have ha2p' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_args + 2}) := by rw [ha2p, ha1p']; rfl
{ind}    have ha2c' : a2.code = loadWords CODE_BASE compilerWords := ha2c.trans ha1c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a2 .x5 .x0 3#12 (by rw [ha2c', ha2p']; exact hc{p_ext_args + 2})) with ⟨a3, ha3, ha3p, ha3c, ha3m, ha3co, ha3r⟩
{ind}    have ha3p' : a3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_args + 3}) := by rw [ha3p, ha2p']; rfl
{ind}    have ha3c' : a3.code = loadWords CODE_BASE compilerWords := ha3c.trans ha2c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a3 .x7 .x0 3#12 (by rw [ha3c', ha3p']; exact hc{p_ext_args + 3})) with ⟨a4, ha4, ha4p, ha4c, ha4m, ha4co, ha4r⟩
{ind}    have ha4p' : a4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_args + 4}) := by rw [ha4p, ha3p']; rfl
{ind}    have ha4c' : a4.code = loadWords CODE_BASE compilerWords := ha4c.trans ha3c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a4 .x13 .x0 2#12 (by rw [ha4c', ha4p']; exact hc{p_ext_args + 4})) with ⟨a5, ha5, ha5p, ha5c, ha5m, ha5co, ha5r⟩
{ind}    have ha5p' : a5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_args + 5}) := by rw [ha5p, ha4p']; rfl
{ind}    have ha5c' : a5.code = loadWords CODE_BASE compilerWords := ha5c.trans ha4c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a5 .x15 .x0 0#12 (by rw [ha5c', ha5p']; exact hc{p_ext_args + 5})) with ⟨a6, ha6, ha6p, ha6c, ha6m, ha6co, ha6r⟩
{ind}    have ha6p' : a6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext_args + 6}) := by rw [ha6p, ha5p']; rfl
{ind}    have ha6c' : a6.code = loadWords CODE_BASE compilerWords := ha6c.trans ha5c'
{ind}    have hjr := step_JAL a6 .x0 {sc.fmt_bv(21, (p_slcr - (p_ext_args + 6)) * 4)} (by rw [ha6c', ha6p']; exact hc{p_ext_args + 6}) (by decide) (by rw [ha6p']; rfl)
{ind}    rw [MachineState.setReg_x0] at hjr
{ind}    rcases mk_step_pc hjr with ⟨a7, ha7, ha7p, ha7c, ha7m, ha7co, ha7r⟩
{ind}    have hpresa : ∀ r, r ≠ .x31 → r ≠ .x11 → r ≠ .x5 → r ≠ .x7 → r ≠ .x13 → r ≠ .x15 → a7.getReg r = se.getReg r := fun r b1 b2 b3 b4 b5 b6 =>
{ind}      (ha7r r).trans ((reg_ne ha6r r b6).trans ((reg_ne ha5r r b5).trans ((reg_ne ha4r r b4).trans ((reg_ne ha3r r b3).trans ((reg_ne ha2r r b2).trans (reg_ne ha1r r b1))))))
{ind}    rcases exec_emit_single_lin_cost_ret a7 3#64 3#64 2#64 0#64 15#64
{ind}        (by rw [ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m)))))]; exact houte) (by simp)
{ind}        (ha7c.trans ha6c') (by rw [ha7p, ha6p']; rfl)
{ind}        ((hpresa .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1e)
{ind}        ((hpresa .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16e)
{ind}        ((hpresa .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20e)
{ind}        ((ha7r .x11).trans ((reg_ne ha6r .x11 (by decide)).trans ((reg_ne ha5r .x11 (by decide)).trans ((reg_ne ha4r .x11 (by decide)).trans ((reg_ne ha3r .x11 (by decide)).trans ((reg_eq ha2r).trans (by rfl)))))))
{ind}        ((ha7r .x5).trans ((reg_ne ha6r .x5 (by decide)).trans ((reg_ne ha5r .x5 (by decide)).trans ((reg_ne ha4r .x5 (by decide)).trans ((reg_eq ha3r).trans (by rfl))))))
{ind}        ((ha7r .x7).trans ((reg_ne ha6r .x7 (by decide)).trans ((reg_ne ha5r .x7 (by decide)).trans ((reg_eq ha4r).trans (by rfl)))))
{ind}        ((ha7r .x13).trans ((reg_ne ha6r .x13 (by decide)).trans ((reg_eq ha5r).trans (by rfl))))
{ind}        ((ha7r .x15).trans ((reg_eq ha6r).trans (by rfl)))
{ind}        ((ha7r .x31).trans ((reg_ne ha6r .x31 (by decide)).trans ((reg_ne ha5r .x31 (by decide)).trans ((reg_ne ha4r .x31 (by decide)).trans ((reg_ne ha3r .x31 (by decide)).trans ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl)))))))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '    ' + ln.lstrip() for ln in ext_drop.splitlines())}
{ind}    have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_extremum isMax (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[30]'(by omega)) (payload[31]'(by omega)) (payload[32]'(by omega)) (payload[33]'(by omega)) (payload[34]'(by omega)) (payload[35]'(by omega)) [] htie hden1)
{ind}    have hcost_tot : sf.cost.le (s0.cost + {{ alu := 58, mem := 48, branch := 26, mulDiv := 1 }}) := by
{ind}      rw [hcf, ha7co, ha6co, ha5co, ha4co, ha3co, ha2co, ha1co, hcoe]; rw [hcob] at hcos
{ind}      have h1 := costVec_le_add_sum {sc_co} (by rw [CostVec.add_assoc] at hcos; exact hcos)
{ind}      obtain ⟨ha, hm, hb, hd⟩ := h1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}    refine .ok _ sf
{ind}      (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans {sc_run} hrb) hrs) hre) (by rw [stepN_cons 6 se a1 ha1, stepN_cons 5 a1 a2 ha2, stepN_cons 4 a2 a3 ha3, stepN_cons 3 a3 a4 ha4, stepN_cons 2 a4 a5 ha5, stepN_cons 1 a5 a6 ha6, stepN_cons 0 a6 a7 ha7, stepN_zero])) hrf)
{ind}      hpf hx10f hcost_tot ?_
{ind}    refine ⟨_, extremumWords isMax (tieOfWord (payload[30]'(by omega)) == .largest), extremumBound, hdec, ?_,
{ind}      extremum_totalCorrect isMax _ _ _ _, extremum_withinBudget isMax _ _ _ _ hden1 hlin' hcon', extremum_nonVacuous isMax _ _ h1min hlemm hmaxm _ _⟩
{ind}    change sf.getReg .x11 = BitVec.ofNat 64 29 at hx11f
{ind}    change readOutWords sf.mem 29 = _ at houtf
{ind}    rw [hx11f, show (BitVec.ofNat 64 29).toNat = 29 from rfl, houtf]; exact decodeOut_ext isMax _"""

    ext_body_code = emit_chunk_chain_body(
        ext_infos, "(by omega)",
        ".err {st} {se} {hre} {hpe} {hx10} {hco} (fun h => h)",
        ext_body,
    )

    # ---------- 5. Contains (len 41) ----------
    p_cont = asm.labels["fam_contains"]
    p_cont_tail = asm.labels["contains_tail"]
    cont_fixed = {0: "htail.2.2.2.2.2.2.1", 1: "hw1", 5: "hw5", 6: "hw6", 7: "hw7"}
    for r in meta.checks["ext_contains"] + meta.checks["contains"]:
        cont_fixed[r.idx] = f"hw{r.idx}"
    cont_drop = emit_drop_proof(41, cont_fixed, {})

    def cont_body(ind, sc_s, sc_ht, sc_pc, sc_run, sc_co, alu, mem, br):
        return f"""{ind}rcases exec_budget_lin (reqLin := 4) (reqCon := 4) {sc_ht} {sc_pc}
{ind}    {sc_ht}.1.2.2.2.2.2.2.2.2.2.1 {sc_ht}.1.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
{ind}    hc{p_cont_tail} hc{p_cont_tail + 1} hc{p_cont_tail + 2} (by decide) (by decide) rfl rfl rfl rfl rfl with
{ind}  ⟨stb, seb, hreb, hpeb, hx10b, hcob, _⟩ | ⟨stb, sb, hrb, hpb, htb, hcob, hlin, hcon⟩
{ind}· exact .err _ seb (stepN_trans {sc_run} hreb) hpeb hx10b
{ind}    (costVec_le_add_le {sc_co} hcob ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}· have ha28 : sb.getReg .x10 + BitVec.signExtend 64 {28 * 8}#12 = IN_BASE + BitVec.ofNat 64 (8 * 28) := by rw [htb.1.2.2.2.1]; rfl
{ind}  rcases mk_step_reg (by decide) (step_LD sb .x5 .x10 {28 * 8}#12 (by rw [htb.1.1, hpb]; exact hc{p_cont_tail + 3})
{ind}    (by rw [ha28]; exact inBase_valid_dword 28 (by decide))) with ⟨o1, ho1, ho1p, ho1c, ho1m, ho1co, ho1r⟩
{ind}  have ho1p' : o1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cont_tail + 4}) := by rw [ho1p, hpb]; rfl
{ind}  have ho1c' : o1.code = loadWords CODE_BASE compilerWords := ho1c.trans htb.1.1
{ind}  have hx5_o1 : o1.getReg .x5 = payload[28]'(by omega) := (reg_eq ho1r).trans (by rw [htb.1.2.1, ha28]; exact readDword_initPureMem payload 28 (by omega) hmax)
{ind}  have hx19_o1 : o1.getReg .x19 = 5#64 := (reg_ne ho1r .x19 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.2.1
{ind}  rcases mk_step_pc (step_BLTU o1 .x19 .x5 {sc.fmt_bv(13, (pe - (p_cont_tail + 4)) * 4)} (by rw [ho1c', ho1p']; exact hc{p_cont_tail + 4}) (by decide) (fun _ => by rw [ho1p']; rfl)) with ⟨o2, ho2, ho2p, ho2c, ho2m, ho2co, ho2r⟩
{ind}  have hrun_o2 : stepN _ s0 = some o2 := stepN_trans (stepN_trans {sc_run} hrb) (by rw [stepN_cons 1 sb o1 ho1, stepN_cons 0 o1 o2 ho2, stepN_zero])
{ind}  have hco_o2 : o2.cost.le (s0.cost + {{ alu := {alu}, mem := {mem + 1}, branch := {br + 3}, mulDiv := 1 }}) := by
{ind}    rw [ho2co, ho1co, hcob]; obtain ⟨ha, hm, hb, hd⟩ := {sc_co}; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}  cases hop_bad : BitVec.ult (o1.getReg .x19) (o1.getReg .x5) with
{ind}  | true =>
{ind}    have hx1_o2 : o2.getReg .x1 = HALT_ADDR := (ho2r .x1).trans ((reg_ne ho1r .x1 (by decide)).trans htb.1.2.2.1)
{ind}    rcases exec_err o2 (ho2c.trans ho1c') (by rw [ho2p, hop_bad, ho1p']; rfl) hx1_o2 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}    exact .err _ se (stepN_trans hrun_o2 hre) hpe hx10e (costVec_le_add_le hco_o2 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}  | false =>
{ind}    have hop : (payload[28]'(by omega)).toNat ≤ 5 := by rw [hx19_o1, hx5_o1] at hop_bad; exact Nat.le_of_not_lt (of_decide_eq_false hop_bad)
{ind}    have hpres_o2 : ∀ r, r ≠ .x5 → o2.getReg r = sb.getReg r := fun r hr5 => (ho2r r).trans (reg_ne ho1r r hr5)
{ind}    rcases exec_select_cmp_base o2 (payload[28]'(by omega)) hop (ho2c.trans ho1c') (by rw [ho2p, hop_bad, ho1p']; rfl)
{ind}        ((hpres_o2 .x1 (by decide)).trans htb.1.2.2.1) ((hpres_o2 .x16 (by decide)).trans htb.1.2.2.2.2.2.1)
{ind}        ((ho2r .x5).trans hx5_o1)
{ind}        ((hpres_o2 .x20 (by decide)).trans htb.1.2.2.2.2.2.2.1) ((hpres_o2 .x21 (by decide)).trans htb.1.2.2.2.2.2.2.2.1)
{ind}        ((hpres_o2 .x22 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.1) ((hpres_o2 .x23 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.1) with
{ind}      ⟨sts, ss, hrs, hps, hcs, hx1s, hx11s, hx16s, hx20s, hx18s, hcos⟩
{ind}    rcases exec_emit_contains_after_sel ss (cmpOfWord (payload[28]'(by omega))) hcs hps hx1s
{ind}        (by rw [hx11s, hpres_o2 .x11 (by decide), htb.1.2.2.2.2.1, hlen]) hx16s hx20s hx18s with
{ind}      ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '    ' + ln.lstrip() for ln in cont_drop.splitlines())}
{ind}    have htie : (payload[35]'(by omega)).toNat ≤ 2 := by simpa [hlen] using htail.2.2.2.2.2.2.2.1
{ind}    have hden1 : 1 ≤ (payload[37]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}    have hlin' : 4 * (payload[37]'(by omega)).toNat ≤ (payload[36]'(by omega)).toNat := by simpa [hlen] using hlin
{ind}    have hcon' : 4 ≤ (payload[40]'(by omega)).toNat := by simpa [hlen] using hcon
{ind}    have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_contains (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[28]'(by omega)) (payload[35]'(by omega)) (payload[36]'(by omega)) (payload[37]'(by omega)) (payload[38]'(by omega)) (payload[39]'(by omega)) (payload[40]'(by omega)) [] hop htie hden1)
{ind}    have hcost_tot : sf.cost.le (s0.cost + {{ alu := 49, mem := 50, branch := 36, mulDiv := 1 }}) := by
{ind}      rw [hcf]; have h1 := costVec_le_add_sum hco_o2 hcos
{ind}      obtain ⟨ha, hm, hb, hd⟩ := h1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}    refine .ok _ sf (stepN_trans (stepN_trans hrun_o2 hrs) hrf) hpf hx10f hcost_tot ?_
{ind}    refine ⟨_, containsWords (cmpOfWord (payload[28]'(by omega))), containsBound, hdec, ?_,
{ind}      contains_totalCorrect _ _ _ _ _, contains_withinBudget _ _ _ _ _ hden1 hlin' hcon', contains_nonVacuous _ _ h1min hlemm hmaxm _ _ _⟩
{ind}    rw [hx11f, show (BitVec.ofNat 64 26).toNat = 26 from rfl, houtf]; exact decodeOut_contains _"""

    cont_body_code = emit_chunk_chain_body(
        cont_infos, "(by omega)",
        ".err {st} {se} {hre} {hpe} {hx10} {hco} (fun h => h)",
        cont_body,
    )

    # ---------- 6. Shared ext_contains ----------
    p_ec = asm.labels["fam_ext_contains"]
    p_ec_br = asm.labels["ext_contains_branch"]

    # ---------- 7. FirstIndex (len 65) ----------
    p_first = asm.labels["fam_first"]
    p_first_tail = asm.labels["first_tail"]
    p_fnl = asm.labels["first_neg_lo"]
    p_fnc = asm.labels["first_neg_chk"]
    first_fixed = {0: "htail.2.2.2.2.2.2.1", 1: "hw1", 5: "hw5", 6: "hw6", 7: "hw7"}
    for r in meta.checks["first"]:
        first_fixed[r.idx] = f"hw{r.idx}"
    first_drop = emit_drop_proof(
        65, first_fixed,
        {32: ("cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega))))", "hw32"),
         52: ("cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega))))", "hw52")}
    )

    def first_body(ind, sc_s, sc_ht, sc_pc, sc_run, sc_co, alu, mem, br):
        return f"""{ind}rcases exec_budget_lin (reqLin := 4) (reqCon := 6) {sc_ht} {sc_pc}
{ind}    {sc_ht}.1.2.2.2.2.2.2.2.2.2.1 {sc_ht}.1.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
{ind}    hc{p_first_tail} hc{p_first_tail + 1} hc{p_first_tail + 2} (by decide) (by decide) rfl rfl rfl rfl rfl with
{ind}  ⟨stb, seb, hreb, hpeb, hx10b, hcob, _⟩ | ⟨stb, sb, hrb, hpb, htb, hcob, hlin, hcon⟩
{ind}· exact .err _ seb (stepN_trans {sc_run} hreb) hpeb hx10b
{ind}    (costVec_le_add_le {sc_co} hcob ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}· have ha19 : sb.getReg .x10 + BitVec.signExtend 64 {19 * 8}#12 = IN_BASE + BitVec.ofNat 64 (8 * 19) := by rw [htb.1.2.2.2.1]; rfl
{ind}  rcases mk_step_reg (by decide) (step_LD sb .x5 .x10 {19 * 8}#12 (by rw [htb.1.1, hpb]; exact hc{p_first_tail + 3})
{ind}    (by rw [ha19]; exact inBase_valid_dword 19 (by decide))) with ⟨o1, ho1, ho1p, ho1c, ho1m, ho1co, ho1r⟩
{ind}  have ho1p' : o1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_first_tail + 4}) := by rw [ho1p, hpb]; rfl
{ind}  have ho1c' : o1.code = loadWords CODE_BASE compilerWords := ho1c.trans htb.1.1
{ind}  have hx5_o1 : o1.getReg .x5 = payload[19]'(by omega) := (reg_eq ho1r).trans (by rw [htb.1.2.1, ha19]; exact readDword_initPureMem payload 19 (by omega) hmax)
{ind}  have hx19_o1 : o1.getReg .x19 = 5#64 := (reg_ne ho1r .x19 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.2.1
{ind}  rcases mk_step_pc (step_BLTU o1 .x19 .x5 {sc.fmt_bv(13, (pe - (p_first_tail + 4)) * 4)} (by rw [ho1c', ho1p']; exact hc{p_first_tail + 4}) (by decide) (fun _ => by rw [ho1p']; rfl)) with ⟨o2, ho2, ho2p, ho2c, ho2m, ho2co, ho2r⟩
{ind}  have hrun_o2 : stepN _ s0 = some o2 := stepN_trans (stepN_trans {sc_run} hrb) (by rw [stepN_cons 1 sb o1 ho1, stepN_cons 0 o1 o2 ho2, stepN_zero])
{ind}  have hco_o2 : o2.cost.le (s0.cost + {{ alu := {alu}, mem := {mem + 1}, branch := {br + 3}, mulDiv := 1 }}) := by
{ind}    rw [ho2co, ho1co, hcob]; obtain ⟨ha, hm, hb, hd⟩ := {sc_co}; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}  cases hop_bad : BitVec.ult (o1.getReg .x19) (o1.getReg .x5) with
{ind}  | true =>
{ind}    rcases exec_err o2 (ho2c.trans ho1c') (by rw [ho2p, hop_bad, ho1p']; rfl) ((ho2r .x1).trans ((reg_ne ho1r .x1 (by decide)).trans htb.1.2.2.1)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}    exact .err _ se (stepN_trans hrun_o2 hre) hpe hx10e (costVec_le_add_le hco_o2 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}  | false =>
{ind}    have hop : (payload[19]'(by omega)).toNat ≤ 5 := by rw [hx19_o1, hx5_o1] at hop_bad; exact Nat.le_of_not_lt (of_decide_eq_false hop_bad)
{ind}    have ho2p' : o2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_first_tail + 5}) := by rw [ho2p, hop_bad, ho1p']; rfl
{ind}    have ho2c' : o2.code = loadWords CODE_BASE compilerWords := ho2c.trans ho1c'
{ind}    have hpres_o2 : ∀ r, r ≠ .x5 → o2.getReg r = sb.getReg r := fun r hr5 => (ho2r r).trans (reg_ne ho1r r hr5)
{ind}    have hx5_o2 : o2.getReg .x5 = payload[19]'(by omega) := (ho2r .x5).trans hx5_o1
{ind}    have hx21_o2 : o2.getReg .x21 = 2#64 := (hpres_o2 .x21 (by decide)).trans htb.1.2.2.2.2.2.2.2.1
{ind}    have hx24_o2 : o2.getReg .x24 = 7#64 := (hpres_o2 .x24 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.2.2.2.1
{ind}    -- Compute neg_op into x7 and join at first_neg_chk
{ind}    have hneg_join : ∃ (stn : Nat) (sn : MachineState), stepN stn o2 = some sn ∧
{ind}        sn.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_fnc}) ∧ sn.code = loadWords CODE_BASE compilerWords ∧
{ind}        sn.mem = initMemWords IN_BASE payload ∧
{ind}        (∀ r, r ≠ .x7 → sn.getReg r = o2.getReg r) ∧
{ind}        sn.getReg .x7 = cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega)))) ∧
{ind}        sn.cost.le (o2.cost + {{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }}) := by
{ind}      have hnw_eq := cmpNeg_word_eq (cmpOfWord (payload[19]'(by omega)))
{ind}      rw [cmpWord_cmpOfWord hop] at hnw_eq
{ind}      rcases mk_step_pc (step_BLTU o2 .x5 .x21 {sc.fmt_bv(13, (p_fnl - (p_first_tail + 5)) * 4)} (by rw [ho2c', ho2p']; exact hc{p_first_tail + 5}) (by decide) (fun _ => by rw [ho2p']; rfl)) with ⟨n1, hn1, hn1p, hn1c, hn1m, hn1co, hn1r⟩
{ind}      cases hlt2 : BitVec.ult (o2.getReg .x5) (o2.getReg .x21) with
{ind}      | true =>
{ind}        have hn1p' : n1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_fnl}) := by rw [hn1p, hlt2, ho2p']; rfl
{ind}        have hn1c' : n1.code = loadWords CODE_BASE compilerWords := hn1c.trans ho2c'
{ind}        rcases mk_step_reg (by decide) (step_XORI n1 .x7 .x5 1#12 (by rw [hn1c', hn1p']; exact hc{p_fnl})) with ⟨n2, hn2, hn2p, hn2c, hn2m, hn2co, hn2r⟩
{ind}        have hlt2' : BitVec.ult (payload[19]'(by omega)) 2#64 = true := by rw [← hx5_o2, ← hx21_o2]; exact hlt2
{ind}        refine ⟨2, n2, by rw [stepN_cons 1 o2 n1 hn1, stepN_cons 0 n1 n2 hn2, stepN_zero], by rw [hn2p, hn1p']; rfl,
{ind}          hn2c.trans hn1c', hn2m.trans (hn1m.trans (ho2m.trans (ho1m.trans htb.1.2.1))),
{ind}          fun r hr7 => (reg_ne hn2r r hr7).trans (hn1r r),
{ind}          (reg_eq hn2r).trans (by rw [hn1r .x5, hx5_o2, hnw_eq, hlt2']; rfl),
{ind}          by rw [hn2co, hn1co]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
{ind}      | false =>
{ind}        have hn1p' : n1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_first_tail + 6}) := by rw [hn1p, hlt2, ho2p']; rfl
{ind}        have hn1c' : n1.code = loadWords CODE_BASE compilerWords := hn1c.trans ho2c'
{ind}        rcases mk_step_reg (by decide) (step_SUB n1 .x7 .x24 .x5 (by rw [hn1c', hn1p']; exact hc{p_first_tail + 6})) with ⟨n2, hn2, hn2p, hn2c, hn2m, hn2co, hn2r⟩
{ind}        have hn2p' : n2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_first_tail + 7}) := by rw [hn2p, hn1p']; rfl
{ind}        have hn2c' : n2.code = loadWords CODE_BASE compilerWords := hn2c.trans hn1c'
{ind}        have hjr := step_JAL n2 .x0 {sc.fmt_bv(21, (p_fnc - (p_first_tail + 7)) * 4)} (by rw [hn2c', hn2p']; exact hc{p_first_tail + 7}) (by decide) (by rw [hn2p']; rfl)
{ind}        rw [MachineState.setReg_x0] at hjr
{ind}        rcases mk_step_pc hjr with ⟨n3, hn3, hn3p, hn3c, hn3m, hn3co, hn3r⟩
{ind}        have hlt2' : BitVec.ult (payload[19]'(by omega)) 2#64 = false := by rw [← hx5_o2, ← hx21_o2]; exact hlt2
{ind}        refine ⟨3, n3, by rw [stepN_cons 2 o2 n1 hn1, stepN_cons 1 n1 n2 hn2, stepN_cons 0 n2 n3 hn3, stepN_zero], by rw [hn3p, hn2p']; rfl,
{ind}          hn3c.trans hn2c', hn3m.trans (hn2m.trans (hn1m.trans (ho2m.trans (ho1m.trans htb.1.2.1)))),
{ind}          fun r hr7 => (hn3r r).trans ((reg_ne hn2r r hr7).trans (hn1r r)),
{ind}          (hn3r .x7).trans ((reg_eq hn2r).trans (by rw [hn1r .x24, hn1r .x5, hx24_o2, hx5_o2, hnw_eq, hlt2']; rfl)),
{ind}          by rw [hn3co, hn2co, hn1co]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
{ind}    obtain ⟨stn, sn, hrn, hpn, hcn, hmn, hpres_n, hx7_n, hcon_n⟩ := hneg_join
{ind}    have hco_n := costVec_le_add_sum hco_o2 hcon_n
{ind}    have hrun_n := stepN_trans hrun_o2 hrn
{ind}    have hx10_n : sn.getReg .x10 = IN_BASE := (hpres_n .x10 (by decide)).trans ((hpres_o2 .x10 (by decide)).trans htb.1.2.2.2.1)
{ind}    have ha32 : sn.getReg .x10 + BitVec.signExtend 64 {32 * 8}#12 = IN_BASE + BitVec.ofNat 64 (8 * 32) := by rw [hx10_n]; rfl
{ind}    rcases mk_step_reg (by decide) (step_LD sn .x6 .x10 {32 * 8}#12 (by rw [hcn, hpn]; exact hc{p_fnc}) (by rw [ha32]; exact inBase_valid_dword 32 (by decide))) with ⟨m1, hm1, hm1p, hm1c, hm1m, hm1co, hm1r⟩
{ind}    have hm1p' : m1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_fnc + 1}) := by rw [hm1p, hpn]; rfl
{ind}    have hm1c' : m1.code = loadWords CODE_BASE compilerWords := hm1c.trans hcn
{ind}    have hx6_m1 : m1.getReg .x6 = payload[32]'(by omega) := (reg_eq hm1r).trans (by rw [hmn, ha32]; exact readDword_initPureMem payload 32 (by omega) hmax)
{ind}    have hx7_m1 : m1.getReg .x7 = cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega)))) := (reg_ne hm1r .x7 (by decide)).trans hx7_n
{ind}    rcases mk_step_pc (step_BNE m1 .x6 .x7 {sc.fmt_bv(13, (pe - (p_fnc + 1)) * 4)} (by rw [hm1c', hm1p']; exact hc{p_fnc + 1}) (by decide) (fun _ => by rw [hm1p']; rfl)) with ⟨m2, hm2, hm2p, hm2c, hm2m, hm2co, hm2r⟩
{ind}    have hrun_m2 := stepN_trans hrun_n (by rw [stepN_cons 1 sn m1 hm1, stepN_cons 0 m1 m2 hm2, stepN_zero])
{ind}    have hco_m2 : m2.cost.le (s0.cost + {{ alu := {alu + 1}, mem := {mem + 2}, branch := {br + 6}, mulDiv := 1 }}) := by
{ind}      rw [hm2co, hm1co]; obtain ⟨ha, hm, hb, hd⟩ := hco_n; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}    cases h32_bad : (m1.getReg .x6 != m1.getReg .x7) with
{ind}    | true =>
{ind}      rcases exec_err m2 (hm2c.trans hm1c') (by rw [hm2p, h32_bad, hm1p']; rfl) ((hm2r .x1).trans ((reg_ne hm1r .x1 (by decide)).trans ((hpres_n .x1 (by decide)).trans ((hpres_o2 .x1 (by decide)).trans htb.1.2.2.1)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}      exact .err _ se (stepN_trans hrun_m2 hre) hpe hx10e (costVec_le_add_le hco_m2 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}    | false =>
{ind}      have hw32 : payload[32]'(by omega) = cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega)))) := by rw [hx6_m1, hx7_m1] at h32_bad; simpa [bne] using h32_bad
{ind}      have hm2p' : m2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_fnc + 2}) := by rw [hm2p, h32_bad, hm1p']; rfl
{ind}      have hm2c' : m2.code = loadWords CODE_BASE compilerWords := hm2c.trans hm1c'
{ind}      have ha52 : m2.getReg .x10 + BitVec.signExtend 64 {52 * 8}#12 = IN_BASE + BitVec.ofNat 64 (8 * 52) := by rw [hm2r .x10, reg_ne hm1r .x10 (by decide), hx10_n]; rfl
{ind}      rcases mk_step_reg (by decide) (step_LD m2 .x6 .x10 {52 * 8}#12 (by rw [hm2c', hm2p']; exact hc{p_fnc + 2}) (by rw [ha52]; exact inBase_valid_dword 52 (by decide))) with ⟨m3, hm3, hm3p, hm3c, hm3m, hm3co, hm3r⟩
{ind}      have hm3p' : m3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_fnc + 3}) := by rw [hm3p, hm2p']; rfl
{ind}      have hm3c' : m3.code = loadWords CODE_BASE compilerWords := hm3c.trans hm2c'
{ind}      have hx6_m3 : m3.getReg .x6 = payload[52]'(by omega) := (reg_eq hm3r).trans (by rw [hm2m, hm1m, hmn, ha52]; exact readDword_initPureMem payload 52 (by omega) hmax)
{ind}      have hx7_m3 : m3.getReg .x7 = cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega)))) := (reg_ne hm3r .x7 (by decide)).trans ((hm2r .x7).trans hx7_m1)
{ind}      rcases mk_step_pc (step_BNE m3 .x6 .x7 {sc.fmt_bv(13, (pe - (p_fnc + 3)) * 4)} (by rw [hm3c', hm3p']; exact hc{p_fnc + 3}) (by decide) (fun _ => by rw [hm3p']; rfl)) with ⟨m4, hm4, hm4p, hm4c, hm4m, hm4co, hm4r⟩
{ind}      have hrun_m4 := stepN_trans hrun_m2 (by rw [stepN_cons 1 m2 m3 hm3, stepN_cons 0 m3 m4 hm4, stepN_zero])
{ind}      have hco_m4 : m4.cost.le (s0.cost + {{ alu := {alu + 1}, mem := {mem + 3}, branch := {br + 7}, mulDiv := 1 }}) := by
{ind}        rw [hm4co, hm3co]; obtain ⟨ha, hm, hb, hd⟩ := hco_m2; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}      cases h52_bad : (m3.getReg .x6 != m3.getReg .x7) with
{ind}      | true =>
{ind}        rcases exec_err m4 (hm4c.trans hm3c') (by rw [hm4p, h52_bad, hm3p']; rfl) ((hm4r .x1).trans ((reg_ne hm3r .x1 (by decide)).trans ((hm2r .x1).trans ((reg_ne hm1r .x1 (by decide)).trans ((hpres_n .x1 (by decide)).trans ((hpres_o2 .x1 (by decide)).trans htb.1.2.2.1)))))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}        exact .err _ se (stepN_trans hrun_m4 hre) hpe hx10e (costVec_le_add_le hco_m4 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}      | false =>
{ind}        have hw52 : payload[52]'(by omega) = cmpWord (cmpNeg (cmpOfWord (payload[19]'(by omega)))) := by rw [hx6_m3, hx7_m3] at h52_bad; simpa [bne] using h52_bad
{ind}        have hm4p' : m4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_fnc + 4}) := by rw [hm4p, h52_bad, hm3p']; rfl
{ind}        have hm4c' : m4.code = loadWords CODE_BASE compilerWords := hm4c.trans hm3c'
{ind}        have hjr := step_JAL m4 .x0 {sc.fmt_bv(21, (p_scb - (p_fnc + 4)) * 4)} (by rw [hm4c', hm4p']; exact hc{p_fnc + 4}) (by decide) (by rw [hm4p']; rfl)
{ind}        rw [MachineState.setReg_x0] at hjr
{ind}        rcases mk_step_pc hjr with ⟨m5, hm5, hm5p, hm5c, _, hm5co, hm5r⟩
{ind}        have hpres_m5 : ∀ r, r ≠ .x6 → r ≠ .x7 → m5.getReg r = o2.getReg r := fun r h6 h7 =>
{ind}          (hm5r r).trans ((hm4r r).trans ((reg_ne hm3r r h6).trans ((hm2r r).trans ((reg_ne hm1r r h6).trans (hpres_n r h7)))))
{ind}        rcases exec_select_cmp_base m5 (payload[19]'(by omega)) hop (hm5c.trans hm4c') (by rw [hm5p, hm4p']; rfl)
{ind}            ((hpres_m5 .x1 (by decide) (by decide)).trans ((hpres_o2 .x1 (by decide)).trans htb.1.2.2.1))
{ind}            ((hpres_m5 .x16 (by decide) (by decide)).trans ((hpres_o2 .x16 (by decide)).trans htb.1.2.2.2.2.2.1))
{ind}            ((hpres_m5 .x5 (by decide) (by decide)).trans hx5_o2)
{ind}            ((hpres_m5 .x20 (by decide) (by decide)).trans ((hpres_o2 .x20 (by decide)).trans htb.1.2.2.2.2.2.2.1))
{ind}            ((hpres_m5 .x21 (by decide) (by decide)).trans hx21_o2)
{ind}            ((hpres_m5 .x22 (by decide) (by decide)).trans ((hpres_o2 .x22 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.1))
{ind}            ((hpres_m5 .x23 (by decide) (by decide)).trans ((hpres_o2 .x23 (by decide)).trans htb.1.2.2.2.2.2.2.2.2.2.1)) with
{ind}          ⟨sts, ss, hrs, hps, hcs, hx1s, hx11s, hx16s, hx20s, hx18s, hcos⟩
{ind}        rcases exec_emit_first_after_sel ss (cmpOfWord (payload[19]'(by omega))) hcs hps hx1s
{ind}            (by rw [hx11s, hpres_m5 .x11 (by decide) (by decide), hpres_o2 .x11 (by decide), htb.1.2.2.2.2.1, hlen]) hx16s hx20s hx18s with
{ind}          ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '        ' + ln.lstrip() for ln in first_drop.splitlines())}
{ind}        have htie : (payload[59]'(by omega)).toNat ≤ 2 := by simpa [hlen] using htail.2.2.2.2.2.2.2.1
{ind}        have hden1 : 1 ≤ (payload[61]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}        have hlin' : 4 * (payload[61]'(by omega)).toNat ≤ (payload[60]'(by omega)).toNat := by simpa [hlen] using hlin
{ind}        have hcon' : 6 ≤ (payload[64]'(by omega)).toNat := by simpa [hlen] using hcon
{ind}        have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_first (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[19]'(by omega)) (payload[59]'(by omega)) (payload[60]'(by omega)) (payload[61]'(by omega)) (payload[62]'(by omega)) (payload[63]'(by omega)) (payload[64]'(by omega)) [] hop htie hden1)
{ind}        have hcost_tot : sf.cost.le (s0.cost + {{ alu := 48, mem := 78, branch := 67, mulDiv := 1 }}) := by
{ind}          rw [hcf]; rw [hm5co] at hcos
{ind}          have h1 := costVec_le_add_sum hco_m4 (by rw [CostVec.add_assoc] at hcos; exact hcos)
{ind}          obtain ⟨ha, hm, hb, hd⟩ := h1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}        refine .ok _ sf (stepN_trans (stepN_trans (stepN_trans hrun_m4 (by rw [stepN_one]; exact hm5)) hrs) hrf) hpf hx10f hcost_tot ?_
{ind}        refine ⟨_, firstWords (cmpOfWord (payload[19]'(by omega))), firstBound, hdec, ?_,
{ind}          first_totalCorrect _ _ _ _ _, first_withinBudget _ _ _ _ _ hden1 hlin' hcon', first_nonVacuous _ _ h1min hlemm hmaxm _ _ _⟩
{ind}        rw [hx11f, show (BitVec.ofNat 64 26).toNat = 26 from rfl, houtf]; exact decodeOut_first _"""

    first_body_code = emit_chunk_chain_body(
        first_infos, "(by omega)",
        ".err {st} {se} {hre} {hpe} {hx10} {hco} (fun h => h)",
        first_body,
    )

    # ---------- 8. DotProduct (len 42) ----------
    p_dot = asm.labels["fam_dot"]
    p_dot_bnd = asm.labels["dot_bounds"]
    p_dot_bud = asm.labels["dot_budget"]
    p_dot_em = asm.labels["emit_dot"]
    p_dot_args = asm.labels["emit_dot_args"]
    dot_em_lines, dot_em_last = emit_emit_lines(meta.emits["dot"])
    dot_fixed = {0: "htail.2.2.2.2.2.2.1"}
    for r in meta.checks["dot"]:
        dot_fixed[r.idx] = f"hw{r.idx}"
    dot_drop = emit_drop_proof(42, dot_fixed, {})

    def dot_chunk_prop(recs):
        p = "True"
        for r in recs:
            p = f"({p} ∧ payload[{r.idx}]'(by omega) = {r.val}#64)"
        return p

    dot_p0 = dot_chunk_prop(dot_infos[0][6])
    dot_p1 = dot_chunk_prop(dot_infos[1][6])
    dot_p2 = dot_chunk_prop(dot_infos[2][6])
    dot_valid_prop = (
        f"({dot_p0} ∧ {dot_p1} ∧ {dot_p2} ∧ "
        f"(1 ≤ (payload[2]'(by omega)).toNat ∧ 1 ≤ (payload[4]'(by omega)).toNat ∧ "
        f"(payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat ∧ "
        f"(payload[4]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat ∧ "
        f"(payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat ≤ MAX_ARRAY_LEN ∧ "
        f"(payload[2]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat ∧ "
        f"(payload[4]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat) ∧ "
        f"(7 * (payload[38]'(by omega)).toNat ≤ (payload[37]'(by omega)).toNat ∧ 6 ≤ (payload[41]'(by omega)).toNat))"
    )

    # Custom chunk chain for Dot so each err branch projects out of DotValid!
    dot_err_projs = ["h.1", "h.2.1", "h.2.2.1"]
    def emit_dot_chain():
        lines = []
        cur_s, cur_ht, cur_pc, cur_run = "s0", "htail", "hpc", None
        cur_alu = cur_mem = cur_br = 0
        ind = "  "
        for ci, (thm, pc_s, pc_e, a_b, m_b, b_b, recs) in enumerate(dot_infos):
            pat = unpack_conj_pattern(recs)
            lines.append(f"{ind}rcases {thm} payload (by omega) hmax {cur_s} {cur_ht}.1 {cur_pc} with")
            lines.append(f"{ind}  ⟨stc{ci}, sec{ci}, hrec{ci}, hpec{ci}, hx10c{ci}, hcoc{ci}, hfailc{ci}⟩ | ⟨stc{ci}, sc{ci}, hrc{ci}, hpc{ci}, hcorec{ci}, hpresc{ci}, hco_ok{ci}, {pat}⟩")
            run_e = f"hrec{ci}" if cur_run is None else f"(stepN_trans {cur_run} hrec{ci})"
            co_e = (
                f"(CostVec.le_trans hcoc{ci} (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))"
                if cur_run is None
                else f"(costVec_le_add_le hco_acc{ci - 1} hcoc{ci} ⟨by decide, by decide, by decide, by decide⟩)"
            )
            lines.append(f"{ind}· exact .err _ sec{ci} {run_e} hpec{ci} hx10c{ci} {co_e} (fun h => hfailc{ci} {dot_err_projs[ci]})")
            lines.append(f"{ind}· have htailc{ci} := tailEnv_of_x6_pres {cur_ht} (hcorec{ci}.1.trans {cur_ht}.1.1.symm) (hcorec{ci}.2.1.trans {cur_ht}.1.2.1.symm) hpresc{ci}")
            cur_alu += a_b; cur_mem += m_b; cur_br += b_b
            if cur_run is None:
                lines.append(f"{ind}  have hrun_acc{ci} := hrc{ci}")
                lines.append(f"{ind}  have hco_acc{ci} : sc{ci}.cost.le (s0.cost + {{ alu := {cur_alu}, mem := {cur_mem}, branch := {cur_br}, mulDiv := 0 }}) := hco_ok{ci}")
            else:
                lines.append(f"{ind}  have hrun_acc{ci} := stepN_trans {cur_run} hrc{ci}")
                lines.append(f"{ind}  have hco_acc{ci} : sc{ci}.cost.le (s0.cost + {{ alu := {cur_alu}, mem := {cur_mem}, branch := {cur_br}, mulDiv := 0 }}) := costVec_le_add_le hco_acc{ci - 1} hco_ok{ci} ⟨by decide, by decide, by decide, by decide⟩")
            cur_s, cur_ht, cur_pc, cur_run = f"sc{ci}", f"htailc{ci}", f"hpc{ci}", f"hrun_acc{ci}"
            ind += "  "
        sc_co = f"hco_acc{len(dot_infos) - 1}"
        lines.append(f"""{ind}rcases exec_dot_bounds payload hlen hmax {cur_s} {cur_ht} {cur_pc} with
{ind}  ⟨stdb, sedb, hredb, hpedb, hx10db, hcodb, hfaildb⟩ | ⟨stdb, sdb, hrdb, hpdb, htdb, hcodb, h10, h11, hle0, hle1, hsum, hov0, hov1⟩
{ind}· exact .err _ sedb (stepN_trans {cur_run} hredb) hpedb hx10db
{ind}    (costVec_le_add_le {sc_co} hcodb ⟨by decide, by decide, by decide, by decide⟩) (fun h => hfaildb h.2.2.2.1)
{ind}· have hco_db := costVec_le_add_sum {sc_co} hcodb
{ind}  rcases exec_budget_lin (reqLin := 7) (reqCon := 6) htdb hpdb
{ind}      htdb.1.2.2.2.2.2.2.2.2.2.2.2.2.1 htdb.1.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
{ind}      hc{p_dot_bud} hc{p_dot_bud + 1} hc{p_dot_bud + 2} (by decide) (by decide) rfl rfl rfl rfl rfl with
{ind}    ⟨stb, seb, hreb, hpeb, hx10b, hcob, hfailb⟩ | ⟨stb, sb, hrb, hpb, htb, hcob, hlin, hcon⟩
{ind}  · exact .err _ seb (stepN_trans (stepN_trans {cur_run} hrdb) hreb) hpeb hx10b
{ind}      (costVec_le_add_le hco_db hcob ⟨by decide, by decide, by decide, by decide⟩) (fun h => hfailb (by simpa [hlen] using h.2.2.2.2))
{ind}  · have hinit := emit_init sb (sb.getReg .x18) {p_dot_em} 28 hpb htb.1.1 htb.1.2.2.1 htb.1.2.2.2.2.2.1 rfl htb.1.2.2.2.2.2.2.1
{chr(10).join(ind + '    ' + ln.lstrip() for ln in dot_em_lines)}
{ind}    rcases {dot_em_last} with ⟨ste, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
{ind}    rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 13#12 (by rw [hce, hpe]; exact hc{p_dot_args})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
{ind}    have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 1}) := by rw [ha1p, hpe]; rfl
{ind}    have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
{ind}    rcases mk_step_reg (by decide) (step_ADDI a1 .x11 .x0 28#12 (by rw [ha1c', ha1p']; exact hc{p_dot_args + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
{ind}    have ha2p' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 2}) := by rw [ha2p, ha1p']; rfl
{ind}    have ha2c' : a2.code = loadWords CODE_BASE compilerWords := ha2c.trans ha1c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a2 .x5 .x0 3#12 (by rw [ha2c', ha2p']; exact hc{p_dot_args + 2})) with ⟨a3, ha3, ha3p, ha3c, ha3m, ha3co, ha3r⟩
{ind}    have ha3p' : a3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 3}) := by rw [ha3p, ha2p']; rfl
{ind}    have ha3c' : a3.code = loadWords CODE_BASE compilerWords := ha3c.trans ha2c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a3 .x7 .x0 5#12 (by rw [ha3c', ha3p']; exact hc{p_dot_args + 3})) with ⟨a4, ha4, ha4p, ha4c, ha4m, ha4co, ha4r⟩
{ind}    have ha4p' : a4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 4}) := by rw [ha4p, ha3p']; rfl
{ind}    have ha4c' : a4.code = loadWords CODE_BASE compilerWords := ha4c.trans ha3c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a4 .x8 .x0 2#12 (by rw [ha4c', ha4p']; exact hc{p_dot_args + 4})) with ⟨a5, ha5, ha5p, ha5c, ha5m, ha5co, ha5r⟩
{ind}    have ha5p' : a5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 5}) := by rw [ha5p, ha4p']; rfl
{ind}    have ha5c' : a5.code = loadWords CODE_BASE compilerWords := ha5c.trans ha4c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a5 .x13 .x0 1#12 (by rw [ha5c', ha5p']; exact hc{p_dot_args + 5})) with ⟨a6, ha6, ha6p, ha6c, ha6m, ha6co, ha6r⟩
{ind}    have ha6p' : a6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 6}) := by rw [ha6p, ha5p']; rfl
{ind}    have ha6c' : a6.code = loadWords CODE_BASE compilerWords := ha6c.trans ha5c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a6 .x15 .x0 1#12 (by rw [ha6c', ha6p']; exact hc{p_dot_args + 6})) with ⟨a7, ha7, ha7p, ha7c, ha7m, ha7co, ha7r⟩
{ind}    have ha7p' : a7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 7}) := by rw [ha7p, ha6p']; rfl
{ind}    have ha7c' : a7.code = loadWords CODE_BASE compilerWords := ha7c.trans ha6c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI a7 .x17 .x0 1#12 (by rw [ha7c', ha7p']; exact hc{p_dot_args + 7})) with ⟨a8, ha8, ha8p, ha8c, ha8m, ha8co, ha8r⟩
{ind}    have ha8p' : a8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_args + 8}) := by rw [ha8p, ha7p']; rfl
{ind}    have ha8c' : a8.code = loadWords CODE_BASE compilerWords := ha8c.trans ha7c'
{ind}    have hjr := step_JAL a8 .x0 {sc.fmt_bv(21, (p_lcr - (p_dot_args + 8)) * 4)} (by rw [ha8c', ha8p']; exact hc{p_dot_args + 8}) (by decide) (by rw [ha8p']; rfl)
{ind}    rw [MachineState.setReg_x0] at hjr
{ind}    rcases mk_step_pc hjr with ⟨a9, ha9, ha9p, ha9c, ha9m, ha9co, ha9r⟩
{ind}    have hpresa : ∀ r, r ≠ .x31 → r ≠ .x11 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x13 → r ≠ .x15 → r ≠ .x17 → a9.getReg r = se.getReg r := fun r b1 b2 b3 b4 b5 b6 b7 b8 =>
{ind}      (ha9r r).trans ((reg_ne ha8r r b8).trans ((reg_ne ha7r r b7).trans ((reg_ne ha6r r b6).trans ((reg_ne ha5r r b5).trans ((reg_ne ha4r r b4).trans ((reg_ne ha3r r b3).trans ((reg_ne ha2r r b2).trans (reg_ne ha1r r b1))))))))
{ind}    rcases exec_emit_lin_cost_ret a9 3#64 5#64 2#64 1#64 1#64 1#64 13#64
{ind}        (by rw [ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m)))))))]; exact houte) (by decide)
{ind}        (ha9c.trans ha8c') (by rw [ha9p, ha8p']; rfl)
{ind}        ((hpresa .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1e)
{ind}        ((hpresa .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16e)
{ind}        ((hpresa .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20e)
{ind}        ((ha9r .x11).trans ((reg_ne ha8r .x11 (by decide)).trans ((reg_ne ha7r .x11 (by decide)).trans ((reg_ne ha6r .x11 (by decide)).trans ((reg_ne ha5r .x11 (by decide)).trans ((reg_ne ha4r .x11 (by decide)).trans ((reg_ne ha3r .x11 (by decide)).trans ((reg_eq ha2r).trans (by rfl)))))))))
{ind}        ((ha9r .x5).trans ((reg_ne ha8r .x5 (by decide)).trans ((reg_ne ha7r .x5 (by decide)).trans ((reg_ne ha6r .x5 (by decide)).trans ((reg_ne ha5r .x5 (by decide)).trans ((reg_ne ha4r .x5 (by decide)).trans ((reg_eq ha3r).trans (by rfl))))))))
{ind}        ((ha9r .x7).trans ((reg_ne ha8r .x7 (by decide)).trans ((reg_ne ha7r .x7 (by decide)).trans ((reg_ne ha6r .x7 (by decide)).trans ((reg_ne ha5r .x7 (by decide)).trans ((reg_eq ha4r).trans (by rfl)))))))
{ind}        ((ha9r .x8).trans ((reg_ne ha8r .x8 (by decide)).trans ((reg_ne ha7r .x8 (by decide)).trans ((reg_ne ha6r .x8 (by decide)).trans ((reg_eq ha5r).trans (by rfl))))))
{ind}        ((ha9r .x13).trans ((reg_ne ha8r .x13 (by decide)).trans ((reg_ne ha7r .x13 (by decide)).trans ((reg_eq ha6r).trans (by rfl)))))
{ind}        ((ha9r .x15).trans ((reg_ne ha8r .x15 (by decide)).trans ((reg_eq ha7r).trans (by rfl))))
{ind}        ((ha9r .x17).trans ((reg_eq ha8r).trans (by rfl)))
{ind}        ((ha9r .x31).trans ((reg_ne ha8r .x31 (by decide)).trans ((reg_ne ha7r .x31 (by decide)).trans ((reg_ne ha6r .x31 (by decide)).trans ((reg_ne ha5r .x31 (by decide)).trans ((reg_ne ha4r .x31 (by decide)).trans ((reg_ne ha3r .x31 (by decide)).trans ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl)))))))))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '    ' + ln.lstrip() for ln in dot_drop.splitlines())}
{ind}    have htie : (payload[36]'(by omega)).toNat ≤ 2 := by simpa [hlen] using htail.2.2.2.2.2.2.2.1
{ind}    have hden1 : 1 ≤ (payload[38]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}    have hlin' : 7 * (payload[38]'(by omega)).toNat ≤ (payload[37]'(by omega)).toNat := by simpa [hlen] using hlin
{ind}    have hcon' : 6 ≤ (payload[41]'(by omega)).toNat := by simpa [hlen] using hcon
{ind}    have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_dot (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[4]'(by omega)) (payload[5]'(by omega)) (payload[36]'(by omega)) (payload[37]'(by omega)) (payload[38]'(by omega)) (payload[39]'(by omega)) (payload[40]'(by omega)) (payload[41]'(by omega)) [] htie hden1)
{ind}    have hcost_tot : sf.cost.le (s0.cost + {{ alu := 56, mem := 63, branch := 44, mulDiv := 1 }}) := by
{ind}      rw [hcf, ha9co, ha8co, ha7co, ha6co, ha5co, ha4co, ha3co, ha2co, ha1co, hcoe, hcob]
{ind}      obtain ⟨ha, hm, hb, hd⟩ := hco_db; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}    refine .ok _ sf
{ind}      (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans {cur_run} hrdb) hrb) hre)
{ind}        (by rw [stepN_cons 8 se a1 ha1, stepN_cons 7 a1 a2 ha2, stepN_cons 6 a2 a3 ha3, stepN_cons 5 a3 a4 ha4, stepN_cons 4 a4 a5 ha5, stepN_cons 3 a5 a6 ha6, stepN_cons 2 a6 a7 ha7, stepN_cons 1 a7 a8 ha8, stepN_cons 0 a8 a9 ha9, stepN_zero])) hrf)
{ind}      hpf hx10f hcost_tot ?_
{ind}    refine ⟨_, dotWords, dotBound, hdec, ?_,
{ind}      dot_totalCorrect _ _ _ _ _ _, dot_withinBudget _ _ _ _ _ _ hden1 hlin' hcon', dot_nonVacuous _ _ _ _ h10 hle0 h11 hle1 hsum hov0 hov1 _ _⟩
{ind}    change sf.getReg .x11 = BitVec.ofNat 64 28 at hx11f
{ind}    change readOutWords sf.mem 28 = _ at houtf
{ind}    rw [hx11f, show (BitVec.ofNat 64 28).toNat = 28 from rfl, houtf]; exact decodeOut_dot""")
        return "\n".join(lines)

    # ---------- 9. BinarySearch (len 76) ----------
    p_bs = asm.labels["fam_bsearch"]
    p_bs_bud = asm.labels["bsearch_budget"]
    p_bs_em = asm.labels["emit_bsearch"]
    p_bs_args = asm.labels["emit_bsearch_args"]
    bs_em_lines, bs_em_last = emit_emit_lines(meta.emits["bsearch"])
    bs_fixed = {0: "htail.2.2.2.2.2.2.1", 1: "hw1", 5: "hw5", 6: "hw6", 70: "hw70"}
    for r in meta.checks["bsearch"]:
        bs_fixed[r.idx] = f"hw{r.idx}"
    bs_drop = emit_drop_proof(76, bs_fixed, {})

    def bs_body(ind, sc_s, sc_ht, sc_pc, sc_run, sc_co, alu, mem, br):
        return f"""{ind}rcases mk_step_pc (step_BNE {sc_s} .x8 .x0 {sc.fmt_bv(13, (pe - p_bs_bud) * 4)} (by rw [{sc_ht}.1.1, {sc_pc}]; exact hc{p_bs_bud}) (by decide) (fun _ => by rw [{sc_pc}]; rfl)) with ⟨b1, hb1, hb1p, hb1c, hb1m, hb1co, hb1r⟩
{ind}have hx8_s : {sc_s}.getReg .x8 = payload[70]'(by omega) := by rw [{sc_ht}.2.2.1]; simp [hlen]
{ind}cases ht0 : ({sc_s}.getReg .x8 != {sc_s}.getReg .x0) with
{ind}| true =>
{ind}  rcases exec_err b1 (hb1c.trans {sc_ht}.1.1) (by rw [hb1p, ht0, {sc_pc}]; rfl) ((hb1r .x1).trans {sc_ht}.1.2.2.1) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}  exact .err _ se (stepN_trans (stepN_trans {sc_run} (by rw [stepN_one]; exact hb1)) hre) hpe hx10e
{ind}    (by rw [hb1co] at hcoe; exact costVec_le_add_le {sc_co} (by rw [CostVec.add_assoc] at hcoe; exact hcoe) ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}| false =>
{ind}  have hw70 : payload[70]'(by omega) = 0#64 := by rw [hx8_s, MachineState.getReg_x0] at ht0; simpa [bne] using ht0
{ind}  have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_bud + 1}) := by rw [hb1p, ht0, {sc_pc}]; rfl
{ind}  have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans {sc_ht}.1.1
{ind}  have hx27_b1 : b1.getReg .x27 = IN_BASE + BitVec.ofNat 64 (8 * payload.length) := (hb1r .x27).trans {sc_ht}.2.1
{ind}  have ha73 : b1.getReg .x27 + BitVec.signExtend 64 {sc.fmt_bv(12, -24)} = IN_BASE + BitVec.ofNat 64 (8 * 73) := by
{ind}    rw [hx27_b1]; simpa [hlen] using ptr_sub_const payload.length 3 {sc.fmt_bv(12, -24)} rfl (by omega) hmax (by decide)
{ind}  rcases mk_step_reg (by decide) (step_LD b1 .x5 .x27 {sc.fmt_bv(12, -24)} (by rw [hb1c', hb1p']; exact hc{p_bs_bud + 1}) (by rw [ha73]; exact inBase_valid_dword 73 (by decide))) with ⟨b2, hb2, hb2p, hb2c, hb2m, hb2co, hb2r⟩
{ind}  have hb2p' : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_bud + 2}) := by rw [hb2p, hb1p']; rfl
{ind}  have hb2c' : b2.code = loadWords CODE_BASE compilerWords := hb2c.trans hb1c'
{ind}  have hx5_b2 : b2.getReg .x5 = payload[73]'(by omega) := (reg_eq hb2r).trans (by rw [hb1m, {sc_ht}.1.2.1, ha73]; exact readDword_initPureMem payload 73 (by omega) hmax)
{ind}  rcases mk_step_reg (by decide) (step_ADDI b2 .x6 .x0 10#12 (by rw [hb2c', hb2p']; exact hc{p_bs_bud + 2})) with ⟨b3, hb3, hb3p, hb3c, hb3m, hb3co, hb3r⟩
{ind}  have hb3p' : b3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_bud + 3}) := by rw [hb3p, hb2p']; rfl
{ind}  have hb3c' : b3.code = loadWords CODE_BASE compilerWords := hb3c.trans hb2c'
{ind}  have hx5_b3 : b3.getReg .x5 = payload[73]'(by omega) := (reg_ne hb3r .x5 (by decide)).trans hx5_b2
{ind}  have hx6_b3 : b3.getReg .x6 = 10#64 := (reg_eq hb3r).trans (by rfl)
{ind}  rcases mk_step_pc (step_BLTU b3 .x5 .x6 {sc.fmt_bv(13, (pe - (p_bs_bud + 3)) * 4)} (by rw [hb3c', hb3p']; exact hc{p_bs_bud + 3}) (by decide) (fun _ => by rw [hb3p']; rfl)) with ⟨b4, hb4, hb4p, hb4c, hb4m, hb4co, hb4r⟩
{ind}  have hrun_b4 := stepN_trans {sc_run} (by rw [stepN_cons 3 {sc_s} b1 hb1, stepN_cons 2 b1 b2 hb2, stepN_cons 1 b2 b3 hb3, stepN_cons 0 b3 b4 hb4, stepN_zero])
{ind}  have hco_b4 : b4.cost.le (s0.cost + {{ alu := {alu + 1}, mem := {mem + 1}, branch := {br + 2}, mulDiv := 0 }}) := by
{ind}    rw [hb4co, hb3co, hb2co, hb1co]; obtain ⟨ha, hm, hb, hd⟩ := {sc_co}; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}  cases hlog_bad : BitVec.ult (b3.getReg .x5) (b3.getReg .x6) with
{ind}  | true =>
{ind}    rcases exec_err b4 (hb4c.trans hb3c') (by rw [hb4p, hlog_bad, hb3p']; rfl) ((hb4r .x1).trans ((reg_ne hb3r .x1 (by decide)).trans ((reg_ne hb2r .x1 (by decide)).trans ((hb1r .x1).trans {sc_ht}.1.2.2.1)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}    exact .err _ se (stepN_trans hrun_b4 hre) hpe hx10e (costVec_le_add_le hco_b4 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}  | false =>
{ind}    have hlog : 10 ≤ (payload[73]'(by omega)).toNat := by rw [hx5_b3, hx6_b3] at hlog_bad; exact Nat.le_of_not_lt (of_decide_eq_false hlog_bad)
{ind}    have hb4p' : b4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_bud + 4}) := by rw [hb4p, hlog_bad, hb3p']; rfl
{ind}    have hb4c' : b4.code = loadWords CODE_BASE compilerWords := hb4c.trans hb3c'
{ind}    rcases mk_step_reg (by decide) (step_ADDI b4 .x6 .x0 14#12 (by rw [hb4c', hb4p']; exact hc{p_bs_bud + 4})) with ⟨b5, hb5, hb5p, hb5c, hb5m, hb5co, hb5r⟩
{ind}    have hb5p' : b5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_bud + 5}) := by rw [hb5p, hb4p']; rfl
{ind}    have hb5c' : b5.code = loadWords CODE_BASE compilerWords := hb5c.trans hb4c'
{ind}    have hx30_b5 : b5.getReg .x30 = payload[75]'(by omega) := by
{ind}      rw [reg_ne hb5r .x30 (by decide), hb4r .x30, reg_ne hb3r .x30 (by decide), reg_ne hb2r .x30 (by decide), hb1r .x30, {sc_ht}.2.2.2.2.2.1]; simp [hlen]
{ind}    have hx6_b5 : b5.getReg .x6 = 14#64 := (reg_eq hb5r).trans (by rfl)
{ind}    rcases mk_step_pc (step_BLTU b5 .x30 .x6 {sc.fmt_bv(13, (pe - (p_bs_bud + 5)) * 4)} (by rw [hb5c', hb5p']; exact hc{p_bs_bud + 5}) (by decide) (fun _ => by rw [hb5p']; rfl)) with ⟨b6, hb6, hb6p, hb6c, hb6m, hb6co, hb6r⟩
{ind}    have hrun_b6 := stepN_trans hrun_b4 (by rw [stepN_cons 1 b4 b5 hb5, stepN_cons 0 b5 b6 hb6, stepN_zero])
{ind}    have hco_b6 : b6.cost.le (s0.cost + {{ alu := {alu + 2}, mem := {mem + 1}, branch := {br + 3}, mulDiv := 0 }}) := by
{ind}      rw [hb6co, hb5co]; obtain ⟨ha, hm, hb, hd⟩ := hco_b4; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}    have hpres_b6 : ∀ r, r ≠ .x5 → r ≠ .x6 → b6.getReg r = {sc_s}.getReg r := fun r h5 h6 =>
{ind}      (hb6r r).trans ((reg_ne hb5r r h6).trans ((hb4r r).trans ((reg_ne hb3r r h6).trans ((reg_ne hb2r r h5).trans (hb1r r)))))
{ind}    cases hcon_bad : BitVec.ult (b5.getReg .x30) (b5.getReg .x6) with
{ind}    | true =>
{ind}      rcases exec_err b6 (hb6c.trans hb5c') (by rw [hb6p, hcon_bad, hb5p']; rfl) ((hpres_b6 .x1 (by decide) (by decide)).trans {sc_ht}.1.2.2.1) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
{ind}      exact .err _ se (stepN_trans hrun_b6 hre) hpe hx10e (costVec_le_add_le hco_b6 hcoe ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
{ind}    | false =>
{ind}      have hcon : 14 ≤ (payload[75]'(by omega)).toNat := by rw [hx30_b5, hx6_b5] at hcon_bad; exact Nat.le_of_not_lt (of_decide_eq_false hcon_bad)
{ind}      have hinit := emit_init b6 (b6.getReg .x18) {p_bs_em} 30 (by rw [hb6p, hcon_bad, hb5p']; rfl) (hb6c.trans hb5c')
{ind}        ((hpres_b6 .x1 (by decide) (by decide)).trans {sc_ht}.1.2.2.1) ((hpres_b6 .x16 (by decide) (by decide)).trans {sc_ht}.1.2.2.2.2.2.1) rfl ((hpres_b6 .x20 (by decide) (by decide)).trans {sc_ht}.1.2.2.2.2.2.2.1)
{chr(10).join(ind + '      ' + ln.lstrip() for ln in bs_em_lines)}
{ind}      rcases {bs_em_last} with ⟨ste, se, hre, hpe, hce, hx1e, hx16e, _, hx20e, _, hcoe, houte⟩
{ind}      rcases mk_step_reg (by decide) (step_ADDI se .x31 .x0 17#12 (by rw [hce, hpe]; exact hc{p_bs_args})) with ⟨a1, ha1, ha1p, ha1c, ha1m, ha1co, ha1r⟩
{ind}      have ha1p' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 1}) := by rw [ha1p, hpe]; rfl
{ind}      have ha1c' : a1.code = loadWords CODE_BASE compilerWords := ha1c.trans hce
{ind}      rcases mk_step_reg (by decide) (step_ADDI a1 .x11 .x0 30#12 (by rw [ha1c', ha1p']; exact hc{p_bs_args + 1})) with ⟨a2, ha2, ha2p, ha2c, ha2m, ha2co, ha2r⟩
{ind}      have ha2p' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 2}) := by rw [ha2p, ha1p']; rfl
{ind}      have ha2c' : a2.code = loadWords CODE_BASE compilerWords := ha2c.trans ha1c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a2 .x5 .x0 0#12 (by rw [ha2c', ha2p']; exact hc{p_bs_args + 2})) with ⟨a3, ha3, ha3p, ha3c, ha3m, ha3co, ha3r⟩
{ind}      have ha3p' : a3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 3}) := by rw [ha3p, ha2p']; rfl
{ind}      have ha3c' : a3.code = loadWords CODE_BASE compilerWords := ha3c.trans ha2c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a3 .x6 .x0 5#12 (by rw [ha3c', ha3p']; exact hc{p_bs_args + 3})) with ⟨a4, ha4, ha4p, ha4c, ha4m, ha4co, ha4r⟩
{ind}      have ha4p' : a4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 4}) := by rw [ha4p, ha3p']; rfl
{ind}      have ha4c' : a4.code = loadWords CODE_BASE compilerWords := ha4c.trans ha3c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a4 .x7 .x0 8#12 (by rw [ha4c', ha4p']; exact hc{p_bs_args + 4})) with ⟨a5, ha5, ha5p, ha5c, ha5m, ha5co, ha5r⟩
{ind}      have ha5p' : a5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 5}) := by rw [ha5p, ha4p']; rfl
{ind}      have ha5c' : a5.code = loadWords CODE_BASE compilerWords := ha5c.trans ha4c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a5 .x8 .x0 0#12 (by rw [ha5c', ha5p']; exact hc{p_bs_args + 5})) with ⟨a6, ha6, ha6p, ha6c, ha6m, ha6co, ha6r⟩
{ind}      have ha6p' : a6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 6}) := by rw [ha6p, ha5p']; rfl
{ind}      have ha6c' : a6.code = loadWords CODE_BASE compilerWords := ha6c.trans ha5c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a6 .x9 .x0 1#12 (by rw [ha6c', ha6p']; exact hc{p_bs_args + 6})) with ⟨a7, ha7, ha7p, ha7c, ha7m, ha7co, ha7r⟩
{ind}      have ha7p' : a7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 7}) := by rw [ha7p, ha6p']; rfl
{ind}      have ha7c' : a7.code = loadWords CODE_BASE compilerWords := ha7c.trans ha6c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a7 .x12 .x0 1#12 (by rw [ha7c', ha7p']; exact hc{p_bs_args + 7})) with ⟨a8, ha8, ha8p, ha8c, ha8m, ha8co, ha8r⟩
{ind}      have ha8p' : a8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 8}) := by rw [ha8p, ha7p']; rfl
{ind}      have ha8c' : a8.code = loadWords CODE_BASE compilerWords := ha8c.trans ha7c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a8 .x13 .x0 0#12 (by rw [ha8c', ha8p']; exact hc{p_bs_args + 8})) with ⟨a9, ha9, ha9p, ha9c, ha9m, ha9co, ha9r⟩
{ind}      have ha9p' : a9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 9}) := by rw [ha9p, ha8p']; rfl
{ind}      have ha9c' : a9.code = loadWords CODE_BASE compilerWords := ha9c.trans ha8c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a9 .x14 .x0 4#12 (by rw [ha9c', ha9p']; exact hc{p_bs_args + 9})) with ⟨a10, ha10, ha10p, ha10c, ha10m, ha10co, ha10r⟩
{ind}      have ha10p' : a10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 10}) := by rw [ha10p, ha9p']; rfl
{ind}      have ha10c' : a10.code = loadWords CODE_BASE compilerWords := ha10c.trans ha9c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a10 .x15 .x0 5#12 (by rw [ha10c', ha10p']; exact hc{p_bs_args + 10})) with ⟨a11, ha11, ha11p, ha11c, ha11m, ha11co, ha11r⟩
{ind}      have ha11p' : a11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 11}) := by rw [ha11p, ha10p']; rfl
{ind}      have ha11c' : a11.code = loadWords CODE_BASE compilerWords := ha11c.trans ha10c'
{ind}      rcases mk_step_reg (by decide) (step_ADDI a11 .x17 .x0 0#12 (by rw [ha11c', ha11p']; exact hc{p_bs_args + 11})) with ⟨a12, ha12, ha12p, ha12c, ha12m, ha12co, ha12r⟩
{ind}      have ha12p' : a12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs_args + 12}) := by rw [ha12p, ha11p']; rfl
{ind}      have ha12c' : a12.code = loadWords CODE_BASE compilerWords := ha12c.trans ha11c'
{ind}      have hjr := step_JAL a12 .x0 {sc.fmt_bv(21, (p_cr - (p_bs_args + 12)) * 4)} (by rw [ha12c', ha12p']; exact hc{p_bs_args + 12}) (by decide) (by rw [ha12p']; rfl)
{ind}      rw [MachineState.setReg_x0] at hjr
{ind}      rcases mk_step_pc hjr with ⟨a13, ha13, ha13p, ha13c, ha13m, ha13co, ha13r⟩
{ind}      have hpresa : ∀ r, r ≠ .x31 → r ≠ .x11 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x17 → a13.getReg r = se.getReg r :=
{ind}        fun r q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 =>
{ind}          (ha13r r).trans ((reg_ne ha12r r q12).trans ((reg_ne ha11r r q11).trans ((reg_ne ha10r r q10).trans ((reg_ne ha9r r q9).trans
{ind}            ((reg_ne ha8r r q8).trans ((reg_ne ha7r r q7).trans ((reg_ne ha6r r q6).trans ((reg_ne ha5r r q5).trans
{ind}              ((reg_ne ha4r r q4).trans ((reg_ne ha3r r q3).trans ((reg_ne ha2r r q2).trans (reg_ne ha1r r q1))))))))))))
{ind}      rcases exec_emit_cost_ret a13 0#64 5#64 8#64 0#64 1#64 1#64 0#64 4#64 5#64 0#64 17#64
{ind}          (by rw [ha13m.trans (ha12m.trans (ha11m.trans (ha10m.trans (ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m)))))))))))]; exact houte) (by decide)
{ind}          (ha13c.trans ha12c') (by rw [ha13p, ha12p']; rfl)
{ind}          ((hpresa .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1e)
{ind}          ((hpresa .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16e)
{ind}          ((hpresa .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20e)
{ind}          ((ha13r .x11).trans ((reg_ne ha12r .x11 (by decide)).trans ((reg_ne ha11r .x11 (by decide)).trans ((reg_ne ha10r .x11 (by decide)).trans ((reg_ne ha9r .x11 (by decide)).trans ((reg_ne ha8r .x11 (by decide)).trans ((reg_ne ha7r .x11 (by decide)).trans ((reg_ne ha6r .x11 (by decide)).trans ((reg_ne ha5r .x11 (by decide)).trans ((reg_ne ha4r .x11 (by decide)).trans ((reg_ne ha3r .x11 (by decide)).trans ((reg_eq ha2r).trans (by rfl)))))))))))))
{ind}          ((ha13r .x5).trans ((reg_ne ha12r .x5 (by decide)).trans ((reg_ne ha11r .x5 (by decide)).trans ((reg_ne ha10r .x5 (by decide)).trans ((reg_ne ha9r .x5 (by decide)).trans ((reg_ne ha8r .x5 (by decide)).trans ((reg_ne ha7r .x5 (by decide)).trans ((reg_ne ha6r .x5 (by decide)).trans ((reg_ne ha5r .x5 (by decide)).trans ((reg_ne ha4r .x5 (by decide)).trans ((reg_eq ha3r).trans (by rfl))))))))))))
{ind}          ((ha13r .x6).trans ((reg_ne ha12r .x6 (by decide)).trans ((reg_ne ha11r .x6 (by decide)).trans ((reg_ne ha10r .x6 (by decide)).trans ((reg_ne ha9r .x6 (by decide)).trans ((reg_ne ha8r .x6 (by decide)).trans ((reg_ne ha7r .x6 (by decide)).trans ((reg_ne ha6r .x6 (by decide)).trans ((reg_ne ha5r .x6 (by decide)).trans ((reg_eq ha4r).trans (by rfl)))))))))))
{ind}          ((ha13r .x7).trans ((reg_ne ha12r .x7 (by decide)).trans ((reg_ne ha11r .x7 (by decide)).trans ((reg_ne ha10r .x7 (by decide)).trans ((reg_ne ha9r .x7 (by decide)).trans ((reg_ne ha8r .x7 (by decide)).trans ((reg_ne ha7r .x7 (by decide)).trans ((reg_ne ha6r .x7 (by decide)).trans ((reg_eq ha5r).trans (by rfl))))))))))
{ind}          ((ha13r .x8).trans ((reg_ne ha12r .x8 (by decide)).trans ((reg_ne ha11r .x8 (by decide)).trans ((reg_ne ha10r .x8 (by decide)).trans ((reg_ne ha9r .x8 (by decide)).trans ((reg_ne ha8r .x8 (by decide)).trans ((reg_ne ha7r .x8 (by decide)).trans ((reg_eq ha6r).trans (by rfl)))))))))
{ind}          ((ha13r .x9).trans ((reg_ne ha12r .x9 (by decide)).trans ((reg_ne ha11r .x9 (by decide)).trans ((reg_ne ha10r .x9 (by decide)).trans ((reg_ne ha9r .x9 (by decide)).trans ((reg_ne ha8r .x9 (by decide)).trans ((reg_eq ha7r).trans (by rfl))))))))
{ind}          ((ha13r .x12).trans ((reg_ne ha12r .x12 (by decide)).trans ((reg_ne ha11r .x12 (by decide)).trans ((reg_ne ha10r .x12 (by decide)).trans ((reg_ne ha9r .x12 (by decide)).trans ((reg_eq ha8r).trans (by rfl)))))))
{ind}          ((ha13r .x13).trans ((reg_ne ha12r .x13 (by decide)).trans ((reg_ne ha11r .x13 (by decide)).trans ((reg_ne ha10r .x13 (by decide)).trans ((reg_eq ha9r).trans (by rfl))))))
{ind}          ((ha13r .x14).trans ((reg_ne ha12r .x14 (by decide)).trans ((reg_ne ha11r .x14 (by decide)).trans ((reg_eq ha10r).trans (by rfl)))))
{ind}          ((ha13r .x15).trans ((reg_ne ha12r .x15 (by decide)).trans ((reg_eq ha11r).trans (by rfl))))
{ind}          ((ha13r .x17).trans ((reg_eq ha12r).trans (by rfl)))
{ind}          ((ha13r .x31).trans ((reg_ne ha12r .x31 (by decide)).trans ((reg_ne ha11r .x31 (by decide)).trans ((reg_ne ha10r .x31 (by decide)).trans ((reg_ne ha9r .x31 (by decide)).trans ((reg_ne ha8r .x31 (by decide)).trans ((reg_ne ha7r .x31 (by decide)).trans ((reg_ne ha6r .x31 (by decide)).trans ((reg_ne ha5r .x31 (by decide)).trans ((reg_ne ha4r .x31 (by decide)).trans ((reg_ne ha3r .x31 (by decide)).trans ((reg_ne ha2r .x31 (by decide)).trans ((reg_eq ha1r).trans (by rfl)))))))))))))) with ⟨stf, sf, hrf, hpf, hx10f, hx11f, hcf, houtf⟩
{chr(10).join(ind + '      ' + ln.lstrip() for ln in bs_drop.splitlines())}
{ind}      have hden1 : 1 ≤ (payload[72]'(by omega)).toNat := by simpa [hlen] using htail.2.2.2.2.2.2.2.2.1
{ind}      have hdec := decodeSpecWire_of_prefix (ws := payload) (by rw [hpay_eq]; exact decodeSpecWirePrefix_bsearch (payload[2]'(by omega)) (payload[3]'(by omega)) (payload[71]'(by omega)) (payload[72]'(by omega)) (payload[73]'(by omega)) (payload[74]'(by omega)) (payload[75]'(by omega)) [] hden1)
{ind}      have hcost_tot : sf.cost.le (s0.cost + {{ alu := 65, mem := 95, branch := 69, mulDiv := 0 }}) := by
{ind}        rw [hcf, ha13co, ha12co, ha11co, ha10co, ha9co, ha8co, ha7co, ha6co, ha5co, ha4co, ha3co, ha2co, ha1co, hcoe]
{ind}        obtain ⟨ha, hm, hb, hd⟩ := hco_b6; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
{ind}      refine .ok _ sf
{ind}        (stepN_trans (stepN_trans (stepN_trans hrun_b6 hre)
{ind}          (by rw [stepN_cons 12 se a1 ha1, stepN_cons 11 a1 a2 ha2, stepN_cons 10 a2 a3 ha3, stepN_cons 9 a3 a4 ha4,
{ind}                  stepN_cons 8 a4 a5 ha5, stepN_cons 7 a5 a6 ha6, stepN_cons 6 a6 a7 ha7, stepN_cons 5 a7 a8 ha8,
{ind}                  stepN_cons 4 a8 a9 ha9, stepN_cons 3 a9 a10 ha10, stepN_cons 2 a10 a11 ha11, stepN_cons 1 a11 a12 ha12,
{ind}                  stepN_cons 0 a12 a13 ha13, stepN_zero])) hrf)
{ind}        hpf hx10f hcost_tot ?_
{ind}      refine ⟨_, bsearchWords, bsearchBound, hdec, ?_,
{ind}        bsearch_totalCorrect _ _ _, bsearch_withinBudget _ _ _ hden1 hlog hcon, bsearch_nonVacuous _ _ h1min hlemm hmaxm _⟩
{ind}      change sf.getReg .x11 = BitVec.ofNat 64 30 at hx11f
{ind}      change readOutWords sf.mem 30 = _ at houtf
{ind}      rw [hx11f, show (BitVec.ofNat 64 30).toNat = 30 from rfl, houtf]; exact decodeOut_bsearch"""

    bs_body_code = emit_chunk_chain_body(
        bs_infos, "(by omega)",
        ".err {st} {se} {hre} {hpe} {hx10} {hco} (fun h => h)",
        bs_body,
    )

    return f"""
/-! ## Per-Family Soundness Theorems (All 8 Pure procgen.rs Families) -/

private inductive FamDone (payload : List Word) (s0 : MachineState) (aluB memB brB mdB : Nat) (P : Prop) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := aluB, mem := memB, branch := brB, mulDiv := mdB }}))
      (hfail : ¬ P)
  | ok (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 0#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := aluB, mem := memB, branch := brB, mulDiv := mdB }}))
      (hsound : ∃ spec outWords outBound,
        decodeSpecWire payload = some spec ∧
        decodeCompilerOutWire (readOutWords s'.mem (s'.getReg .x11).toNat) = some (outWords, outBound) ∧
        TotalCorrect spec outWords outBound ∧ WithinBudget spec outBound ∧ NonVacuous spec)

{sc_chk_code}
{sum_chk_code}
{cnt_chk_code}
{ec_chk_code}
{ext_chk_code}
{cont_chk_code}
{dot_chk_code}
{first_chk_code}
{bs_chk_code}

private theorem exec_fam_sum (payload : List Word) (hlen : payload.length = 28)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sum}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (hw8 : payload[8]'(by omega) = 1#64) (hw9 : payload[9]'(by omega) = 2#64)
    (hw10 : payload[10]'(by omega) = 0#64) (hw11 : payload[11]'(by omega) = 4#64)
    (hw12 : payload[12]'(by omega) = 0#64) (hw14 : payload[14]'(by omega) = 0#64)
    (hw15 : payload[15]'(by omega) = 0#64) (hw16 : payload[16]'(by omega) = 2#64)
    (hw17 : payload[17]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 41 33 12 1 {sum_valid_prop} := by
{sum_body_code}

private theorem exec_fam_count (payload : List Word) (hlen : payload.length = 32)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cnt}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (hw8 : payload[8]'(by omega) = 1#64) (hw9 : payload[9]'(by omega) = 2#64)
    (hw10 : payload[10]'(by omega) = 0#64) (hw11 : payload[11]'(by omega) = 4#64)
    (hw12 : payload[12]'(by omega) = 0#64) (hw14 : payload[14]'(by omega) = 0#64)
    (hw15 : payload[15]'(by omega) = 0#64) (hw16 : payload[16]'(by omega) = 2#64)
    (hw17 : payload[17]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 48 36 22 1 False := by
{cnt_body_code}

private theorem exec_fam_sum_count (payload : List Word) (hlen : 28 ≤ payload.length)
    (hl : payload.length = 28 ∨ payload.length = 32)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload hlen s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sc}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 50 46 32 1
      (payload.length = 28 ∧ {sc_valid_prop} ∧ {sum_valid_prop}) := by
  rcases exec_sum_count_chk0 payload hlen hmax s0 htail.1 hpc with
    ⟨st0, se, hre, hpe, hx10e, hcoe, hfail⟩ | ⟨st0, s1, hr1, hp1, hcore1, hpres1, hco1, {unpack_conj_pattern(sc_infos[0][6])}⟩
  · exact .err st0 se hre hpe hx10e
      (CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
      (fun h => hfail h.2.1)
  · have htail1 := tailEnv_of_x6_pres htail (hcore1.1.trans htail.1.1.symm) (hcore1.2.1.trans htail.1.2.1.symm) hpres1
    rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x0 32#12 (by rw [hcore1.1, hp1]; exact hc{p_sc_br})) with ⟨b1, hb1, hb1p, hb1c, hb1m, hb1co, hb1r⟩
    have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_sc_br + 1}) := by rw [hb1p, hp1]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcore1.1
    have hx11_b1 : b1.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne hb1r .x11 (by decide)).trans hcore1.2.2.2.2.1
    have hx5_b1 : b1.getReg .x5 = 32#64 := (reg_eq hb1r).trans (by rfl)
    rcases mk_step_pc (step_BEQ b1 .x11 .x5 {sc.fmt_bv(13, (p_cnt - (p_sc_br + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_sc_br + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, hb2m, hb2co, hb2r⟩
    have hrun_b2 := stepN_trans hr1 (by rw [stepN_cons 1 s1 b1 hb1, stepN_cons 0 b1 b2 hb2, stepN_zero])
    have hco_b2 : b2.cost.le (s0.cost + {{ alu := 1, mem := 9, branch := 10, mulDiv := 0 }}) := by
      rw [hb2co, hb1co]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    have hpres_b2 : ∀ r, r ≠ .x5 → b2.getReg r = s1.getReg r := fun r hr5 => (hb2r r).trans (reg_ne hb1r r hr5)
    have htail2 : TailEnv payload hlen b2 := by
      rcases htail1 with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
      refine ⟨coreEnv_of_pres hc (hb2c.trans hb1c) (hb2m.trans hb1m) (fun r h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres_b2 r h5),
        (hpres_b2 .x27 (by decide)).trans hx27, (hpres_b2 .x8 (by decide)).trans hx8, (hpres_b2 .x28 (by decide)).trans hx28,
        (hpres_b2 .x29 (by decide)).trans hx29, (hpres_b2 .x30 (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩
    rcases hl with h28 | h32
    · have hne32 : (b1.getReg .x11 == b1.getReg .x5) = false := by rw [hx11_b1, hx5_b1, h28]; rfl
      rcases exec_fam_sum payload h28 hmax b2 htail2 (by rw [hb2p, hne32, hb1p']; rfl)
          hw1 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw14 hw15 hw16 hw17 h1min hlemm hmaxm with
        ⟨stf, sf, hrf, hpf, hx10f, hcf, hfail⟩ | ⟨stf, sf, hrf, hpf, hx10f, hcf, hsd⟩
      · exact .err _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) (fun h => hfail h.2.2)
      · exact .ok _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) hsd
    · have heq32 : (b1.getReg .x11 == b1.getReg .x5) = true := by rw [hx11_b1, hx5_b1, h32]; rfl
      rcases exec_fam_count payload h32 hmax b2 htail2 (by rw [hb2p, heq32, hb1p']; rfl)
          hw1 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw14 hw15 hw16 hw17 h1min hlemm hmaxm with
        ⟨stf, sf, hrf, hpf, hx10f, hcf, _⟩ | ⟨stf, sf, hrf, hpf, hx10f, hcf, hsd⟩
      · exact .err _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) (fun h => by omega)
      · exact .ok _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) hsd

private theorem exec_fam_ext (payload : List Word) (hlen : payload.length = 36)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ext}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (hw8 : payload[8]'(by omega) = 2#64) (hw9 : payload[9]'(by omega) = 2#64)
    (hw11 : payload[11]'(by omega) = 4#64) (hw12 : payload[12]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 58 48 26 1 False := by
{ext_body_code}

private theorem exec_fam_contains (payload : List Word) (hlen : payload.length = 41)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_cont}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (hw8 : payload[8]'(by omega) = 2#64) (hw9 : payload[9]'(by omega) = 2#64)
    (hw11 : payload[11]'(by omega) = 4#64) (hw12 : payload[12]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 49 50 36 1 False := by
{cont_body_code}

private theorem exec_fam_ext_contains (payload : List Word) (hlen : 28 ≤ payload.length)
    (hl : payload.length = 36 ∨ payload.length = 41)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload hlen s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ec}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 60 54 42 1 False := by
  rcases exec_ext_contains_chk0 payload (by omega) hmax s0 htail.1 hpc with
    ⟨st0, se, hre, hpe, hx10e, hcoe, _⟩ | ⟨st0, s1, hr1, hp1, hcore1, hpres1, hco1, {unpack_conj_pattern(ec_infos[0][6])}⟩
  · exact .err st0 se hre hpe hx10e (CostVec.le_trans hcoe (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)) (fun h => h)
  · have htail1 := tailEnv_of_x6_pres htail (hcore1.1.trans htail.1.1.symm) (hcore1.2.1.trans htail.1.2.1.symm) hpres1
    rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x0 41#12 (by rw [hcore1.1, hp1]; exact hc{p_ec_br})) with ⟨b1, hb1, hb1p, hb1c, hb1m, hb1co, hb1r⟩
    have hb1p' : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_ec_br + 1}) := by rw [hb1p, hp1]; rfl
    have hb1c' : b1.code = loadWords CODE_BASE compilerWords := hb1c.trans hcore1.1
    have hx11_b1 : b1.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne hb1r .x11 (by decide)).trans hcore1.2.2.2.2.1
    have hx5_b1 : b1.getReg .x5 = 41#64 := (reg_eq hb1r).trans (by rfl)
    rcases mk_step_pc (step_BEQ b1 .x11 .x5 {sc.fmt_bv(13, (p_cont - (p_ec_br + 1)) * 4)} (by rw [hb1c', hb1p']; exact hc{p_ec_br + 1}) (by decide) (fun _ => by rw [hb1p']; rfl)) with ⟨b2, hb2, hb2p, hb2c, hb2m, hb2co, hb2r⟩
    have hrun_b2 := stepN_trans hr1 (by rw [stepN_cons 1 s1 b1 hb1, stepN_cons 0 b1 b2 hb2, stepN_zero])
    have hco_b2 : b2.cost.le (s0.cost + {{ alu := 1, mem := 4, branch := 5, mulDiv := 0 }}) := by
      rw [hb2co, hb1co]; obtain ⟨ha, hm, hb, hd⟩ := hco1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    have hpres_b2 : ∀ r, r ≠ .x5 → b2.getReg r = s1.getReg r := fun r hr5 => (hb2r r).trans (reg_ne hb1r r hr5)
    have htail2 : TailEnv payload hlen b2 := by
      rcases htail1 with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1, hdhi⟩
      refine ⟨coreEnv_of_pres hc (hb2c.trans hb1c) (hb2m.trans hb1m) (fun r h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hpres_b2 r h5),
        (hpres_b2 .x27 (by decide)).trans hx27, (hpres_b2 .x8 (by decide)).trans hx8, (hpres_b2 .x28 (by decide)).trans hx28,
        (hpres_b2 .x29 (by decide)).trans hx29, (hpres_b2 .x30 (by decide)).trans hx30, hw0, htie, hd1, hdhi⟩
    rcases hl with h36 | h41
    · have hne41 : (b1.getReg .x11 == b1.getReg .x5) = false := by rw [hx11_b1, hx5_b1, h36]; rfl
      rcases exec_fam_ext payload h36 hmax b2 htail2 (by rw [hb2p, hne41, hb1p']; rfl) hw1 hw5 hw6 hw7 hw8 hw9 hw11 hw12 h1min hlemm hmaxm with
        ⟨stf, sf, hrf, hpf, hx10f, hcf, _⟩ | ⟨stf, sf, hrf, hpf, hx10f, hcf, hsd⟩
      · exact .err _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
      · exact .ok _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) hsd
    · have heq41 : (b1.getReg .x11 == b1.getReg .x5) = true := by rw [hx11_b1, hx5_b1, h41]; rfl
      rcases exec_fam_contains payload h41 hmax b2 htail2 (by rw [hb2p, heq41, hb1p']; rfl) hw1 hw5 hw6 hw7 hw8 hw9 hw11 hw12 h1min hlemm hmaxm with
        ⟨stf, sf, hrf, hpf, hx10f, hcf, _⟩ | ⟨stf, sf, hrf, hpf, hx10f, hcf, hsd⟩
      · exact .err _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) (fun h => h)
      · exact .ok _ sf (stepN_trans hrun_b2 hrf) hpf hx10f (costVec_le_add_le hco_b2 hcf ⟨by decide, by decide, by decide, by decide⟩) hsd

private theorem exec_fam_first (payload : List Word) (hlen : payload.length = 65)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_first}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64)
    (hw6 : payload[6]'(by omega) = 0#64) (hw7 : payload[7]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 48 78 67 1 False := by
{first_body_code}

private inductive DotBoundsRes (payload : List Word) (hlen : payload.length = 42) (s0 : MachineState) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s0.cost + {{ alu := 3, mem := 4, branch := 10, mulDiv := 0 }}))
      (hfail : ¬ (1 ≤ (payload[2]'(by omega)).toNat ∧ 1 ≤ (payload[4]'(by omega)).toNat ∧
                  (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat ∧
                  (payload[4]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat ∧
                  (payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat ≤ MAX_ARRAY_LEN ∧
                  (payload[2]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat ∧
                  (payload[4]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat))
  | ok (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bud}))
      (htail : TailEnv payload (by omega) s')
      (hcost : s'.cost.le (s0.cost + {{ alu := 2, mem := 4, branch := 9, mulDiv := 0 }}))
      (h10 : 1 ≤ (payload[2]'(by omega)).toNat) (h11 : 1 ≤ (payload[4]'(by omega)).toNat)
      (hle0 : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
      (hle1 : (payload[4]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat)
      (hsum : (payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
      (hov0 : (payload[2]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat)
      (hov1 : (payload[4]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)

private theorem exec_dot_bounds (payload : List Word) (hlen : payload.length = 42)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd})) :
    DotBoundsRes payload hlen s0 := by
  have ha2 : s0.getReg .x10 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * 2) := by rw [htail.1.2.2.2.1]; rfl
  rcases mk_step_reg (by decide) (step_LD s0 .x5 .x10 16#12 (by rw [htail.1.1, hpc]; exact hc{p_dot_bnd}) (by rw [ha2]; exact inBase_valid_dword 2 (by decide))) with ⟨d1, hd1, hd1p, hd1c, hd1m, hd1co, hd1r⟩
  have hd1p' : d1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 1}) := by rw [hd1p, hpc]; rfl
  have hd1c' : d1.code = loadWords CODE_BASE compilerWords := hd1c.trans htail.1.1
  have ha3 : d1.getReg .x10 + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * 3) := by rw [reg_ne hd1r .x10 (by decide), htail.1.2.2.2.1]; rfl
  rcases mk_step_reg (by decide) (step_LD d1 .x6 .x10 24#12 (by rw [hd1c', hd1p']; exact hc{p_dot_bnd + 1}) (by rw [ha3]; exact inBase_valid_dword 3 (by decide))) with ⟨d2, hd2, hd2p, hd2c, hd2m, hd2co, hd2r⟩
  have hd2p' : d2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 2}) := by rw [hd2p, hd1p']; rfl
  have hd2c' : d2.code = loadWords CODE_BASE compilerWords := hd2c.trans hd1c'
  have ha4 : d2.getReg .x10 + BitVec.signExtend 64 32#12 = IN_BASE + BitVec.ofNat 64 (8 * 4) := by rw [reg_ne hd2r .x10 (by decide), reg_ne hd1r .x10 (by decide), htail.1.2.2.2.1]; rfl
  rcases mk_step_reg (by decide) (step_LD d2 .x7 .x10 32#12 (by rw [hd2c', hd2p']; exact hc{p_dot_bnd + 2}) (by rw [ha4]; exact inBase_valid_dword 4 (by decide))) with ⟨d3, hd3, hd3p, hd3c, hd3m, hd3co, hd3r⟩
  have hd3p' : d3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 3}) := by rw [hd3p, hd2p']; rfl
  have hd3c' : d3.code = loadWords CODE_BASE compilerWords := hd3c.trans hd2c'
  have ha5 : d3.getReg .x10 + BitVec.signExtend 64 40#12 = IN_BASE + BitVec.ofNat 64 (8 * 5) := by rw [reg_ne hd3r .x10 (by decide), reg_ne hd2r .x10 (by decide), reg_ne hd1r .x10 (by decide), htail.1.2.2.2.1]; rfl
  rcases mk_step_reg (by decide) (step_LD d3 .x9 .x10 40#12 (by rw [hd3c', hd3p']; exact hc{p_dot_bnd + 3}) (by rw [ha5]; exact inBase_valid_dword 5 (by decide))) with ⟨d4, hd4, hd4p, hd4c, hd4m, hd4co, hd4r⟩
  have hd4p' : d4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 4}) := by rw [hd4p, hd3p']; rfl
  have hd4c' : d4.code = loadWords CODE_BASE compilerWords := hd4c.trans hd3c'
  have hd4m' : d4.mem = s0.mem := hd4m.trans (hd3m.trans (hd2m.trans hd1m))
  have hpres4 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x9 → d4.getReg r = s0.getReg r := fun r a b c d => (reg_ne hd4r r d).trans ((reg_ne hd3r r c).trans ((reg_ne hd2r r b).trans (reg_ne hd1r r a)))
  have hx5_4 : d4.getReg .x5 = payload[2]'(by omega) := (reg_ne hd4r .x5 (by decide)).trans ((reg_ne hd3r .x5 (by decide)).trans ((reg_ne hd2r .x5 (by decide)).trans ((reg_eq hd1r).trans (by rw [htail.1.2.1, ha2]; exact readDword_initPureMem payload 2 (by omega) hmax))))
  have hx6_4 : d4.getReg .x6 = payload[3]'(by omega) := (reg_ne hd4r .x6 (by decide)).trans ((reg_ne hd3r .x6 (by decide)).trans ((reg_eq hd2r).trans (by rw [hd1m, htail.1.2.1, ha3]; exact readDword_initPureMem payload 3 (by omega) hmax)))
  have hx7_4 : d4.getReg .x7 = payload[4]'(by omega) := (reg_ne hd4r .x7 (by decide)).trans ((reg_eq hd3r).trans (by rw [hd2m, hd1m, htail.1.2.1, ha4]; exact readDword_initPureMem payload 4 (by omega) hmax))
  have hx9_4 : d4.getReg .x9 = payload[5]'(by omega) := (reg_eq hd4r).trans (by rw [hd3m, hd2m, hd1m, htail.1.2.1, ha5]; exact readDword_initPureMem payload 5 (by omega) hmax)
  have hrun4 : stepN 4 s0 = some d4 := by rw [stepN_cons 3 s0 d1 hd1, stepN_cons 2 d1 d2 hd2, stepN_cons 1 d2 d3 hd3, stepN_cons 0 d3 d4 hd4, stepN_zero]
  have hco4 : d4.cost = s0.cost + {{ alu := 0, mem := 4, branch := 0, mulDiv := 0 }} := by rw [hd4co, hd3co, hd2co, hd1co]; refine costVec_ext ?_ ?_ ?_ ?_ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega)
  rcases mk_step_pc (step_BEQ d4 .x5 .x0 {sc.fmt_bv(13, (pe - (p_dot_bnd + 4)) * 4)} (by rw [hd4c', hd4p']; exact hc{p_dot_bnd + 4}) (by decide) (fun _ => by rw [hd4p']; rfl)) with ⟨d5, hd5, hd5p, hd5c, hd5m, hd5co, hd5r⟩
  cases h5z : (d4.getReg .x5 == d4.getReg .x0) with
  | true =>
    rcases exec_err d5 (hd5c.trans hd4c') (by rw [hd5p, h5z, hd4p']; rfl) ((hd5r .x1).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
    exact .err _ se (stepN_trans (stepN_trans hrun4 (by rw [stepN_one]; exact hd5)) hre) hpe hx10e (by rw [hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
      (fun ⟨h10, _⟩ => by rw [hx5_4, MachineState.getReg_x0] at h5z; rw [eq_of_beq h5z] at h10; exact absurd h10 (by decide))
  | false =>
    have h10 : 1 ≤ (payload[2]'(by omega)).toNat := pos_of_ne_zero (fun h => by rw [hx5_4, MachineState.getReg_x0, h] at h5z; exact Bool.noConfusion h5z)
    have hd5p' : d5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 5}) := by rw [hd5p, h5z, hd4p']; rfl
    have hd5c' : d5.code = loadWords CODE_BASE compilerWords := hd5c.trans hd4c'
    rcases mk_step_pc (step_BEQ d5 .x7 .x0 {sc.fmt_bv(13, (pe - (p_dot_bnd + 5)) * 4)} (by rw [hd5c', hd5p']; exact hc{p_dot_bnd + 5}) (by decide) (fun _ => by rw [hd5p']; rfl)) with ⟨d6, hd6, hd6p, hd6c, hd6m, hd6co, hd6r⟩
    cases h7z : (d5.getReg .x7 == d5.getReg .x0) with
    | true =>
      rcases exec_err d6 (hd6c.trans hd5c') (by rw [hd6p, h7z, hd5p']; rfl) ((hd6r .x1).trans ((hd5r .x1).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err _ se (stepN_trans (stepN_trans hrun4 (by rw [stepN_cons 1 d4 d5 hd5, stepN_cons 0 d5 d6 hd6, stepN_zero])) hre) hpe hx10e (by rw [hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
        (fun ⟨_, h11, _⟩ => by rw [hd5r .x7, hx7_4, MachineState.getReg_x0] at h7z; rw [eq_of_beq h7z] at h11; exact absurd h11 (by decide))
    | false =>
      have h11 : 1 ≤ (payload[4]'(by omega)).toNat := pos_of_ne_zero (fun h => by rw [hd5r .x7, hx7_4, MachineState.getReg_x0, h] at h7z; exact Bool.noConfusion h7z)
      have hd6p' : d6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 6}) := by rw [hd6p, h7z, hd5p']; rfl
      have hd6c' : d6.code = loadWords CODE_BASE compilerWords := hd6c.trans hd5c'
      rcases mk_step_pc (step_BLTU d6 .x6 .x5 {sc.fmt_bv(13, (pe - (p_dot_bnd + 6)) * 4)} (by rw [hd6c', hd6p']; exact hc{p_dot_bnd + 6}) (by decide) (fun _ => by rw [hd6p']; rfl)) with ⟨d7, hd7, hd7p, hd7c, hd7m, hd7co, hd7r⟩
      cases hlt0 : BitVec.ult (d6.getReg .x6) (d6.getReg .x5) with
      | true =>
        rcases exec_err d7 (hd7c.trans hd6c') (by rw [hd7p, hlt0, hd6p']; rfl) ((hd7r .x1).trans ((hd6r .x1).trans ((hd5r .x1).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
        exact .err _ se (stepN_trans (stepN_trans hrun4 (by rw [stepN_cons 2 d4 d5 hd5, stepN_cons 1 d5 d6 hd6, stepN_cons 0 d6 d7 hd7, stepN_zero])) hre) hpe hx10e (by rw [hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
          (fun ⟨_, _, hle0, _⟩ => by rw [hd6r .x6, hd5r .x6, hx6_4, hd6r .x5, hd5r .x5, hx5_4] at hlt0; have := of_decide_eq_true hlt0; omega)
      | false =>
        have hle0 : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by rw [hd6r .x6, hd5r .x6, hx6_4, hd6r .x5, hd5r .x5, hx5_4] at hlt0; exact Nat.le_of_not_lt (of_decide_eq_false hlt0)
        have hd7p' : d7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 7}) := by rw [hd7p, hlt0, hd6p']; rfl
        have hd7c' : d7.code = loadWords CODE_BASE compilerWords := hd7c.trans hd6c'
        rcases mk_step_pc (step_BLTU d7 .x9 .x7 {sc.fmt_bv(13, (pe - (p_dot_bnd + 7)) * 4)} (by rw [hd7c', hd7p']; exact hc{p_dot_bnd + 7}) (by decide) (fun _ => by rw [hd7p']; rfl)) with ⟨d8, hd8, hd8p, hd8c, hd8m, hd8co, hd8r⟩
        have hrun8 : stepN 8 s0 = some d8 := stepN_trans hrun4 (by rw [stepN_cons 3 d4 d5 hd5, stepN_cons 2 d5 d6 hd6, stepN_cons 1 d6 d7 hd7, stepN_cons 0 d7 d8 hd8, stepN_zero])
        cases hlt1 : BitVec.ult (d7.getReg .x9) (d7.getReg .x7) with
        | true =>
          rcases exec_err d8 (hd8c.trans hd7c') (by rw [hd8p, hlt1, hd7p']; rfl) ((hd8r .x1).trans ((hd7r .x1).trans ((hd6r .x1).trans ((hd5r .x1).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1))))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
          exact .err _ se (stepN_trans hrun8 hre) hpe hx10e (by rw [hd8co, hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
            (fun ⟨_, _, _, hle1, _⟩ => by rw [hd7r .x9, hd6r .x9, hd5r .x9, hx9_4, hd7r .x7, hd6r .x7, hd5r .x7, hx7_4] at hlt1; have := of_decide_eq_true hlt1; omega)
        | false =>
          have hle1 : (payload[4]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat := by rw [hd7r .x9, hd6r .x9, hd5r .x9, hx9_4, hd7r .x7, hd6r .x7, hd5r .x7, hx7_4] at hlt1; exact Nat.le_of_not_lt (of_decide_eq_false hlt1)
          have hd8p' : d8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 8}) := by rw [hd8p, hlt1, hd7p']; rfl
          have hd8c' : d8.code = loadWords CODE_BASE compilerWords := hd8c.trans hd7c'
          have hpres8 : ∀ r, d8.getReg r = d4.getReg r := fun r => (hd8r r).trans ((hd7r r).trans ((hd6r r).trans (hd5r r)))
          rcases mk_step_reg (by decide) (step_ADDI d8 .x12 .x0 1024#12 (by rw [hd8c', hd8p']; exact hc{p_dot_bnd + 8})) with ⟨d9, hd9, hd9p, hd9c, hd9m, hd9co, hd9r⟩
          have hd9p' : d9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 9}) := by rw [hd9p, hd8p']; rfl
          have hd9c' : d9.code = loadWords CODE_BASE compilerWords := hd9c.trans hd8c'
          have hx12_9 : d9.getReg .x12 = 1024#64 := (reg_eq hd9r).trans (by rfl)
          have hx6_9 : d9.getReg .x6 = payload[3]'(by omega) := (reg_ne hd9r .x6 (by decide)).trans ((hpres8 .x6).trans hx6_4)
          rcases mk_step_pc (step_BLTU d9 .x12 .x6 {sc.fmt_bv(13, (pe - (p_dot_bnd + 9)) * 4)} (by rw [hd9c', hd9p']; exact hc{p_dot_bnd + 9}) (by decide) (fun _ => by rw [hd9p']; rfl)) with ⟨d10, hd10, hd10p, hd10c, hd10m, hd10co, hd10r⟩
          cases hm0 : BitVec.ult (d9.getReg .x12) (d9.getReg .x6) with
          | true =>
            rcases exec_err d10 (hd10c.trans hd9c') (by rw [hd10p, hm0, hd9p']; rfl) ((hd10r .x1).trans ((reg_ne hd9r .x1 (by decide)).trans ((hpres8 .x1).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
            exact .err _ se (stepN_trans (stepN_trans hrun8 (by rw [stepN_cons 1 d8 d9 hd9, stepN_cons 0 d9 d10 hd10, stepN_zero])) hre) hpe hx10e
              (by rw [hd10co, hd9co, hd8co, hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
              (fun ⟨_, _, _, _, hsum, _⟩ => by rw [hx12_9, hx6_9] at hm0; have := of_decide_eq_true hm0; change 1024 < _ at this; unfold MAX_ARRAY_LEN at hsum; omega)
          | false =>
            have hmax0 : (payload[3]'(by omega)).toNat ≤ 1024 := by rw [hx12_9, hx6_9] at hm0; exact Nat.le_of_not_lt (of_decide_eq_false hm0)
            have hd10p' : d10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 10}) := by rw [hd10p, hm0, hd9p']; rfl
            have hd10c' : d10.code = loadWords CODE_BASE compilerWords := hd10c.trans hd9c'
            have hx9_10 : d10.getReg .x9 = payload[5]'(by omega) := (hd10r .x9).trans ((reg_ne hd9r .x9 (by decide)).trans ((hpres8 .x9).trans hx9_4))
            rcases mk_step_pc (step_BLTU d10 .x12 .x9 {sc.fmt_bv(13, (pe - (p_dot_bnd + 10)) * 4)} (by rw [hd10c', hd10p']; exact hc{p_dot_bnd + 10}) (by decide) (fun _ => by rw [hd10p']; rfl)) with ⟨d11, hd11, hd11p, hd11c, hd11m, hd11co, hd11r⟩
            cases hm1 : BitVec.ult (d10.getReg .x12) (d10.getReg .x9) with
            | true =>
              rcases exec_err d11 (hd11c.trans hd10c') (by rw [hd11p, hm1, hd10p']; rfl) ((hd11r .x1).trans ((hd10r .x1).trans ((reg_ne hd9r .x1 (by decide)).trans ((hpres8 .x1).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1))))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
              exact .err _ se (stepN_trans (stepN_trans hrun8 (by rw [stepN_cons 2 d8 d9 hd9, stepN_cons 1 d9 d10 hd10, stepN_cons 0 d10 d11 hd11, stepN_zero])) hre) hpe hx10e
                (by rw [hd11co, hd10co, hd9co, hd8co, hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
                (fun ⟨_, _, _, _, hsum, _⟩ => by rw [hd10r .x12, hx12_9, hx9_10] at hm1; have := of_decide_eq_true hm1; change 1024 < _ at this; unfold MAX_ARRAY_LEN at hsum; omega)
            | false =>
              have hmax1 : (payload[5]'(by omega)).toNat ≤ 1024 := by rw [hd10r .x12, hx12_9, hx9_10] at hm1; exact Nat.le_of_not_lt (of_decide_eq_false hm1)
              have hd11p' : d11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 11}) := by rw [hd11p, hm1, hd10p']; rfl
              have hd11c' : d11.code = loadWords CODE_BASE compilerWords := hd11c.trans hd10c'
              rcases mk_step_reg (by decide) (step_ADD d11 .x13 .x6 .x9 (by rw [hd11c', hd11p']; exact hc{p_dot_bnd + 11})) with ⟨d12, hd12, hd12p, hd12c, hd12m, hd12co, hd12r⟩
              have hd12p' : d12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 12}) := by rw [hd12p, hd11p']; rfl
              have hd12c' : d12.code = loadWords CODE_BASE compilerWords := hd12c.trans hd11c'
              have hx13_12 : d12.getReg .x13 = payload[3]'(by omega) + payload[5]'(by omega) := (reg_eq hd12r).trans (by rw [hd11r .x6, hd10r .x6, hx6_9, hd11r .x9, hx9_10])
              have hx12_12 : d12.getReg .x12 = 1024#64 := (reg_ne hd12r .x12 (by decide)).trans ((hd11r .x12).trans ((hd10r .x12).trans hx12_9))
              have hsum_to : (payload[3]'(by omega) + payload[5]'(by omega)).toNat = (payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat := by
                rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
              rcases mk_step_pc (step_BLTU d12 .x12 .x13 {sc.fmt_bv(13, (pe - (p_dot_bnd + 12)) * 4)} (by rw [hd12c', hd12p']; exact hc{p_dot_bnd + 12}) (by decide) (fun _ => by rw [hd12p']; rfl)) with ⟨d13, hd13, hd13p, hd13c, hd13m, hd13co, hd13r⟩
              have hrun13 : stepN 13 s0 = some d13 := stepN_trans hrun8 (by rw [stepN_cons 4 d8 d9 hd9, stepN_cons 3 d9 d10 hd10, stepN_cons 2 d10 d11 hd11, stepN_cons 1 d11 d12 hd12, stepN_cons 0 d12 d13 hd13, stepN_zero])
              have hpres13 : ∀ r, r ≠ .x12 → r ≠ .x13 → d13.getReg r = d4.getReg r := fun r h12 h13 =>
                (hd13r r).trans ((reg_ne hd12r r h13).trans ((hd11r r).trans ((hd10r r).trans ((reg_ne hd9r r h12).trans (hpres8 r)))))
              cases hsm : BitVec.ult (d12.getReg .x12) (d12.getReg .x13) with
              | true =>
                rcases exec_err d13 (hd13c.trans hd12c') (by rw [hd13p, hsm, hd12p']; rfl) ((hpres13 .x1 (by decide) (by decide)).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
                exact .err _ se (stepN_trans hrun13 hre) hpe hx10e
                  (by rw [hd13co, hd12co, hd11co, hd10co, hd9co, hd8co, hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
                  (fun ⟨_, _, _, _, hsum, _⟩ => by rw [hx12_12, hx13_12] at hsm; have := of_decide_eq_true hsm; rw [hsum_to] at this; change 1024 < _ at this; unfold MAX_ARRAY_LEN at hsum; omega)
              | false =>
                have hsum : (payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat ≤ MAX_ARRAY_LEN := by
                  rw [hx12_12, hx13_12] at hsm; have := Nat.le_of_not_lt (of_decide_eq_false hsm); rw [hsum_to] at this; exact this
                have hd13p' : d13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 13}) := by rw [hd13p, hsm, hd12p']; rfl
                have hd13c' : d13.code = loadWords CODE_BASE compilerWords := hd13c.trans hd12c'
                rcases mk_step_pc (step_BLTU d13 .x9 .x5 {sc.fmt_bv(13, (pe - (p_dot_bnd + 13)) * 4)} (by rw [hd13c', hd13p']; exact hc{p_dot_bnd + 13}) (by decide) (fun _ => by rw [hd13p']; rfl)) with ⟨d14, hd14, hd14p, hd14c, hd14m, hd14co, hd14r⟩
                cases ho0 : BitVec.ult (d13.getReg .x9) (d13.getReg .x5) with
                | true =>
                  rcases exec_err d14 (hd14c.trans hd13c') (by rw [hd14p, ho0, hd13p']; rfl) ((hd14r .x1).trans ((hpres13 .x1 (by decide) (by decide)).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
                  exact .err _ se (stepN_trans (stepN_trans hrun13 (by rw [stepN_one]; exact hd14)) hre) hpe hx10e
                    (by rw [hd14co, hd13co, hd12co, hd11co, hd10co, hd9co, hd8co, hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
                    (fun ⟨_, _, _, _, _, hov0, _⟩ => by rw [hpres13 .x9 (by decide) (by decide), hx9_4, hpres13 .x5 (by decide) (by decide), hx5_4] at ho0; have := of_decide_eq_true ho0; omega)
                | false =>
                  have hov0 : (payload[2]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat := by
                    rw [hpres13 .x9 (by decide) (by decide), hx9_4, hpres13 .x5 (by decide) (by decide), hx5_4] at ho0; exact Nat.le_of_not_lt (of_decide_eq_false ho0)
                  have hd14p' : d14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot_bnd + 14}) := by rw [hd14p, ho0, hd13p']; rfl
                  have hd14c' : d14.code = loadWords CODE_BASE compilerWords := hd14c.trans hd13c'
                  rcases mk_step_pc (step_BLTU d14 .x6 .x7 {sc.fmt_bv(13, (pe - (p_dot_bnd + 14)) * 4)} (by rw [hd14c', hd14p']; exact hc{p_dot_bnd + 14}) (by decide) (fun _ => by rw [hd14p']; rfl)) with ⟨d15, hd15, hd15p, hd15c, hd15m, hd15co, hd15r⟩
                  have hrun15 := stepN_trans hrun13 (by rw [stepN_cons 1 d13 d14 hd14, stepN_cons 0 d14 d15 hd15, stepN_zero])
                  cases ho1 : BitVec.ult (d14.getReg .x6) (d14.getReg .x7) with
                  | true =>
                    rcases exec_err d15 (hd15c.trans hd14c') (by rw [hd15p, ho1, hd14p']; rfl) ((hd15r .x1).trans ((hd14r .x1).trans ((hpres13 .x1 (by decide) (by decide)).trans ((hpres4 .x1 (by decide) (by decide) (by decide) (by decide)).trans htail.1.2.2.1)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
                    exact .err _ se (stepN_trans hrun15 hre) hpe hx10e
                      (by rw [hd15co, hd14co, hd13co, hd12co, hd11co, hd10co, hd9co, hd8co, hd7co, hd6co, hd5co, hco4] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega)
                      (fun ⟨_, _, _, _, _, _, hov1⟩ => by rw [hd14r .x6, hpres13 .x6 (by decide) (by decide), hx6_4, hd14r .x7, hpres13 .x7 (by decide) (by decide), hx7_4] at ho1; have := of_decide_eq_true ho1; omega)
                  | false =>
                    have hov1 : (payload[4]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by
                      rw [hd14r .x6, hpres13 .x6 (by decide) (by decide), hx6_4, hd14r .x7, hpres13 .x7 (by decide) (by decide), hx7_4] at ho1; exact Nat.le_of_not_lt (of_decide_eq_false ho1)
                    have hpres15 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x9 → r ≠ .x12 → r ≠ .x13 → d15.getReg r = s0.getReg r :=
                      fun r a b c d e f => (hd15r r).trans ((hd14r r).trans ((hpres13 r e f).trans (hpres4 r a b c d)))
                    have htail15 : TailEnv payload (by omega) d15 := by
                      rcases htail with ⟨hc, hx27, hx8, hx28, hx29, hx30, hw0, htie, hd1_, hdhi⟩
                      refine ⟨coreEnv_of_pres hc
                        (hd15c.trans (hd14c.trans (hd13c.trans (hd12c.trans (hd11c.trans (hd10c.trans (hd9c.trans (hd8c.trans (hd7c.trans (hd6c.trans (hd5c.trans (hd4c.trans (hd3c.trans (hd2c.trans hd1c))))))))))))))
                        (hd15m.trans (hd14m.trans (hd13m.trans (hd12m.trans (hd11m.trans (hd10m.trans (hd9m.trans (hd8m.trans (hd7m.trans (hd6m.trans (hd5m.trans hd4m')))))))))))
                        (fun r h5 h6 h7 _ h9 h12 h13 _ _ _ _ _ _ _ _ _ => hpres15 r h5 h6 h7 h9 h12 h13),
                        (hpres15 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27,
                        (hpres15 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8,
                        (hpres15 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28,
                        (hpres15 .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx29,
                        (hpres15 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx30,
                        hw0, htie, hd1_, hdhi⟩
                    exact .ok _ d15 hrun15 (by rw [hd15p, ho1, hd14p']; rfl) htail15
                      (by rw [hd15co, hd14co, hd13co, hd12co, hd11co, hd10co, hd9co, hd8co, hd7co, hd6co, hd5co, hco4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]; try omega))
                      h10 h11 hle0 hle1 hsum hov0 hov1

private theorem exec_fam_dot (payload : List Word) (hlen : payload.length = 42)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_dot})) :
    FamDone payload s0 56 63 44 1 {dot_valid_prop} := by
{emit_dot_chain()}

private theorem exec_fam_bsearch (payload : List Word) (hlen : payload.length = 76)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState)
    (htail : TailEnv payload (by omega) s0) (hpc : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_bs}))
    (hw1 : payload[1]'(by omega) = 1#64) (hw5 : payload[5]'(by omega) = 1#64) (hw6 : payload[6]'(by omega) = 0#64)
    (h1min : 1 ≤ (payload[2]'(by omega)).toNat)
    (hlemm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmaxm : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN) :
    FamDone payload s0 65 95 69 0 False := by
{bs_body_code}
"""


def emit_solution_lean(asm: sc.Assembler, instrs: List[sc.AsmInstr], meta: BuildMeta) -> str:
    words = [ins.word for ins in instrs]
    words_lean = sc.fmt_words_lean(words)
    c_lean = sc.cost_lean(*COMPILER_COST)

    w_sum = sc.wire_sum(1, 16, 0, (10, 1, 0, 0, 10))
    w_dot = sc.wire_dot(1, 32, 1, 32, 0, (10, 1, 0, 0, 10))
    w_sum_lean = "[" + ", ".join(f"{x}#64" for x in w_sum) + "]"
    w_dot_lean = "[" + ", ".join(f"{x}#64" for x in w_dot) + "]"

    def mk_conj_rfl(n: int) -> str:
        t = "trivial"
        for _ in range(n):
            t = f"⟨{t}, rfl⟩"
        return t

    sc_rfl = mk_conj_rfl(len(meta.checks["sum_count"]))
    sum_rfl = mk_conj_rfl(len(meta.checks["sum"]))
    dot_chk_rfls = [mk_conj_rfl(len(ch)) for ch in [meta.checks["dot"][i:i+12] for i in range(0, len(meta.checks["dot"]), 12)]]

    return f"""import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

set_option maxRecDepth 4096 in
def compilerWords : List (BitVec 32) := {words_lean}

def compilerCostBound : WrelaCore.Constitution.CostBound := {c_lean}

set_option maxRecDepth 4096 in
theorem compiler_words_exact :
    compilerWords = {words_lean} := rfl

theorem compiler_cost_exact :
    compilerCostBound = {c_lean} := rfl
{sc.LEAN_ALL_TARGETS_AND_DECODERS}
{sc.emit_chunked_fetch_and_noseed("compilerWords", instrs)}
{emit_compiler_combinators(asm)}
{emit_decode_out_theorems()}
{emit_headers_and_dispatch(asm, meta)}
{emit_after_cmp_emitters(asm, meta)}
{emit_family_theorems(asm, meta)}

/-! ## Master Hardened `CompilerSound` Proof (Universal Zkr Entropy + 2 Distinct Spec Profiles) -/

private theorem cost_le_compilerBound (n : Nat) (c : CostVec)
    (h : c.le {{ alu := {COMPILER_COST[0]}, mem := {COMPILER_COST[1]}, branch := {COMPILER_COST[2]}, mulDiv := {COMPILER_COST[3]} }}) :
    c.le (compilerCostBound.eval n) := by
  have hev : compilerCostBound.eval n = {{ alu := {COMPILER_COST[0]}, mem := {COMPILER_COST[1]}, branch := {COMPILER_COST[2]}, mulDiv := {COMPILER_COST[3]} }} := by
    simp [compilerCostBound, CostBound.eval, AxisBound.eval, ceilDiv_one]
  rw [hev]; exact h

private theorem compiler_exec_sound (payload : List Word)
    (h1len : 1 ≤ payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    ∃ steps s',
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerCostBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 →
        ∃ spec outWords outBound,
          decodeSpecWire payload = some spec ∧
          decodeCompilerOutWire (readOutWords s'.mem (s'.getReg .x11).toNat) = some (outWords, outBound) ∧
          TotalCorrect spec outWords outBound ∧
          WithinBudget spec outBound ∧
          NonVacuous spec) := by
  have hzero : (initMachineState compilerWords payload 0#64 0#64 0#64 0#64).cost = CostVec.zero := rfl
  rcases exec_entry_tail payload h1len hmax with
    ⟨st, se, hre, hpe, hx10e, hce, _⟩
    | ⟨st1, s1, h42, hr1, hp1, ht1, hc1⟩
    | ⟨st1, s1, h28, hne42, hr1, hp1, ht1, hc1⟩
  · exact ⟨st, se, hre, hpe, cost_le_compilerBound _ _ (by rw [hzero, CostVec.zero_add] at hce; exact CostVec.le_trans hce ⟨by decide, by decide, by decide, by decide⟩),
      fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
  · rcases exec_fam_dot payload h42 hmax s1 ht1 hp1 with
      ⟨st2, se, hr2, hp2, hx10e, hc2, _⟩ | ⟨st2, sf, hr2, hp2, _, hc2, hsd⟩
    · exact ⟨st1 + st2, se, stepN_trans hr1 hr2, hp2,
        cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc1 hc2; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
        fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
    · exact ⟨st1 + st2, sf, stepN_trans hr1 hr2, hp2,
        cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc1 hc2; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
        fun _ => hsd⟩
  · rcases exec_single_array_header payload h28 hmax s1 ht1 hp1 with
      ⟨st2, se, hr2, hp2, hx10e, hc2, _⟩
      | ⟨st2, s2, h76, hr2, hp2, ht2, hc2, hw1, hw5, hw6, h1m, hlm, hmm⟩
      | ⟨st2, s2, _, hr2, hp2, ht2, hc2, hw1, hw5, hw6, h1m, hlm, hmm⟩
    · exact ⟨st1 + st2, se, stepN_trans hr1 hr2, hp2,
        cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc1 hc2; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
        fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
    · have hc12 := costVec_le_add_sum hc1 hc2
      rcases exec_fam_bsearch payload h76 hmax s2 ht2 hp2 hw1 hw5 hw6 h1m hlm hmm with
        ⟨st3, se, hr3, hp3, hx10e, hc3, _⟩ | ⟨st3, sf, hr3, hp3, _, hc3, hsd⟩
      · exact ⟨(st1 + st2) + st3, se, stepN_trans (stepN_trans hr1 hr2) hr3, hp3,
          cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc12 hc3; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
          fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
      · exact ⟨(st1 + st2) + st3, sf, stepN_trans (stepN_trans hr1 hr2) hr3, hp3,
          cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc12 hc3; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
          fun _ => hsd⟩
    · have hc12 := costVec_le_add_sum hc1 hc2
      rcases exec_single_lin_header payload h28 hmax s2 ht2 hp2 with
        ⟨st3, se, hr3, hp3, hx10e, hc3, _⟩
        | ⟨st3, s3, hl, hr3, hp3, ht3, hw7, hc3⟩
        | ⟨st3, s3, hl, hr3, hp3, ht3, hw7, hc3⟩
        | ⟨st3, s3, h65, hr3, hp3, ht3, hw7, hc3⟩
      · exact ⟨(st1 + st2) + st3, se, stepN_trans (stepN_trans hr1 hr2) hr3, hp3,
          cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc12 hc3; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
          fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
      · have hc123 := costVec_le_add_sum hc12 hc3
        rcases exec_fam_sum_count payload h28 hl hmax s3 ht3 hp3 hw1 hw5 hw6 hw7 h1m hlm hmm with
          ⟨st4, se, hr4, hp4, hx10e, hc4, _⟩ | ⟨st4, sf, hr4, hp4, _, hc4, hsd⟩
        · exact ⟨((st1 + st2) + st3) + st4, se, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
            cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
            fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
        · exact ⟨((st1 + st2) + st3) + st4, sf, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
            cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
            fun _ => hsd⟩
      · have hc123 := costVec_le_add_sum hc12 hc3
        rcases exec_fam_ext_contains payload h28 hl hmax s3 ht3 hp3 hw1 hw5 hw6 hw7 h1m hlm hmm with
          ⟨st4, se, hr4, hp4, hx10e, hc4, _⟩ | ⟨st4, sf, hr4, hp4, _, hc4, hsd⟩
        · exact ⟨((st1 + st2) + st3) + st4, se, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
            cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
            fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
        · exact ⟨((st1 + st2) + st3) + st4, sf, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
            cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
            fun _ => hsd⟩
      · have hc123 := costVec_le_add_sum hc12 hc3
        rcases exec_fam_first payload h65 hmax s3 ht3 hp3 hw1 hw5 hw6 hw7 h1m hlm hmm with
          ⟨st4, se, hr4, hp4, hx10e, hc4, _⟩ | ⟨st4, sf, hr4, hp4, _, hc4, hsd⟩
        · exact ⟨((st1 + st2) + st3) + st4, se, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
            cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
            fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
        · exact ⟨((st1 + st2) + st3) + st4, sf, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
            cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩),
            fun _ => hsd⟩

private def witnessSum : List Word := {w_sum_lean}
private def witnessDot : List Word := {w_dot_lean}

private theorem compiler_nontrivial_default :
    ∃ (p1 p2 : List Word) (spec1 spec2 : WrelaSpec),
      p1 ≠ p2 ∧ specProfile spec1 ≠ specProfile spec2 ∧
      1 ≤ p1.length ∧ p1.length ≤ MAX_ARRAY_LEN ∧
      1 ≤ p2.length ∧ p2.length ≤ MAX_ARRAY_LEN ∧
      decodeSpecWire p1 = some spec1 ∧ decodeSpecWire p2 = some spec2 ∧
      (∃ st1 s1', stepN st1 (initMachineState compilerWords p1 0#64 0#64 0#64 0#64) = some s1' ∧
        s1'.pc = HALT_ADDR ∧ s1'.cost.le (compilerCostBound.eval p1.length) ∧ s1'.getReg .x10 = 0#64) ∧
      (∃ st2 s2', stepN st2 (initMachineState compilerWords p2 0#64 0#64 0#64 0#64) = some s2' ∧
        s2'.pc = HALT_ADDR ∧ s2'.cost.le (compilerCostBound.eval p2.length) ∧ s2'.getReg .x10 = 0#64) := by
  let spec1 := sumSpec 1 16 .any {{ linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }}
  let spec2 := dotSpec 1 32 1 32 .any {{ linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }}
  have hdec1 : decodeSpecWire witnessSum = some spec1 :=
    decodeSpecWire_of_prefix (decodeSpecWirePrefix_sum 1#64 16#64 0#64 10#64 1#64 0#64 0#64 10#64 [] (by decide) (by decide))
  have hdec2 : decodeSpecWire witnessDot = some spec2 :=
    decodeSpecWire_of_prefix (decodeSpecWirePrefix_dot 1#64 32#64 1#64 32#64 0#64 10#64 1#64 0#64 0#64 10#64 [] (by decide) (by decide))
  have hrun1 : ∃ st1 s1', stepN st1 (initMachineState compilerWords witnessSum 0#64 0#64 0#64 0#64) = some s1' ∧
      s1'.pc = HALT_ADDR ∧ s1'.cost.le (compilerCostBound.eval witnessSum.length) ∧ s1'.getReg .x10 = 0#64 := by
    have hzero : (initMachineState compilerWords witnessSum 0#64 0#64 0#64 0#64).cost = CostVec.zero := rfl
    rcases exec_entry_tail witnessSum (by decide) (by decide) with
      ⟨_, _, _, _, _, _, hfail⟩ | ⟨_, _, h42, _, _, _, _⟩ | ⟨st1, s1, h28, _, hr1, hp1, ht1, hc1⟩
    · exact absurd ⟨by decide, rfl, by decide, by decide, by decide⟩ hfail
    · exact absurd h42 (by decide)
    · rcases exec_single_array_header witnessSum h28 (by decide) s1 ht1 hp1 with
        ⟨_, _, _, _, _, _, hfail⟩ | ⟨_, _, h76, _, _, _, _, _, _, _, _, _, _⟩ | ⟨st2, s2, _, hr2, hp2, ht2, hc2, hw1, hw5, hw6, h1m, hlm, hmm⟩
      · exact absurd ⟨rfl, rfl, rfl, by simp [witnessSum], by simp [witnessSum], by simp [witnessSum, MAX_ARRAY_LEN]⟩ hfail
      · exact absurd h76 (by decide)
      · have hc12 := costVec_le_add_sum hc1 hc2
        rcases exec_single_lin_header witnessSum h28 (by decide) s2 ht2 hp2 with
          ⟨_, _, _, _, _, _, hfail⟩ | ⟨st3, s3, hl, hr3, hp3, ht3, hw7, hc3⟩ | ⟨_, _, hl, _, _, _, _, _⟩ | ⟨_, _, h65, _, _, _, _, _⟩
        · exact absurd ⟨rfl, Or.inl rfl⟩ hfail
        · have hc123 := costVec_le_add_sum hc12 hc3
          rcases exec_fam_sum_count witnessSum h28 hl (by decide) s3 ht3 hp3 hw1 hw5 hw6 hw7 h1m hlm hmm with
            ⟨_, _, _, _, _, _, hfail⟩ | ⟨st4, sf, hr4, hp4, hx10f, hc4, _⟩
          · exact absurd ⟨rfl, {sc_rfl}, ⟨{sum_rfl}, ⟨by simp [witnessSum], by simp [witnessSum]⟩⟩⟩ hfail
          · exact ⟨((st1 + st2) + st3) + st4, sf, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4, hp4,
              cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc123 hc4; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩), hx10f⟩
        · rcases hl with h | h <;> exact absurd h (by decide)
        · exact absurd h65 (by decide)
  have hrun2 : ∃ st2 s2', stepN st2 (initMachineState compilerWords witnessDot 0#64 0#64 0#64 0#64) = some s2' ∧
      s2'.pc = HALT_ADDR ∧ s2'.cost.le (compilerCostBound.eval witnessDot.length) ∧ s2'.getReg .x10 = 0#64 := by
    have hzero : (initMachineState compilerWords witnessDot 0#64 0#64 0#64 0#64).cost = CostVec.zero := rfl
    rcases exec_entry_tail witnessDot (by decide) (by decide) with
      ⟨_, _, _, _, _, _, hfail⟩ | ⟨st1, s1, h42, hr1, hp1, ht1, hc1⟩ | ⟨_, _, _, hne42, _, _, _, _⟩
    · exact absurd ⟨by decide, rfl, by decide, by decide, by decide⟩ hfail
    · rcases exec_fam_dot witnessDot h42 (by decide) s1 ht1 hp1 with
        ⟨_, _, _, _, _, _, hfail⟩ | ⟨st2, sf, hr2, hp2, hx10f, hc2, _⟩
      · exact absurd ⟨{dot_chk_rfls[0]}, {dot_chk_rfls[1]}, {dot_chk_rfls[2]}, ⟨by simp [witnessDot], by simp [witnessDot], by simp [witnessDot], by simp [witnessDot], by simp [witnessDot, MAX_ARRAY_LEN], by simp [witnessDot], by simp [witnessDot]⟩, ⟨by simp [witnessDot], by simp [witnessDot]⟩⟩ hfail
      · exact ⟨st1 + st2, sf, stepN_trans hr1 hr2, hp2,
          cost_le_compilerBound _ _ (by have h := costVec_le_add_sum hc1 hc2; rw [hzero, CostVec.zero_add] at h; exact CostVec.le_trans h ⟨by decide, by decide, by decide, by decide⟩), hx10f⟩
    · exact absurd rfl hne42
  exact ⟨witnessSum, witnessDot, spec1, spec2, by decide, by decide,
    by decide, by decide, by decide, by decide, hdec1, hdec2, hrun1, hrun2⟩

private theorem compiler_sound_of_noSeed
    (hvalid : compilerCostBound.valid)
    (hlen : compilerWords.length ≤ MAX_CODE_WORDS)
    (hnoSeed : ∀ w ∈ compilerWords, isSeedWord w = false)
    (hdef : ∀ (payload : List Word),
      1 ≤ payload.length → payload.length ≤ MAX_ARRAY_LEN →
      ∃ steps s',
        stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (compilerCostBound.eval payload.length) ∧
        (s'.getReg .x10 = 0#64 →
          ∃ spec outWords outBound,
            decodeSpecWire payload = some spec ∧
            decodeCompilerOutWire (readOutWords s'.mem (s'.getReg .x11).toNat) = some (outWords, outBound) ∧
            TotalCorrect spec outWords outBound ∧
            WithinBudget spec outBound ∧
            NonVacuous spec))
    (hnt : ∃ (p1 p2 : List Word) (spec1 spec2 : WrelaSpec),
      p1 ≠ p2 ∧ specProfile spec1 ≠ specProfile spec2 ∧
      1 ≤ p1.length ∧ p1.length ≤ MAX_ARRAY_LEN ∧
      1 ≤ p2.length ∧ p2.length ≤ MAX_ARRAY_LEN ∧
      decodeSpecWire p1 = some spec1 ∧ decodeSpecWire p2 = some spec2 ∧
      (∃ st1 s1', stepN st1 (initMachineState compilerWords p1 0#64 0#64 0#64 0#64) = some s1' ∧
        s1'.pc = HALT_ADDR ∧ s1'.cost.le (compilerCostBound.eval p1.length) ∧ s1'.getReg .x10 = 0#64) ∧
      (∃ st2 s2', stepN st2 (initMachineState compilerWords p2 0#64 0#64 0#64 0#64) = some s2' ∧
        s2'.pc = HALT_ADDR ∧ s2'.cost.le (compilerCostBound.eval p2.length) ∧ s2'.getReg .x10 = 0#64)) :
    CompilerSound compilerWords compilerCostBound := by
  refine ⟨hvalid, hlen, ?_, ?_⟩
  · intro payload et st h1 hmax
    obtain ⟨steps, s', hrun, hpc, hcost, hok⟩ := hdef payload h1 hmax
    have hcode : CodeNoSeed (initMachineState compilerWords payload 0#64 0#64 0#64 0#64).code :=
      codeNoSeed_loadWords CODE_BASE compilerWords hnoSeed
    obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ := stepN_independent_of_entropy hcode hrun et st
    refine ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, fun hx10 => ?_⟩
    have hx10' : s'.getReg .x10 = 0#64 := by
      have : s2'.getReg .x10 = s'.getReg .x10 := by unfold MachineState.getReg; rw [hregs]
      exact this.symm.trans hx10
    have hx11' : s2'.getReg .x11 = s'.getReg .x11 := by unfold MachineState.getReg; rw [hregs]
    rw [hmem, hx11']; exact hok hx10'
  · obtain ⟨p1, p2, spec1, spec2, hne, hprof, h1a, h1b, h2a, h2b, hd1, hd2,
            ⟨st1, s1', hr1, hp1, hc1, hx1⟩, ⟨st2, s2', hr2, hp2, hc2, hx2⟩⟩ := hnt
    refine ⟨p1, p2, spec1, spec2, hne, hprof, h1a, h1b, h2a, h2b, hd1, hd2, ?_, ?_⟩
    · intro et st
      have hcode : CodeNoSeed (initMachineState compilerWords p1 0#64 0#64 0#64 0#64).code :=
        codeNoSeed_loadWords CODE_BASE compilerWords hnoSeed
      obtain ⟨s2, hr, hregs, _, hp, hc, _⟩ := stepN_independent_of_entropy hcode hr1 et st
      exact ⟨st1, s2, hr, hp.trans hp1, by rw [hc]; exact hc1, by unfold MachineState.getReg; rw [hregs]; exact hx1⟩
    · intro et st
      have hcode : CodeNoSeed (initMachineState compilerWords p2 0#64 0#64 0#64 0#64).code :=
        codeNoSeed_loadWords CODE_BASE compilerWords hnoSeed
      obtain ⟨s2, hr, hregs, _, hp, hc, _⟩ := stepN_independent_of_entropy hcode hr2 et st
      exact ⟨st2, s2, hr, hp.trans hp2, by rw [hc]; exact hc2, by unfold MachineState.getReg; rw [hregs]; exact hx2⟩

theorem compiler_sound :
    WrelaCore.Constitution.CompilerSound compilerWords compilerCostBound :=
  compiler_sound_of_noSeed (by decide) (Nat.le_trans (Nat.le_of_eq compilerWords_len) (by decide))
    compilerWords_noSeed compiler_exec_sound compiler_nontrivial_default
"""


def run_self_test(words: List[int]) -> None:
    assert len(words) <= 1020, f"exceeded MAX_CODE_WORDS: {len(words)}"
    for idx, w in enumerate(words):
        op = w & 0x7F
        assert op in (0x13, 0x33, 0x37, 0x03, 0x23, 0x63, 0x6F, 0x67), f"bad opcode {op:#x} at {idx}"
        if op == 0x67:
            assert w == 0x00008067, f"forbidden JALR {w:#x} at {idx}"

    def check(wire: List[int], exp_words: List[int], exp_cost: List[int], label: str) -> None:
        x10, x11, out_mem, cost = sc.sim_rv64(words, wire, mode="machine")
        assert x10 == 0, f"{label}: expected x10=0, got {x10}"
        exp_out = exp_cost + [len(exp_words)] + sc.pack_inst_words(exp_words)
        assert x11 == len(exp_out), f"{label}: x11={x11} != {len(exp_out)}"
        got = [out_mem[i] for i in range(x11)]
        assert got == exp_out, f"{label}: output wire mismatch"
        for i in range(4):
            assert cost[i] <= COMPILER_COST[i], f"{label}: cost {cost} exceeded {COMPILER_COST}"

    for tie in range(3):
        check(sc.wire_sum(1, 50, tie, (4, 1, 0, 0, 5)), sc.TARGET_SUM_WORDS,
              [2,1,0,0,4, 1,1,0,0,0, 1,1,0,0,1, 0,1,0,0,0], f"sum_t{tie}")
    for op in range(6):
        check(sc.wire_count(3, 100, op, 1, (10, 2, 0, 0, 5)), sc.target_count_words(op),
              [2,1,0,0,4, 1,1,0,0,0, 2,1,0,0,1, 0,1,0,0,0], f"count_op{op}")
        check(sc.wire_contains(1, 256, op, 0, (4, 1, 0, 0, 4)), sc.target_contains_words(op),
              [1,1,0,0,3, 1,1,0,0,0, 2,1,0,0,1, 0,1,0,0,0], f"contains_op{op}")
        check(sc.wire_first(2, 200, op, 2, (4, 1, 0, 0, 6)), sc.target_first_words(op),
              [1,1,0,0,5, 1,1,0,0,0, 2,1,0,0,1, 0,1,0,0,0], f"first_op{op}")
    for is_max in (False, True):
        for tie in range(3):
            check(sc.wire_extremum(is_max, 7, 913, tie, (8, 1, 0, 0, 12)),
                  sc.target_ext_words(is_max, tie == 2),
                  [3,1,0,0,3, 1,1,0,0,0, 2,1,0,0,0, 0,1,0,0,0], f"ext_{is_max}_{tie}")
    check(sc.wire_dot(1, 512, 1, 512, 0, (7, 1, 0, 0, 6)), sc.TARGET_DOT_WORDS,
          [3,1,0,0,5, 2,1,0,0,0, 1,1,0,0,1, 1,1,0,0,0], "dot")
    check(sc.wire_bsearch(1, 1024, (0, 1, 10, 0, 14)), sc.TARGET_BSEARCH_WORDS,
          [0,1,5,0,8, 0,1,1,0,1, 0,1,4,0,5, 0,1,0,0,0], "bsearch")


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate Stage-2 verified 8-family RV64IM compiler C.bin.")
    ap.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    ap.add_argument("--self-test", action="store_true", help="Run Python RV64IM simulator self-test")
    args = ap.parse_args()

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    asm, instrs, meta = build_compiler()
    words = [ins.word for ins in instrs]
    if args.self_test:
        run_self_test(words)
    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words))
    (out_dir / "cost.txt").write_text(sc.cost_csv(*COMPILER_COST) + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(emit_solution_lean(asm, instrs, meta), encoding="utf-8")
    print(f"Wrote C.bin + cost.txt + Solution.lean to {out_dir} ({len(words)} instructions)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
