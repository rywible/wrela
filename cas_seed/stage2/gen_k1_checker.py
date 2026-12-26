#!/usr/bin/env python3
"""Generate the verified multi-family Stage-2 RV64IM proof checker `K1.bin`
and its foundational Lean 4 proof of hardened `WrelaCore.Constitution.CheckerSound`.

Supports ALL 8 pure `procgen.rs` specification families (plus the tight 2-instruction
`n=1` extremum fast path = 9 verified RV64IM templates):
  1. SumMod64        (payload len 57,  spec 28,  9 cand words, 4n+5)
  2. CountPred(op)   (payload len 61,  spec 32, 10 cand words, 5n+5, all 6 CmpOps)
  3. Argmin(tie)     (payload len 68,  spec 36, 15 cand words, 6n+3, all 3 TiePolicies)
     + Argmin n=1    (payload len 61,  spec 36,  2 cand words,    2, all 3 TiePolicies)
  4. Argmax(tie)     (payload len 68,  spec 36, 15 cand words, 6n+3, all 3 TiePolicies)
     + Argmax n=1    (payload len 61,  spec 36,  2 cand words,    2, all 3 TiePolicies)
  5. Contains(op)    (payload len 70,  spec 41, 10 cand words, 4n+4, all 6 CmpOps)
  6. DotProduct      (payload len 73,  spec 42, 13 cand words, 7n+6, multi-array overlap)
  7. FirstIndex(op)  (payload len 94,  spec 65, 10 cand words, 4n+6, all 6 CmpOps)
  8. BinarySearch    (payload len 109, spec 76, 17 cand words, 10*log2(n)+14, sorted)

CLI:
  gen_k1_checker.py --out <out_dir> [--self-test]
"""

from __future__ import annotations

import argparse
import struct
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import stage2_common as lib  # noqa: E402

MASK64 = lib.MASK64

# K1.bin verified constant CostBound (total = 1696 <= 2048 matching k1_checker.wrela.spec!)
K1_MAX_ALU = 1024
K1_MAX_MEM = 256
K1_MAX_BR = 288
K1_MAX_MD = 128


def pack_bits(vals: List[int], width: int = 4) -> int:
    assert 1 <= len(vals) * width <= 64
    mask = (1 << width) - 1
    out = 0
    for i, v in enumerate(vals):
        assert 0 <= v <= mask, f"val {v} out of {width}-bit range"
        out |= (v & mask) << (width * i)
    return out


def pack_actual_bound(
    alu: Tuple[int, int, int],
    mem: Tuple[int, int, int],
    br: Tuple[int, int, int],
    md: Tuple[int, int, int],
) -> int:
    vals = [*alu, *mem, *br, *md]
    assert len(vals) == 12
    return pack_bits(vals, 4)


ACT_SUM = pack_actual_bound((2, 0, 4), (1, 0, 0), (1, 0, 1), (0, 0, 0))
ACT_COUNT = pack_actual_bound((2, 0, 4), (1, 0, 0), (2, 0, 1), (0, 0, 0))
ACT_EXT = pack_actual_bound((3, 0, 3), (1, 0, 0), (2, 0, 0), (0, 0, 0))
ACT_EXT_SINGLE = pack_actual_bound((0, 0, 1), (0, 0, 0), (0, 0, 1), (0, 0, 0))
ACT_CONTAINS = pack_actual_bound((1, 0, 3), (1, 0, 0), (2, 0, 1), (0, 0, 0))
ACT_DOT = pack_actual_bound((3, 0, 5), (2, 0, 0), (1, 0, 1), (1, 0, 0))
ACT_FIRST = pack_actual_bound((1, 0, 5), (1, 0, 0), (2, 0, 1), (0, 0, 0))
ACT_BSEARCH = pack_actual_bound((0, 5, 8), (0, 1, 1), (0, 4, 5), (0, 0, 0))


def fmt_bv64(val: int) -> str:
    return f"0x{val & MASK64:016x}#64"


# ---------------------------------------------------------------------------
# Trace-recording RV64IM Builder (keeps Lean proof PCs 100% locked to asm!)
# ---------------------------------------------------------------------------

class K1Builder:
    def __init__(self) -> None:
        self.a = lib.Assembler()
        self.marks: Dict[str, int] = {}
        self.traces: Dict[str, List[Tuple]] = {}
        self.trace_spans: Dict[str, Tuple[int, int]] = {}
        self._cur_trace: Optional[List[Tuple]] = None
        self._cur_name: Optional[str] = None
        self._cur_start: int = 0

    def begin_trace(self, name: str) -> None:
        lst: List[Tuple] = []
        self.traces[name] = lst
        self._cur_trace = lst
        self._cur_name = name
        self._cur_start = self.a.pc()

    def end_trace(self) -> None:
        assert self._cur_name is not None
        self.trace_spans[self._cur_name] = (self._cur_start, self.a.pc())
        self._cur_trace = None
        self._cur_name = None

    def rec(self, item: Tuple) -> None:
        if self._cur_trace is not None:
            self._cur_trace.append(item)

    def pc(self) -> int:
        return self.a.pc()

    def label(self, name: str) -> int:
        self.marks[name] = self.a.pc()
        return self.a.label(name)

    def mark(self, name: str) -> int:
        self.marks[name] = self.a.pc()
        return self.marks[name]

    def emit(self, op: str, *args: int, target: Optional[str] = None) -> int:
        return self.a.emit(op, *args, target=target)

    def _emit_u32_ops(self, rd: int, val: int) -> List[Tuple[str, int, Tuple[int, ...]]]:
        val &= 0xFFFFFFFF
        hi20, lo12 = lib.split_u32_lui_addi(val)
        ops: List[Tuple[str, int, Tuple[int, ...]]] = []
        if hi20 == 0:
            p = self.emit("ADDI", rd, 0, lo12)
            ops.append(("ADDI", p, (rd, 0, lo12)))
        elif lo12 == 0:
            p = self.emit("LUI", rd, hi20)
            ops.append(("LUI", p, (rd, hi20)))
        else:
            p1 = self.emit("LUI", rd, hi20)
            p2 = self.emit("ADDI", rd, rd, lo12)
            ops.append(("LUI", p1, (rd, hi20)))
            ops.append(("ADDI", p2, (rd, rd, lo12)))
        return ops

    def load_u32_compact(self, rd: int, val: int) -> List[Tuple[str, int, Tuple[int, ...]]]:
        ops = self._emit_u32_ops(rd, val)
        self.rec(("load_const", rd, val & 0xFFFFFFFF, ops))
        return ops

    def _emit_u64_ops(self, rd: int, tmp: int, val: int) -> List[Tuple[str, int, Tuple[int, ...]]]:
        assert rd != tmp and rd != 0 and tmp != 0
        val &= MASK64
        ops: List[Tuple[str, int, Tuple[int, ...]]] = []
        if val < 2048:
            p = self.emit("ADDI", rd, 0, val)
            ops.append(("ADDI", p, (rd, 0, val)))
            return ops
        lo32 = val & 0xFFFFFFFF
        hi32 = (val >> 32) & 0xFFFFFFFF
        if lo32 == 0:
            ops.extend(self._emit_u32_ops(rd, hi32))
            p = self.emit("SLLI", rd, rd, 32)
            ops.append(("SLLI", p, (rd, rd, 32)))
            return ops
        lo_hi20, lo_lo12 = lib.split_u32_lui_addi(lo32)
        v_lo64 = (lib.sext(lo_hi20 << 12, 32) + lib.sext(lo_lo12, 12)) & MASK64
        assert (v_lo64 & 0xFFFFFFFF) == lo32
        hi_adj = hi32 ^ (v_lo64 >> 32)
        if hi_adj == 0:
            ops.extend(self._emit_u32_ops(rd, lo32))
            return ops
        ops.extend(self._emit_u32_ops(rd, hi_adj))
        p1 = self.emit("SLLI", rd, rd, 32)
        ops.append(("SLLI", p1, (rd, rd, 32)))
        ops.extend(self._emit_u32_ops(tmp, lo32))
        p2 = self.emit("XOR", rd, rd, tmp)
        ops.append(("XOR", p2, (rd, rd, tmp)))
        return ops

    def load_u64_compact(self, rd: int, tmp: int, val: int) -> List[Tuple[str, int, Tuple[int, ...]]]:
        ops = self._emit_u64_ops(rd, tmp, val)
        self.rec(("load_const", rd, val & MASK64, ops))
        return ops

    def acc_zero(self, idx: int) -> None:
        p = self.pc()
        self.emit("LD", 5, 10, 8 * idx)
        self.emit("OR", 28, 28, 5)
        self.rec(("acc_zero", p, idx))

    def acc_imm(self, idx: int, val: int) -> None:
        if val == 0:
            self.acc_zero(idx)
            return
        assert 0 < val < 2048
        p = self.pc()
        self.emit("LD", 5, 10, 8 * idx)
        self.emit("XORI", 5, 5, val)
        self.emit("OR", 28, 28, 5)
        self.rec(("acc_imm", p, idx, val))

    def acc_u64(self, idx: int, lo32: int, hi32: int) -> None:
        val = (lo32 & 0xFFFFFFFF) | ((hi32 & 0xFFFFFFFF) << 32)
        load_ops = self._emit_u64_ops(6, 7, val)
        p_chk = self.pc()
        self.emit("LD", 5, 10, 8 * idx)
        self.emit("XOR", 5, 5, 6)
        self.emit("OR", 28, 28, 5)
        self.rec(("acc_const64", idx, val, load_ops, p_chk))

    def acc_u32(self, idx: int, lo32: int) -> None:
        assert (lo32 & 0x80000000) == 0, f"lo32 has bit 31 set: {lo32:#x}"
        load_ops = self._emit_u32_ops(6, lo32)
        p_chk = self.pc()
        self.emit("LD", 5, 10, 8 * idx)
        self.emit("XOR", 5, 5, 6)
        self.emit("OR", 28, 28, 5)
        self.rec(("acc_const64", idx, lo32 & 0xFFFFFFFF, load_ops, p_chk))

    def acc_packed(
        self, name: str, start: int, vals: List[int], width: int = 4, reuse_ptr: bool = False
    ) -> None:
        packed = pack_bits(vals, width)
        mask = (1 << width) - 1
        p_init6 = None
        if not reuse_ptr:
            p_init6 = self.emit("ADDI", 6, 10, 8 * start)
        p_init7 = self.emit("ADDI", 7, 6, 8 * len(vals))
        load_ops = self._emit_u64_ops(24, 25, packed)
        lbl = f"pk_{name}"
        p_loop = self.label(lbl)
        self.emit("LD", 5, 6, 0)
        self.emit("ANDI", 25, 24, mask)
        self.emit("XOR", 5, 5, 25)
        self.emit("OR", 28, 28, 5)
        self.emit("SRLI", 24, 24, width)
        self.emit("ADDI", 6, 6, 8)
        self.emit("BLTU", 6, 7, target=lbl)
        self.rec(("acc_packed", name, start, vals, width, p_init6, p_init7, load_ops, p_loop))

    def cmp_branch_compact(
        self, name: str, op_reg: int, off: int, negate: bool, dst_reg: int
    ) -> Dict[str, int]:
        words = [lib.cmp_branch_word(op, off, negate=negate) for op in range(6)]
        splits = [lib.split_u32_lui_addi(w) for w in words]
        lo12 = splits[0][1]
        assert all(s[1] == lo12 for s in splits)
        assert all((w & 0x80000000) == 0 for w in words)
        nbit = 1 if negate else 0
        base01 = min(splits[0][0], splits[1][0])
        base25 = min(splits[2][0], splits[5][0])
        base34 = min(splits[4][0], splits[3][0])
        for op in range(6):
            base = base01 if op < 2 else (base34 if op in (3, 4) else base25)
            expected_hi20 = base + ((op & 1) ^ nbit)
            assert splits[op][0] == expected_hi20
        c01 = f"cmp_{name}_01"
        c34 = f"cmp_{name}_34"
        cdone = f"cmp_{name}_done"
        p0 = self.pc()
        self.emit("ADDI", 5, 0, 2)
        self.emit("BLTU", op_reg, 5, target=c01)
        self.emit("ADDI", 6, op_reg, -3)
        self.emit("BLTU", 6, 5, target=c34)
        self.emit("LUI", dst_reg, base25)
        self.emit("JAL", 0, target=cdone)
        p_01 = self.label(c01)
        self.emit("LUI", dst_reg, base01)
        self.emit("JAL", 0, target=cdone)
        p_34 = self.label(c34)
        self.emit("LUI", dst_reg, base34)
        p_done = self.label(cdone)
        self.emit("ANDI", 5, op_reg, 1)
        if negate:
            self.emit("XORI", 5, 5, 1)
        self.emit("SLLI", 5, 5, 12)
        self.emit("ADD", dst_reg, dst_reg, 5)
        self.emit("ADDI", dst_reg, dst_reg, lo12)
        p_end = self.pc()
        return {
            "p0": p0, "p_01": p_01, "p_34": p_34, "p_done": p_done, "p_end": p_end,
            "off": off, "negate": int(negate), "base01": base01, "base25": base25,
            "base34": base34, "lo12": lo12, "op_reg": op_reg, "dst_reg": dst_reg,
        }


def build_k1() -> Tuple[K1Builder, Dict[str, Dict[str, int]]]:
    b = K1Builder()
    cmp_infos: Dict[str, Dict[str, int]] = {}

    b.mark("start")
    b.emit("ADDI", 28, 0, 0)
    b.emit("ADDI", 5, 0, 73)
    b.emit("BEQ", 11, 5, target="fam_dot")
    b.emit("ADDI", 5, 0, 57)
    b.emit("BLTU", 11, 5, target="reject")

    b.mark("single_hdr")
    b.begin_trace("single_hdr")
    b.acc_zero(0)
    b.acc_imm(1, 1)
    b.acc_imm(5, 1)
    b.acc_zero(6)
    b.end_trace()
    b.mark("single_bounds")
    b.emit("LD", 18, 10, 16)
    b.emit("LD", 19, 10, 24)
    b.emit("BEQ", 18, 0, target="reject")
    b.emit("BLTU", 19, 18, target="reject")
    b.emit("ADDI", 5, 0, 1025)
    b.emit("BGEU", 19, 5, target="reject")

    b.mark("single_dispatch")
    for length, lbl in [
        (61, "fam_len61"),
        (68, "fam_ext"),
        (70, "fam_contains"),
        (94, "fam_first"),
        (109, "fam_bsearch"),
    ]:
        b.emit("ADDI", 5, 0, length)
        b.emit("BEQ", 11, 5, target=lbl)
    b.emit("ADDI", 5, 0, 57)
    b.emit("BNE", 11, 5, target="reject")

    # Family 1: SumMod64 (len=57)
    b.label("fam_sum")
    b.begin_trace("sum_spec")
    b.acc_zero(4)
    b.acc_packed("sum", 7, [0, 1, 2, 0, 4, 0, 15, 0, 0, 2, 0, 3, 0, 7, 0], width=4)
    b.end_trace()
    b.mark("sum_tie")
    b.emit("LD", 20, 10, 8 * 22)
    b.emit("ADDI", 5, 0, 3)
    b.emit("BGEU", 20, 5, target="reject")
    b.mark("sum_code")
    b.begin_trace("sum_code")
    b.acc_imm(48, 9)
    sum_pk = lib.pack_inst_words(lib.TARGET_SUM_WORDS)
    for k in range(4):
        b.acc_u64(49 + k, sum_pk[k] & 0xFFFFFFFF, sum_pk[k] >> 32)
    b.acc_u32(53, sum_pk[4])
    b.end_trace()
    b.mark("sum_setup")
    b.emit("ADDI", 12, 10, 8 * 28)
    b.begin_trace("sum_setup_consts")
    b.load_u64_compact(14, 5, lib.make_family_tag(lib.FAM_SUM, 0, 9))
    b.load_u64_compact(15, 5, ACT_SUM)
    b.end_trace()
    b.mark("sum_jmp")
    b.emit("JAL", 0, target="common_tail")

    # Length 61 split: w[4] == 0 -> Extremum-Single; w[4] == 1 -> CountPred
    b.label("fam_len61")
    b.emit("LD", 5, 10, 8 * 4)
    b.emit("BEQ", 5, 0, target="fam_ext_single_pre")
    b.emit("XORI", 5, 5, 1)
    b.emit("OR", 28, 28, 5)

    # Family 2: CountPred(op) (len=61)
    b.mark("fam_count")
    b.begin_trace("count_spec")
    b.acc_packed("cnt1", 7, [0, 1, 2, 0, 4, 0, 16, 0, 0, 2, 0, 2], width=5)
    b.acc_packed("cnt2", 20, [3, 0, 7, 0, 1, 0], width=4)
    b.end_trace()
    b.mark("count_op_tie")
    b.emit("LD", 21, 10, 8 * 19)
    b.emit("ADDI", 5, 0, 6)
    b.emit("BGEU", 21, 5, target="reject")
    b.emit("LD", 20, 10, 8 * 26)
    b.emit("ADDI", 5, 0, 3)
    b.emit("BGEU", 20, 5, target="reject")
    b.mark("count_code1")
    b.begin_trace("count_code1")
    b.acc_imm(52, 10)
    cnt0 = lib.target_count_words(0)
    cnt_pk = lib.pack_inst_words(cnt0)
    b.acc_u64(53, cnt_pk[0] & 0xFFFFFFFF, cnt_pk[0] >> 32)
    b.acc_u64(54, cnt_pk[1] & 0xFFFFFFFF, cnt_pk[1] >> 32)
    b.end_trace()
    cmp_infos["count"] = b.cmp_branch_compact("count", 21, 8, True, 23)
    b.mark("count_w55")
    b.begin_trace("count_w55_hi")
    b.load_u32_compact(6, cnt0[5])
    b.end_trace()
    b.mark("count_w55_chk")
    b.emit("SLLI", 6, 6, 32)
    b.emit("OR", 6, 6, 23)
    b.emit("LD", 5, 10, 8 * 55)
    b.emit("XOR", 5, 5, 6)
    b.emit("OR", 28, 28, 5)
    b.mark("count_code2")
    b.begin_trace("count_code2")
    b.acc_u64(56, cnt_pk[3] & 0xFFFFFFFF, cnt_pk[3] >> 32)
    b.acc_u64(57, cnt_pk[4] & 0xFFFFFFFF, cnt_pk[4] >> 32)
    b.end_trace()
    b.mark("count_setup")
    b.emit("ADDI", 12, 10, 8 * 32)
    b.emit("ADDI", 14, 0, lib.FAM_COUNT)
    b.emit("SLLI", 14, 14, 32)
    b.emit("SLLI", 5, 21, 16)
    b.emit("OR", 14, 14, 5)
    b.emit("ADDI", 14, 14, 10)
    b.begin_trace("count_act")
    b.load_u64_compact(15, 5, ACT_COUNT)
    b.end_trace()
    b.mark("count_jmp")
    b.emit("JAL", 0, target="common_tail")

    # Family 3a & 3b: Argmin/Argmax (len=68 15-word, OR len=61 n=1 2-word)
    b.label("fam_ext_single_pre")
    b.emit("XORI", 5, 18, 1)
    b.emit("OR", 28, 28, 5)
    b.emit("XORI", 5, 19, 1)
    b.emit("OR", 28, 28, 5)
    b.emit("JAL", 0, target="fam_ext_spec")

    b.label("fam_ext")
    b.begin_trace("ext_w4")
    b.acc_zero(4)
    b.end_trace()

    b.label("fam_ext_spec")
    b.begin_trace("ext_spec")
    b.acc_packed("ext", 7, [0, 2, 2, 2, 4, 0, 2, 0, 8, 0, 0, 2, 0, 2, 3, 3], width=4)
    for idx, val in [(23, 0), (25, 0), (26, 3), (27, 0), (29, 0)]:
        b.acc_imm(idx, val)
    b.end_trace()
    b.mark("ext_dir")
    b.emit("LD", 20, 10, 8 * 30)
    b.emit("ADDI", 5, 0, 3)
    b.emit("BGEU", 20, 5, target="reject")
    b.emit("LD", 21, 10, 8 * 24)
    b.emit("LD", 22, 10, 8 * 28)
    b.emit("ADDI", 5, 0, 4)
    b.emit("BNE", 21, 5, target="ext_is_max")
    b.emit("XORI", 5, 22, 7)
    b.emit("OR", 28, 28, 5)
    b.emit("ADDI", 13, 0, lib.FAM_ARGMIN)
    b.emit("JAL", 0, target="ext_dir_done")
    b.label("ext_is_max")
    b.emit("XORI", 5, 21, 7)
    b.emit("OR", 28, 28, 5)
    b.emit("XORI", 5, 22, 4)
    b.emit("OR", 28, 28, 5)
    b.emit("ADDI", 13, 0, lib.FAM_ARGMAX)
    b.label("ext_dir_done")
    b.emit("ADDI", 12, 10, 8 * 36)
    b.emit("SLLI", 14, 13, 32)
    b.emit("SLLI", 5, 20, 16)
    b.emit("OR", 14, 14, 5)
    b.emit("ADDI", 5, 0, 61)
    b.emit("BNE", 11, 5, target="ext_full_code")
    b.mark("ext_single_code")
    b.begin_trace("ext_single_code")
    b.acc_imm(56, 2)
    b.acc_u64(57, lib.TARGET_EXT_SINGLE_WORDS[0], lib.TARGET_EXT_SINGLE_WORDS[1])
    b.end_trace()
    b.mark("ext_single_setup")
    b.emit("ADDI", 14, 14, 2)
    b.begin_trace("ext_single_act")
    b.load_u64_compact(15, 5, ACT_EXT_SINGLE)
    b.end_trace()
    b.mark("ext_single_jmp")
    b.emit("JAL", 0, target="common_tail")

    b.label("ext_full_code")
    b.begin_trace("ext_full_code1")
    b.acc_imm(56, 15)
    ext_f = lib.TARGET_EXT_FIXED
    b.acc_u64(57, ext_f[0], ext_f[1])
    b.acc_u64(58, ext_f[2], ext_f[3])
    b.acc_u64(59, ext_f[4], ext_f[5])
    b.end_trace()
    w7_sp = {k: lib.split_u32_lui_addi(v) for k, v in lib.TARGET_EXT_W7.items()}
    w7_lo12 = w7_sp[(False, False)][1]
    assert all(sp[1] == w7_lo12 for sp in w7_sp.values())
    b.mark("ext_w7_disp")
    b.emit("ADDI", 5, 0, lib.FAM_ARGMAX)
    b.emit("BEQ", 13, 5, target="ext_w7_max")
    b.emit("ADDI", 5, 0, 2)
    b.emit("BEQ", 20, 5, target="ext_w7_min_l")
    b.emit("LUI", 23, w7_sp[(False, False)][0])
    b.emit("JAL", 0, target="ext_w7_chk")
    b.label("ext_w7_min_l")
    b.emit("LUI", 23, w7_sp[(False, True)][0])
    b.emit("JAL", 0, target="ext_w7_chk")
    b.label("ext_w7_max")
    b.emit("ADDI", 5, 0, 2)
    b.emit("BEQ", 20, 5, target="ext_w7_max_l")
    b.emit("LUI", 23, w7_sp[(True, False)][0])
    b.emit("JAL", 0, target="ext_w7_chk")
    b.label("ext_w7_max_l")
    b.emit("LUI", 23, w7_sp[(True, True)][0])
    b.label("ext_w7_chk")
    b.emit("ADDI", 23, 23, w7_lo12)
    b.emit("SLLI", 6, 23, 32)
    b.begin_trace("ext_w60_lo")
    b.load_u32_compact(7, ext_f[6])
    b.end_trace()
    b.mark("ext_w60_chk")
    b.emit("OR", 6, 6, 7)
    b.emit("LD", 5, 10, 8 * 60)
    b.emit("XOR", 5, 5, 6)
    b.emit("OR", 28, 28, 5)
    b.mark("ext_full_code2")
    b.begin_trace("ext_full_code2")
    b.acc_u64(61, ext_f[8], ext_f[9])
    b.acc_u64(62, ext_f[10], ext_f[11])
    b.acc_u64(63, ext_f[12], ext_f[13])
    b.acc_u32(64, ext_f[14])
    b.end_trace()
    b.mark("ext_full_setup")
    b.emit("ADDI", 14, 14, 15)
    b.begin_trace("ext_full_act")
    b.load_u64_compact(15, 5, ACT_EXT)
    b.end_trace()
    b.mark("ext_full_jmp")
    b.emit("JAL", 0, target="common_tail")

    # Family 4: Contains(op) (len=70)
    b.label("fam_contains")
    b.begin_trace("contains_spec")
    b.acc_imm(4, 1)
    b.acc_packed("con1", 7, [0, 2, 2, 3, 4, 0, 0, 1, 7, 2, 0, 4, 0, 0, 1, 9], width=4, reuse_ptr=False)
    b.acc_packed("con2", 23, [0, 0, 2, 0, 2], width=4, reuse_ptr=True)
    b.acc_packed("con3", 29, [3, 0, 7, 0, 1, 0], width=4, reuse_ptr=False)
    b.end_trace()
    b.mark("contains_op_tie")
    b.emit("LD", 21, 10, 8 * 28)
    b.emit("ADDI", 5, 0, 6)
    b.emit("BGEU", 21, 5, target="reject")
    b.emit("LD", 20, 10, 8 * 35)
    b.emit("ADDI", 5, 0, 3)
    b.emit("BGEU", 20, 5, target="reject")
    b.mark("contains_code1")
    b.begin_trace("contains_code1")
    b.acc_imm(61, 10)
    con0 = lib.target_contains_words(0)
    con_pk = lib.pack_inst_words(con0)
    b.acc_u64(62, con_pk[0] & 0xFFFFFFFF, con_pk[0] >> 32)
    b.end_trace()
    cmp_infos["contains"] = b.cmp_branch_compact("contains", 21, 20, False, 23)
    b.mark("contains_w63")
    b.emit("SLLI", 6, 23, 32)
    b.begin_trace("contains_w63_lo")
    b.load_u32_compact(7, con0[2])
    b.end_trace()
    b.mark("contains_w63_chk")
    b.emit("OR", 6, 6, 7)
    b.emit("LD", 5, 10, 8 * 63)
    b.emit("XOR", 5, 5, 6)
    b.emit("OR", 28, 28, 5)
    b.mark("contains_code2")
    b.begin_trace("contains_code2")
    b.acc_u64(64, con_pk[2] & 0xFFFFFFFF, con_pk[2] >> 32)
    b.acc_u64(65, con_pk[3] & 0xFFFFFFFF, con_pk[3] >> 32)
    b.acc_u64(66, con_pk[4] & 0xFFFFFFFF, con_pk[4] >> 32)
    b.end_trace()
    b.mark("contains_setup")
    b.emit("ADDI", 12, 10, 8 * 41)
    b.emit("ADDI", 14, 0, lib.FAM_CONTAINS)
    b.emit("SLLI", 14, 14, 32)
    b.emit("SLLI", 5, 21, 16)
    b.emit("OR", 14, 14, 5)
    b.emit("ADDI", 14, 14, 10)
    b.begin_trace("contains_act")
    b.load_u64_compact(15, 5, ACT_CONTAINS)
    b.end_trace()
    b.mark("contains_jmp")
    b.emit("JAL", 0, target="common_tail")

    # Family 5: DotProduct (len=73)
    b.label("fam_dot")
    b.begin_trace("dot_hdr")
    b.acc_zero(0)
    b.acc_imm(1, 2)
    b.end_trace()
    b.mark("dot_bounds")
    b.emit("LD", 18, 10, 16)
    b.emit("LD", 19, 10, 24)
    b.emit("LD", 20, 10, 32)
    b.emit("LD", 21, 10, 40)
    b.emit("BEQ", 18, 0, target="reject")
    b.emit("BLTU", 19, 18, target="reject")
    b.emit("BEQ", 20, 0, target="reject")
    b.emit("BLTU", 21, 20, target="reject")
    b.emit("ADDI", 5, 0, 1025)
    b.emit("BGEU", 19, 5, target="reject")
    b.emit("BGEU", 21, 5, target="reject")
    b.emit("ADD", 6, 19, 21)
    b.emit("BGEU", 6, 5, target="reject")
    b.emit("BLTU", 21, 18, target="reject")
    b.emit("BLTU", 19, 20, target="reject")
    b.mark("dot_spec")
    b.begin_trace("dot_spec")
    b.acc_packed("dot1", 6, [0, 1, 0, 1, 2, 0, 2, 0, 2, 1, 1, 2, 0, 4, 0, 15], width=4, reuse_ptr=False)
    b.acc_packed("dot2", 22, [0, 0, 2, 0, 8, 2, 3, 0, 7, 0, 3, 1, 7, 0], width=4, reuse_ptr=True)
    b.end_trace()
    b.mark("dot_tie")
    b.emit("LD", 22, 10, 8 * 36)
    b.emit("ADDI", 5, 0, 3)
    b.emit("BGEU", 22, 5, target="reject")
    b.mark("dot_code")
    b.begin_trace("dot_code")
    b.acc_imm(62, 13)
    dot_pk = lib.pack_inst_words(lib.TARGET_DOT_WORDS)
    for k in range(6):
        b.acc_u64(63 + k, dot_pk[k] & 0xFFFFFFFF, dot_pk[k] >> 32)
    b.acc_u32(69, dot_pk[6])
    b.end_trace()
    b.mark("dot_setup")
    b.emit("ADDI", 12, 10, 8 * 42)
    b.begin_trace("dot_setup_consts")
    b.load_u64_compact(14, 5, lib.make_family_tag(lib.FAM_DOT, 0, 13))
    b.load_u64_compact(15, 5, ACT_DOT)
    b.end_trace()
    b.mark("dot_jmp")
    b.emit("JAL", 0, target="common_tail")

    # Family 6: FirstIndex(op) (len=94)
    b.label("fam_first")
    b.begin_trace("first_spec1")
    b.acc_imm(4, 1)
    b.acc_packed("first1", 7, [0, 1, 5, 4, 4, 2, 2, 4, 0, 2, 0, 2], width=4, reuse_ptr=False)
    b.end_trace()
    b.mark("first_op")
    b.emit("LD", 21, 10, 8 * 19)
    b.emit("ADDI", 5, 0, 6)
    b.emit("BGEU", 21, 5, target="reject")
    b.emit("ADDI", 5, 0, 2)
    b.emit("BLTU", 21, 5, target="first_neg_lt2")
    b.emit("ADDI", 5, 0, 7)
    b.emit("SUB", 22, 5, 21)
    b.emit("JAL", 0, target="first_neg_done")
    b.label("first_neg_lt2")
    b.emit("XORI", 22, 21, 1)
    b.label("first_neg_done")
    b.emit("LD", 5, 10, 8 * 32)
    b.emit("XOR", 5, 5, 22)
    b.emit("OR", 28, 28, 5)
    b.emit("LD", 5, 10, 8 * 52)
    b.emit("XOR", 5, 5, 22)
    b.emit("OR", 28, 28, 5)
    b.mark("first_spec2")
    b.begin_trace("first_spec2")
    b.acc_packed("first2", 20, [3, 0, 4, 0, 1, 0, 8, 0, 0, 4, 0, 2], width=4, reuse_ptr=False)
    b.acc_packed("first3", 33, [3, 0, 7, 0, 1, 0, 4, 2, 0, 4, 0, 2, 0, 8, 0, 0], width=4, reuse_ptr=False)
    for idx, val in [(49, 2), (50, 0), (51, 2)]:
        b.acc_imm(idx, val)
    b.acc_packed("first4", 53, [3, 0, 7, 0, 1, 0], width=4, reuse_ptr=False)
    b.end_trace()
    b.mark("first_tie")
    b.emit("LD", 20, 10, 8 * 59)
    b.emit("ADDI", 5, 0, 3)
    b.emit("BGEU", 20, 5, target="reject")
    b.mark("first_code1")
    b.begin_trace("first_code1")
    b.acc_imm(85, 10)
    fst0 = lib.target_first_words(0)
    fst_pk = lib.pack_inst_words(fst0)
    b.acc_u64(86, fst_pk[0] & 0xFFFFFFFF, fst_pk[0] >> 32)
    b.acc_u64(87, fst_pk[1] & 0xFFFFFFFF, fst_pk[1] >> 32)
    b.end_trace()
    cmp_infos["first"] = b.cmp_branch_compact("first", 21, 12, False, 23)
    b.mark("first_w88")
    b.begin_trace("first_w88_hi")
    b.load_u32_compact(6, fst0[5])
    b.end_trace()
    b.mark("first_w88_chk")
    b.emit("SLLI", 6, 6, 32)
    b.emit("OR", 6, 6, 23)
    b.emit("LD", 5, 10, 8 * 88)
    b.emit("XOR", 5, 5, 6)
    b.emit("OR", 28, 28, 5)
    b.mark("first_code2")
    b.begin_trace("first_code2")
    b.acc_u64(89, fst_pk[3] & 0xFFFFFFFF, fst_pk[3] >> 32)
    b.acc_u64(90, fst_pk[4] & 0xFFFFFFFF, fst_pk[4] >> 32)
    b.end_trace()
    b.mark("first_setup")
    b.emit("ADDI", 12, 10, 8 * 65)
    b.emit("ADDI", 14, 0, lib.FAM_FIRST)
    b.emit("SLLI", 14, 14, 32)
    b.emit("SLLI", 5, 21, 16)
    b.emit("OR", 14, 14, 5)
    b.emit("ADDI", 14, 14, 10)
    b.begin_trace("first_act")
    b.load_u64_compact(15, 5, ACT_FIRST)
    b.end_trace()
    b.mark("first_jmp")
    b.emit("JAL", 0, target="common_tail")

    # Family 7: BinarySearch (len=109)
    b.label("fam_bsearch")
    b.begin_trace("bsearch_body")
    b.acc_imm(4, 1)
    bs_spec = lib.wire_bsearch(1, 10, (0, 1, 16, 0, 32))
    b.acc_packed("bs1", 7,  bs_spec[7:23],  width=4, reuse_ptr=False)
    b.acc_packed("bs2", 23, bs_spec[23:39], width=4, reuse_ptr=True)
    b.acc_packed("bs3", 39, bs_spec[39:55], width=4, reuse_ptr=True)
    b.acc_packed("bs4", 55, bs_spec[55:71], width=4, reuse_ptr=True)
    b.acc_imm(96, 17)
    bs_pk = lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)
    for k in range(8):
        b.acc_u64(97 + k, bs_pk[k] & 0xFFFFFFFF, bs_pk[k] >> 32)
    b.acc_u32(105, bs_pk[8])
    b.end_trace()
    b.mark("bsearch_setup")
    b.emit("ADDI", 12, 10, 8 * 76)
    b.begin_trace("bsearch_setup_consts")
    b.load_u64_compact(14, 5, lib.make_family_tag(lib.FAM_BSEARCH, 0, 17))
    b.load_u64_compact(15, 5, ACT_BSEARCH)
    b.end_trace()

    # Shared Common Tail
    b.label("common_tail")
    b.emit("ADDI", 16, 0, 0)
    b.emit("ADDI", 17, 0, 0)
    b.emit("ADDI", 18, 0, 0)
    b.emit("ADDI", 19, 0, 0)
    b.emit("ADDI", 20, 12, 0)
    b.emit("ADDI", 21, 12, 160)
    b.emit("ADDI", 22, 0, 1)
    b.emit("SLLI", 22, 22, 32)
    b.emit("LUI",  23, 16)

    b.label("axis_loop")
    b.emit("LD",   5,  20, 0)
    b.emit("LD",   6,  20, 8)
    b.emit("LD",   7,  20, 16)
    b.emit("LD",   29, 20, 24)
    b.emit("LD",   30, 20, 32)
    b.emit("BEQ",  6,  0,  target="reject")
    b.emit("BGEU", 6,  23, target="reject")
    b.emit("BGEU", 5,  22, target="reject")
    b.emit("BGEU", 7,  22, target="reject")
    b.emit("BGEU", 29, 22, target="reject")
    b.emit("BGEU", 30, 22, target="reject")
    b.emit("ANDI", 24, 15, 15)
    b.emit("MUL",  24, 24, 6)
    b.emit("BLTU", 5,  24, target="reject")
    b.emit("SRLI", 15, 15, 4)
    b.emit("ANDI", 24, 15, 15)
    b.emit("BLTU", 7,  24, target="reject")
    b.emit("SRLI", 15, 15, 4)
    b.emit("ANDI", 24, 15, 15)
    b.emit("BLTU", 30, 24, target="reject")
    b.emit("SRLI", 15, 15, 4)
    b.emit("ADD",  24, 5,  6)
    b.emit("ADDI", 24, 24, -1)
    b.emit("DIVU", 24, 24, 6)
    b.emit("ADD",  16, 16, 24)
    b.emit("ADD",  17, 17, 7)
    b.emit("ADD",  18, 18, 29)
    b.emit("ADD",  19, 19, 30)
    b.emit("ADDI", 20, 20, 40)
    b.emit("BLTU", 20, 21, target="axis_loop")

    b.mark("budget_chk")
    b.emit("LD",   5,  12, -40)
    b.emit("LD",   6,  12, -32)
    b.emit("LD",   7,  12, -24)
    b.emit("LD",   29, 12, -16)
    b.emit("LD",   30, 12, -8)
    b.emit("BEQ",  6,  0,  target="reject")
    b.emit("BGEU", 6,  23, target="reject")
    b.emit("MUL",  24, 16, 6)
    b.emit("BLTU", 5,  24, target="reject")
    b.emit("BLTU", 7,  17, target="reject")
    b.emit("BLTU", 29, 18, target="reject")
    b.emit("BLTU", 30, 19, target="reject")

    b.mark("cert_chk")
    b.emit("ADDI", 20, 11, -3)
    b.emit("SLLI", 20, 20, 3)
    b.emit("ADD",  20, 10, 20)
    b.emit("LD",   5,  20, 0)
    b.begin_trace("cert_magic")
    b.load_u64_compact(6, 7, lib.CERT_MAGIC)
    b.end_trace()
    b.mark("cert_after_magic")
    b.emit("BNE",  5,  6,  target="reject")
    b.emit("LD",   5,  20, 8)
    b.emit("BNE",  5,  14, target="reject")
    b.emit("SRLI", 5,  6,  32)
    b.emit("ADDI", 6,  10, 0)
    b.emit("ADDI", 7,  0,  lib.CERT_MULT)
    b.label("cert_loop")
    b.emit("LD",   29, 6,  0)
    b.emit("XOR",  5,  5,  29)
    b.emit("MUL",  5,  5,  7)
    b.emit("ADDI", 5,  5,  lib.CERT_ADD)
    b.emit("ADDI", 6,  6,  8)
    b.emit("BLTU", 6,  20, target="cert_loop")
    b.mark("cert_digest_cmp")
    b.emit("LD",   29, 20, 16)
    b.emit("BNE",  5,  29, target="reject")

    b.mark("finish")
    b.emit("BNE",  28, 0,  target="reject")
    b.emit("ADDI", 10, 0,  0)
    b.emit("JALR", 0,  1,  0)

    b.label("reject")
    b.emit("ADDI", 10, 0,  1)
    b.emit("JALR", 0,  1,  0)

    b.a.resolve()
    assert len(b.a.instrs) <= 1020, f"K1.bin exceeded 1020 words: {len(b.a.instrs)}"
    return b, cmp_infos


# ---------------------------------------------------------------------------
# Lean 4 Proof Emitter — Load Const & Trace Block Lemmas
# ---------------------------------------------------------------------------

def emit_load_const_lemma(
    lemma_name: str,
    rd: int,
    expected_val: int,
    ops: List[Tuple[str, int, Tuple[int, ...]]],
) -> Tuple[str, int, List[int]]:
    """Emit a standalone lemma for a compact constant load sequence.
    Returns `(lean_src, n_alu, written_regs_sorted)`.
    """
    p_start = ops[0][1]
    p_end = ops[-1][1] + 1
    n_ops = len(ops)
    written = sorted({args[0] for _, _, args in ops})
    excl = " ∧ ".join(f"r ≠ .x{r}" for r in written)
    lines: List[str] = []
    lines.append(f"private theorem {lemma_name} (s0 : MachineState)")
    lines.append(f"    (hp0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_start}))")
    lines.append(f"    (hcd0 : s0.code = K1Code) :")
    lines.append(f"    ∃ s', stepN {n_ops} s0 = some s' ∧")
    lines.append(f"      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p_end}) ∧")
    lines.append(f"      s'.code = K1Code ∧ s'.mem = s0.mem ∧")
    lines.append(f"      s'.cost = s0.cost + {{ alu := {n_ops}, mem := 0, branch := 0, mulDiv := 0 }} ∧")
    lines.append(f"      s'.getReg .x{rd} = {fmt_bv64(expected_val)} ∧")
    lines.append(f"      (∀ r, {excl} → s'.getReg r = s0.getReg r) := by")

    cur = "s0"
    val_expr: Dict[int, str] = {}
    has_r1 = False
    for step_i, (op, pc, args) in enumerate(ops):
        nxt = f"t{step_i}"
        hp_cur = "hp0" if cur == "s0" else f"hp_{cur}"
        hcd_cur = "hcd0" if cur == "s0" else f"hcd_{cur}"
        if op == "ADDI":
            r_d, r_s, imm = args
            imm_s = lib.fmt_bv(12, imm)
            lines.append(
                f"  obtain ⟨{nxt}, hs_{nxt}, hp_{nxt}, hcd_{nxt}, hm_{nxt}, hco_{nxt}, hr_{nxt}⟩ := "
                f"mk_step_reg (by decide) (step_ADDI {cur} .x{r_d} .x{r_s} {imm_s} (by rw [{hcd_cur}, {hp_cur}]; exact hc{pc}))"
            )
            lines.append(f"  rw [{hp_cur}, code_pc_add4 {pc} (by decide)] at hp_{nxt}")
            lines.append(f"  rw [{hcd_cur}] at hcd_{nxt}")
            if r_s == 0:
                val_expr[r_d] = f"(0#64 + BitVec.signExtend 64 {imm_s})"
                lines.append(f"  have hv_{nxt} : {nxt}.getReg .x{r_d} = {val_expr[r_d]} := by rw [reg_eq hr_{nxt}, MachineState.getReg_x0]")
            else:
                val_expr[r_d] = f"({val_expr[r_s]} + BitVec.signExtend 64 {imm_s})"
                lines.append(f"  have hv_{nxt} : {nxt}.getReg .x{r_d} = {val_expr[r_d]} := by rw [reg_eq hr_{nxt}, hv_{cur}]")
        elif op == "LUI":
            r_d, hi20 = args
            hi_s = lib.fmt_bv(20, hi20)
            lines.append(
                f"  obtain ⟨{nxt}, hs_{nxt}, hp_{nxt}, hcd_{nxt}, hm_{nxt}, hco_{nxt}, hr_{nxt}⟩ := "
                f"mk_step_reg (by decide) (step_LUI {cur} .x{r_d} {hi_s} (by rw [{hcd_cur}, {hp_cur}]; exact hc{pc}))"
            )
            lines.append(f"  rw [{hp_cur}, code_pc_add4 {pc} (by decide)] at hp_{nxt}")
            lines.append(f"  rw [{hcd_cur}] at hcd_{nxt}")
            val_expr[r_d] = f"(immU64 {hi_s})"
            lines.append(f"  have hv_{nxt} : {nxt}.getReg .x{r_d} = {val_expr[r_d]} := by rw [reg_eq hr_{nxt}]")
        elif op == "SLLI":
            r_d, r_s, sh = args
            sh_s = lib.fmt_bv(6, sh)
            lines.append(
                f"  obtain ⟨{nxt}, hs_{nxt}, hp_{nxt}, hcd_{nxt}, hm_{nxt}, hco_{nxt}, hr_{nxt}⟩ := "
                f"mk_step_reg (by decide) (step_SLLI {cur} .x{r_d} .x{r_s} {sh_s} (by rw [{hcd_cur}, {hp_cur}]; exact hc{pc}))"
            )
            lines.append(f"  rw [{hp_cur}, code_pc_add4 {pc} (by decide)] at hp_{nxt}")
            lines.append(f"  rw [{hcd_cur}] at hcd_{nxt}")
            val_expr[r_d] = f"({val_expr[r_s]} <<< ({sh_s}).toNat)"
            lines.append(f"  have hv_{nxt} : {nxt}.getReg .x{r_d} = {val_expr[r_d]} := by rw [reg_eq hr_{nxt}, hv_{cur}]")
            if ops[-1][0] == "XOR":
                has_r1 = True
                lines.append(f"  have hv_r1 : {nxt}.getReg .x{r_d} = {val_expr[r_d]} := hv_{nxt}")
        elif op == "XOR":
            r_d, r_1, r_2 = args
            lines.append(
                f"  obtain ⟨{nxt}, hs_{nxt}, hp_{nxt}, hcd_{nxt}, hm_{nxt}, hco_{nxt}, hr_{nxt}⟩ := "
                f"mk_step_reg (by decide) (step_XOR {cur} .x{r_d} .x{r_1} .x{r_2} (by rw [{hcd_cur}, {hp_cur}]; exact hc{pc}))"
            )
            lines.append(f"  rw [{hp_cur}, code_pc_add4 {pc} (by decide)] at hp_{nxt}")
            lines.append(f"  rw [{hcd_cur}] at hcd_{nxt}")
            val_expr[r_d] = f"({val_expr[r_1]} ^^^ {val_expr[r_2]})"
            lines.append(f"  have hv_{nxt} : {nxt}.getReg .x{r_d} = {val_expr[r_d]} := by rw [reg_eq hr_{nxt}, hv_{cur}, hv_r1]")
        else:
            raise RuntimeError(f"unexpected load op {op}")

        if has_r1 and op not in ("SLLI", "XOR"):
            r1_reg = ops[-1][2][1]
            lines.append(f"  have hv_r1 : {nxt}.getReg .x{r1_reg} = {val_expr[r1_reg]} := (reg_ne hr_{nxt} .x{r1_reg} (by decide)).trans hv_r1")
        cur = nxt

    st_vars = ["s0"] + [f"t{i}" for i in range(n_ops)]
    step_chain = ", ".join(
        f"stepN_cons {n_ops - 1 - i} {st_vars[i]} {st_vars[i+1]} hs_{st_vars[i+1]}"
        for i in range(n_ops)
    )
    lines.append(f"  refine ⟨{cur}, by rw [{step_chain}, stepN_zero], hp_{cur}, hcd_{cur}, ?_, ?_, ?_, ?_⟩")
    mem_trans = f"hm_{st_vars[n_ops]}"
    for i in range(n_ops - 1, 0, -1):
        mem_trans = f"({mem_trans}).trans hm_{st_vars[i]}"
    lines.append(f"  · exact {mem_trans}")
    cost_rws = ", ".join(f"hco_{st_vars[i]}" for i in range(n_ops, 0, -1))
    if n_ops == 1:
        lines.append(f"  · exact hco_{st_vars[1]}")
    else:
        lines.append(f"  · rw [{cost_rws}]; simp [CostVec.add_assoc]; rfl")
    lines.append(f"  · rw [hv_{cur}]; rfl")
    lines.append(f"  · intro r hr")
    if len(written) == 1:
        lines.append(f"    have hne_{written[0]} : r ≠ .x{written[0]} := hr")
    else:
        pats = ", ".join(f"hne_{r}" for r in written)
        lines.append(f"    obtain ⟨{pats}⟩ := hr")
    reg_trans = "rfl"
    for i in range(n_ops, 0, -1):
        w_reg = ops[i - 1][2][0]
        step_t = f"reg_ne hr_{st_vars[i]} r hne_{w_reg}"
        reg_trans = step_t if reg_trans == "rfl" else f"({reg_trans}).trans ({step_t})"
    lines.append(f"    exact {reg_trans}")
    return "\n".join(lines) + "\n", n_ops, written


def emit_trace_block_lemma(
    lemma_name: str,
    trace: List[Tuple],
    start_pc: int,
    end_pc: int,
    min_payload_len: int,
) -> Tuple[str, List[Tuple[int, int]], Tuple[int, int, int, int]]:
    """Emit a composable block lemma for a trace of `acc_zero/imm/const64/packed` ops."""
    helper_lemmas: List[str] = []
    checks: List[Tuple[int, int]] = []
    tot_alu = tot_mem = tot_br = 0
    step_lines: List[str] = []
    all_states: List[Tuple[str, str]] = []
    st_to_item: Dict[str, Tuple] = {}
    cur_s = "s0"
    sub_idx = 0

    for item in trace:
        kind = item[0]
        if kind == "acc_zero":
            _, pc, idx = item
            nxt = f"st{sub_idx}"
            sub_idx += 1
            step_lines.append(
                f"  obtain ⟨{nxt}, hr_{nxt}, ha_{nxt}, hc_{nxt}, hreg_{nxt}, hacc_{nxt}⟩ := "
                f"exec_acc_zero payload {pc} {idx} {cur_s} ha_{cur_s} (by omega) hmax hc{pc} hc{pc+1} (by decide) (by decide)"
            )
            checks.append((idx, 0))
            all_states.append((nxt, "reg5_28"))
            st_to_item[nxt] = item
            tot_alu += 1; tot_mem += 1
            cur_s = nxt
        elif kind == "acc_imm":
            _, pc, idx, val = item
            nxt = f"st{sub_idx}"
            sub_idx += 1
            val_bv = lib.fmt_bv(12, val)
            step_lines.append(
                f"  obtain ⟨{nxt}, hr_{nxt}, ha_{nxt}, hc_{nxt}, hreg_{nxt}, hacc_{nxt}⟩ := "
                f"exec_acc_imm payload {pc} {idx} {val_bv} {cur_s} ha_{cur_s} (by omega) hmax hc{pc} hc{pc+1} hc{pc+2} (by decide) (by decide)"
            )
            checks.append((idx, val))
            all_states.append((nxt, "reg5_28"))
            st_to_item[nxt] = item
            tot_alu += 2; tot_mem += 1
            cur_s = nxt
        elif kind == "acc_const64":
            _, idx, val, load_ops, p_chk = item
            lname = f"{lemma_name}_ld{sub_idx}"
            l_src, n_alu, written = emit_load_const_lemma(lname, 6, val, load_ops)
            helper_lemmas.append(l_src)
            lift_fn = "k1_lift_load67" if len(written) == 2 else "k1_lift_load6"
            mid = f"sm{sub_idx}"
            nxt = f"st{sub_idx}"
            sub_idx += 1
            step_lines.append(
                f"  obtain ⟨{mid}, hr_{mid}, ha_{mid}, hc_{mid}, hx6_{mid}, hreg_{mid}⟩ := "
                f"{lift_fn} payload {cur_s} ha_{cur_s} ({lname} {cur_s} ha_{cur_s}.1 ha_{cur_s}.2.1)"
            )
            step_lines.append(
                f"  obtain ⟨{nxt}, hr_{nxt}, ha_{nxt}, hc_{nxt}, hreg_{nxt}, hacc_{nxt}⟩ := "
                f"exec_acc_x6 payload {p_chk} {idx} {fmt_bv64(val)} {mid} ha_{mid} hx6_{mid} (by omega) hmax hc{p_chk} hc{p_chk+1} hc{p_chk+2} (by decide) (by decide)"
            )
            checks.append((idx, val))
            all_states.append((mid, "reg6_7"))
            all_states.append((nxt, "reg5_28"))
            st_to_item[nxt] = item
            tot_alu += n_alu + 2; tot_mem += 1
            cur_s = nxt
        elif kind == "acc_packed":
            _, name, start, vals, width, p_init6, p_init7, load_ops, p_loop = item
            packed = pack_bits(vals, width)
            mask = (1 << width) - 1
            count = len(vals)
            lname = f"{lemma_name}_pkld{sub_idx}"
            l_src, n_alu, written = emit_load_const_lemma(lname, 24, packed, load_ops)
            helper_lemmas.append(l_src)
            lift_fn = "k1_lift_load2425" if len(written) == 2 else "k1_lift_load24"
            nxt = f"st{sub_idx}"
            tag = sub_idx
            sub_idx += 1
            if p_init6 is not None:
                m6 = f"sp6_{tag}"
                step_lines.append(
                    f"  obtain ⟨{m6}, hr_{m6}, ha_{m6}, hc_{m6}, hx6_{m6}, hreg_{m6}⟩ := "
                    f"exec_set_x6_ptr payload {p_init6} {start} {cur_s} ha_{cur_s} (by decide) (by decide) (by decide) hc{p_init6}"
                )
                all_states.append((m6, "reg6"))
                prev_for_7 = m6
                tot_alu += 1
            else:
                prev_for_7 = cur_s
            m7 = f"sp7_{tag}"
            step_lines.append(
                f"  obtain ⟨{m7}, hr_{m7}, ha_{m7}, hc_{m7}, hx6_{m7}, hx7_{m7}, hreg_{m7}⟩ := "
                f"exec_set_x7_end payload {p_init7} {start} {count} {prev_for_7} ha_{prev_for_7} hx6_{prev_for_7} (by decide) (by decide) (by decide) hc{p_init7}"
            )
            all_states.append((m7, "reg7"))
            m24 = f"sp24_{tag}"
            step_lines.append(
                f"  obtain ⟨{m24}, hr_{m24}, ha_{m24}, hc_{m24}, hx24_{m24}, hreg_{m24}⟩ := "
                f"{lift_fn} payload {m7} ha_{m7} ({lname} {m7} ha_{m7}.1 ha_{m7}.2.1)"
            )
            all_states.append((m24, "reg24_25"))
            step_lines.append(
                f"  obtain ⟨{nxt}, hr_{nxt}, ha_{nxt}, hc_{nxt}, hx6_{nxt}, hreg_{nxt}, hacc_{nxt}⟩ := "
                f"exec_packed_loop payload {p_loop} {start} {count} {width} {mask}#12 {fmt_bv64(packed)} {m24} ha_{m24} "
                f"((hreg_{m24} .x6 (by decide)).trans hx6_{m7}) "
                f"((hreg_{m24} .x7 (by decide)).trans hx7_{m7}) "
                f"hx24_{m24} (by decide) (by omega) hmax (by decide) (by decide) "
                f"hc{p_loop} hc{p_loop+1} hc{p_loop+2} hc{p_loop+3} hc{p_loop+4} hc{p_loop+5} hc{p_loop+6}"
            )
            all_states.append((nxt, "reg_pk"))
            st_to_item[nxt] = item
            for j_i, v in enumerate(vals):
                checks.append((start + j_i, v))
            tot_alu += 1 + n_alu + 5 * count
            tot_mem += count
            tot_br += count
            cur_s = nxt
        else:
            raise RuntimeError(f"unexpected trace item {kind}")

    pred_name = f"{lemma_name}_OK"
    lines: List[str] = helper_lemmas
    lines.append(f"private def {pred_name} (payload : List Word) (hlen : {min_payload_len} ≤ payload.length) : Prop :=")
    if not checks:
        lines.append("  True")
    else:
        lines.append("  " + " ∧\n  ".join(
            f"payload[{idx}]'(Nat.lt_of_lt_of_le (by decide) hlen) = {fmt_bv64(val)}"
            for idx, val in checks
        ))
    lines.append("")

    lines.append(
        f"private theorem {lemma_name} (payload : List Word) (hlen : {min_payload_len} ≤ payload.length)\n"
        f"    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s0 : MachineState) (ha_s0 : K1At payload s0 {start_pc}) :\n"
        f"    ∃ s', K1Steps s0 s' ∧ K1At payload s' {end_pc} ∧\n"
        f"      s'.cost = s0.cost + {{ alu := {tot_alu}, mem := {tot_mem}, branch := {tot_br}, mulDiv := 0 }} ∧\n"
        f"      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧\n"
        f"      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ {pred_name} payload hlen) := by"
    )
    lines.extend(step_lines)

    k1st = f"hr_{all_states[0][0]}"
    for var, _ in all_states[1:]:
        k1st = f"k1Steps_trans ({k1st}) hr_{var}"
    lines.append(f"  refine ⟨{cur_s}, {k1st}, ha_{cur_s}, ?_, ?_, ?_⟩")
    cost_rws = ", ".join(f"hc_{var}" for var, _ in reversed(all_states))
    if len(all_states) == 1:
        lines.append(f"  · exact hc_{all_states[0][0]}")
    else:
        lines.append(f"  · rw [{cost_rws}]; simp [CostVec.add_assoc]; rfl")
    lines.append("  · intro r ⟨hn5, hn6, hn7, hn24, hn25, hn28⟩")
    reg_chain = "rfl"
    for var, kind in reversed(all_states):
        if kind == "reg5_28":
            step_e = f"hreg_{var} r ⟨hn5, hn28⟩"
        elif kind == "reg6_7":
            step_e = f"hreg_{var} r ⟨hn6, hn7⟩"
        elif kind == "reg6":
            step_e = f"hreg_{var} r hn6"
        elif kind == "reg7":
            step_e = f"hreg_{var} r hn7"
        elif kind == "reg24_25":
            step_e = f"hreg_{var} r ⟨hn24, hn25⟩"
        elif kind == "reg_pk":
            step_e = f"hreg_{var} r ⟨hn5, hn6, hn24, hn25, hn28⟩"
        else:
            raise RuntimeError(kind)
        reg_chain = step_e if reg_chain == "rfl" else f"({reg_chain}).trans ({step_e})"
    lines.append(f"    exact {reg_chain}")

    lines.append(f"  · unfold {pred_name}")
    lines.append("    constructor")
    lines.append("    · intro hfin")
    cur_h = "hfin"
    extracted: List[str] = []
    for var, kind in reversed(all_states):
        if kind == "reg5_28":
            lines.append(f"      obtain ⟨hprev_{var}, hchk_{var}⟩ := (hacc_{var}).mp {cur_h}")
            extracted.append(f"hchk_{var}")
            cur_h = f"hprev_{var}"
        elif kind == "reg_pk":
            item = st_to_item[var]
            _, _, start, vals, width, _, _, _, _ = item
            lines.append(f"      obtain ⟨hprev_{var}, hlp_{var}⟩ := (hacc_{var}).mp {cur_h}")
            for j_i in range(len(vals) - 1, -1, -1):
                extracted.append(f"(hlp_{var} {j_i} (by decide))")
            cur_h = f"hprev_{var}"
        else:
            lines.append(f"      rw [hreg_{var} .x28 (by decide)] at {cur_h}")
    extracted.reverse()
    if not extracted:
        lines.append(f"      exact ⟨{cur_h}, trivial⟩")
    elif len(extracted) == 1:
        lines.append(f"      exact ⟨{cur_h}, {extracted[0]}⟩")
    else:
        lines.append(f"      exact ⟨{cur_h}, ⟨" + ", ".join(extracted) + "⟩⟩")

    lines.append("    · intro hpre")
    if not checks:
        lines.append("      have ha : s0.getReg .x28 = 0#64 := hpre.1")
    elif len(checks) == 1:
        lines.append("      obtain ⟨ha, hcw_0⟩ := hpre")
    else:
        cnames = [f"hcw_{i}" for i in range(len(checks))]
        lines.append("      obtain ⟨ha, ⟨" + ", ".join(cnames) + "⟩⟩ := hpre")
    chk_pos = 0
    for var, kind in all_states:
        if kind == "reg5_28":
            lines.append(f"      have ha : {var}.getReg .x28 = 0#64 := (hacc_{var}).mpr ⟨ha, hcw_{chk_pos}⟩")
            chk_pos += 1
        elif kind == "reg_pk":
            item = st_to_item[var]
            _, _, start, vals, width, _, _, _, _ = item
            cnt = len(vals)
            lines.append(
                f"      have hlp_{var} : ∀ i (hi : i < {cnt}), payload[{start} + i]'(by omega) = "
                f"(({fmt_bv64(pack_bits(vals, width))} >>> ({width} * i)) &&& BitVec.signExtend 64 {(1 << width) - 1}#12) := by"
            )
            lines.append("        intro i hi")
            lines.append("        match i, hi with")
            for j_i in range(cnt):
                lines.append(f"        | {j_i}, _ => exact hcw_{chk_pos + j_i}")
            lines.append(f"        | _ + {cnt}, hi => omega")
            lines.append(f"      have ha : {var}.getReg .x28 = 0#64 := (hacc_{var}).mpr ⟨ha, hlp_{var}⟩")
            chk_pos += cnt
        else:
            lines.append(f"      have ha : {var}.getReg .x28 = 0#64 := (hreg_{var} .x28 (by decide)).trans ha")
    lines.append("      exact ha")
    lines.append("")
    return "\n".join(lines) + "\n", checks, (tot_alu, tot_mem, tot_br, 0)


# ---------------------------------------------------------------------------
# Lean 4 Proof Emitter — Core Library, Guard Helpers, Common Tail
# ---------------------------------------------------------------------------

def emit_k1_core_lean(b: K1Builder) -> str:
    m = b.marks
    pc_tail = m["common_tail"]
    pc_ax = m["axis_loop"]
    pc_bud = m["budget_chk"]
    pc_cert = m["cert_chk"]
    pc_after_magic = m["cert_after_magic"]
    pc_cloop = m["cert_loop"]
    pc_dcmp = m["cert_digest_cmp"]
    pc_fin = m["finish"]
    pc_rej = m["reject"]

    cert_magic_ops = b.traces["cert_magic"][0][3]
    cert_magic_lemma, cert_magic_alu, cert_magic_written = emit_load_const_lemma(
        "exec_load_cert_magic", 6, lib.CERT_MAGIC, cert_magic_ops
    )
    cert_magic_lift = "k1_lift_load67" if len(cert_magic_written) == 2 else "k1_lift_load6"

    assert pc_ax == pc_tail + 9
    assert pc_bud == pc_ax + 30
    assert pc_cert == pc_bud + 12
    assert pc_after_magic == pc_cert + 4 + cert_magic_alu
    assert pc_cloop == pc_after_magic + 6
    assert pc_dcmp == pc_cloop + 6
    assert pc_fin == pc_dcmp + 2
    assert pc_rej == pc_fin + 3

    def br13(src: int, dst: int) -> str:
        return lib.fmt_bv(13, (dst - src) * 4)

    return f"""
/-! ## Section 1: K1 Core Execution Invariants, Guards, Loops, Cost Dominance & Common Tail -/

private def K1Code : Word → Option InstWord := loadWords CODE_BASE checkerWords
private def K1Mem (payload : List Word) : Word → BitVec 8 := initMemWords IN_BASE payload

private def K1At (payload : List Word) (s : MachineState) (pcIdx : Nat) : Prop :=
  s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcIdx) ∧
  s.code = K1Code ∧
  s.mem = K1Mem payload ∧
  s.getReg .x1 = HALT_ADDR ∧
  s.getReg .x10 = IN_BASE ∧
  s.getReg .x11 = BitVec.ofNat 64 payload.length

private def K1Steps (s1 s2 : MachineState) : Prop :=
  ∃ steps, stepN steps s1 = some s2

private theorem k1Steps_refl (s : MachineState) : K1Steps s s :=
  ⟨0, stepN_zero s⟩

private theorem k1Steps_one {{s1 s2 : MachineState}} (h : step s1 = some s2) : K1Steps s1 s2 :=
  ⟨1, by rw [stepN_cons 0 s1 s2 h, stepN_zero]⟩

private theorem k1Steps_trans {{s1 s2 s3 : MachineState}}
    (h1 : K1Steps s1 s2) (h2 : K1Steps s2 s3) : K1Steps s1 s3 := by
  rcases h1 with ⟨n1, hn1⟩; rcases h2 with ⟨n2, hn2⟩
  exact ⟨n1 + n2, by rw [stepN_add, hn1]; exact hn2⟩

private def CERT_MAGIC_W : Word := {fmt_bv64(lib.CERT_MAGIC)}
private def CERT_SEED_W : Word := {fmt_bv64(lib.CERT_SEED)}

private def SoundPayload (payload : List Word) : Prop :=
  ∃ spec candWords candBound,
    decodeCheckerInputWire payload = some (spec, candWords, candBound) ∧
    TotalCorrect spec candWords candBound ∧
    WithinBudget spec candBound ∧
    NonVacuous spec

private def SoundPayloadWithCert (payload : List Word) : Prop :=
  SoundPayload payload ∧
  (∀ (_ : 3 ≤ payload.length), payload[payload.length - 3]'(by omega) = CERT_MAGIC_W)

private def K1Halts (s : MachineState) (maxCost : CostVec) (P_acc P_exact : Prop) : Prop :=
  ∃ steps s',
    stepN steps s = some s' ∧
    s'.pc = HALT_ADDR ∧
    s'.cost.le (s.cost + maxCost) ∧
    (s'.getReg .x10 = 0#64 → P_acc) ∧
    (P_exact → s'.getReg .x10 = 0#64)

private theorem k1Halts_mono {{s : MachineState}} {{c1 c2 : CostVec}} {{P1 P2 Q1 Q2 : Prop}}
    (h : K1Halts s c1 P1 Q1) (hc : c1.le c2) (hp : P1 → P2) (hq : Q2 → Q1) :
    K1Halts s c2 P2 Q2 := by
  rcases h with ⟨steps, s', hrun, hpc, hcost, hacc, hex⟩
  exact ⟨steps, s', hrun, hpc,
    CostVec.le_trans hcost (CostVec.add_le_add (CostVec.le_refl s.cost) hc),
    fun h0 => hp (hacc h0), fun q => hex (hq q)⟩

private theorem costVec_add_mk (a1 m1 b1 d1 a2 m2 b2 d2 : Nat) :
    ({{ alu := a1, mem := m1, branch := b1, mulDiv := d1 }} : CostVec) +
    {{ alu := a2, mem := m2, branch := b2, mulDiv := d2 }} =
    {{ alu := a1 + a2, mem := m1 + m2, branch := b1 + b2, mulDiv := d1 + d2 }} := rfl

private theorem costVec_le_mk {{a1 m1 b1 d1 a2 m2 b2 d2 : Nat}}
    (h1 : a1 ≤ a2) (h2 : m1 ≤ m2) (h3 : b1 ≤ b2) (h4 : d1 ≤ d2) :
    CostVec.le {{ alu := a1, mem := m1, branch := b1, mulDiv := d1 }}
               {{ alu := a2, mem := m2, branch := b2, mulDiv := d2 }} := ⟨h1, h2, h3, h4⟩

private theorem costVec_le_add_right {{a b c : CostVec}} (h : a.le b) : a.le (b + c) :=
  CostVec.le_trans h ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem costVec_add_le_add_left_const {{a b c d : CostVec}} (h : (a + b).le c) :
    (a + (b + d)).le (c + d) := by
  rw [← CostVec.add_assoc]; exact CostVec.add_le_add h (CostVec.le_refl d)

private theorem bv_ofNat_add_word (a : Nat) (w : Word) :
    BitVec.ofNat 64 a + w = BitVec.ofNat 64 (a + w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]

private theorem k1Halts_pre {{s0 s1 : MachineState}} {{dc c1 cTot : CostVec}} {{P Q : Prop}}
    (hr : K1Steps s0 s1) (hc1 : s1.cost = s0.cost + dc)
    (hh : K1Halts s1 c1 P Q) (hle : (dc + c1).le cTot) :
    K1Halts s0 cTot P Q := by
  rcases hr with ⟨n0, hn0⟩; rcases hh with ⟨n1, s', hn1, hpc, hcost, hacc, hex⟩
  refine ⟨n0 + n1, s', by rw [stepN_add, hn0]; exact hn1, hpc, ?_, hacc, hex⟩
  rw [hc1, CostVec.add_assoc] at hcost
  exact CostVec.le_trans hcost (CostVec.add_le_add (CostVec.le_refl s0.cost) hle)

private theorem cons_drop_eq {{xs : List Word}} {{i : Nat}} {{v : Word}} {{rest : List Word}}
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hr : xs.drop (i + 1) = rest) :
    xs.drop i = v :: rest := by
  rw [List.drop_eq_getElem_cons hi, hv, hr]

private theorem ptr_inBase_add (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) (himm : 8 * k < 2048) :
    IN_BASE + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) = IN_BASE + BitVec.ofNat 64 (8 * k) := by
  have h := ptr_add_nat 0 k (by omega) himm
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add] at h
  exact h

private theorem ptr_sub_const (k d : Nat) (hk : d ≤ k) (hmax : k ≤ MAX_ARRAY_LEN)
    (hd : 0 < d) (hd2 : 8 * d ≤ 2048) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 (BitVec.ofNat 12 (4096 - 8 * d)) =
      IN_BASE + BitVec.ofNat 64 (8 * (k - d)) := by
  apply BitVec.eq_of_toNat_eq
  have hse : (BitVec.signExtend 64 (BitVec.ofNat 12 (4096 - 8 * d))).toNat = 2 ^ 64 - 8 * d := by
    rw [BitVec.toNat_signExtend]
    have ht : (BitVec.ofNat 12 (4096 - 8 * d)).toNat = 4096 - 8 * d := Nat.mod_eq_of_lt (by omega)
    have hmsb : (BitVec.ofNat 12 (4096 - 8 * d)).msb = true := by
      rw [BitVec.msb_eq_decide, ht]; exact decide_eq_true (by omega)
    simp only [hmsb, ↓reduceIte, BitVec.toNat_setWidth, ht]
    have hlt : 4096 - 8 * d < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  have hib : IN_BASE.toNat = 0x40000000 := rfl
  have hma : MAX_ARRAY_LEN = 1024 := rfl
  rw [BitVec.toNat_add, ptr_toNat k hmax, hse, ptr_toNat (k - d) (by omega)]
  have h1 : IN_BASE.toNat + 8 * k + (2 ^ 64 - 8 * d) = 2 ^ 64 + (IN_BASE.toNat + 8 * (k - d)) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem isAlignedPC_code (k : Nat) (hk : k < 1020) :
    isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * k)) = true := by
  unfold isAlignedPC
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  have hv : (CODE_BASE + BitVec.ofNat 64 (4 * k)).toNat = 0x80000000 + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hcb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hv]; exact decide_eq_true (by omega)

private theorem exec_reject (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 {pc_rej})
    (P_acc : Prop) :
    K1Halts s0 {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} P_acc False := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x10 .x0 1#12 (by rw [hcd0, hp0]; exact hc{pc_rej}))
  rw [hp0, code_pc_add4 {pc_rej} (by decide)] at hp1
  rw [hcd0] at hcd1
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1_0
  have hx10_1 : s1.getReg .x10 = 1#64 := by rw [reg_eq hr1, MachineState.getReg_x0]; rfl
  have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1, hp1]; exact hc{pc_rej + 1}) (by rw [hx1_1]; rfl)
  rw [MachineState.setReg_x0] at hs2r
  obtain ⟨s2, hs2, hp2, _, _, hco2, hr2⟩ := mk_step_pc hs2r
  refine ⟨2, s2, by rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    by rw [hp2, hx1_1]; rfl, ?_, ?_, False.elim⟩
  · rw [hco2, hco1, CostVec.add_assoc]; exact CostVec.le_refl _
  · intro h0; have hx := (hr2 .x10).trans hx10_1; rw [hx] at h0; exact absurd h0 (by decide)

private theorem exec_accept (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 {pc_fin + 1})
    (P_acc P_exact : Prop) (hpacc : P_acc) :
    K1Halts s0 {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} P_acc P_exact := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x10 .x0 0#12 (by rw [hcd0, hp0]; exact hc{pc_fin + 1}))
  rw [hp0, code_pc_add4 {pc_fin + 1} (by decide)] at hp1
  rw [hcd0] at hcd1
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1_0
  have hx10_1 : s1.getReg .x10 = 0#64 := by rw [reg_eq hr1, MachineState.getReg_x0]; rfl
  have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1, hp1]; exact hc{pc_fin + 2}) (by rw [hx1_1]; rfl)
  rw [MachineState.setReg_x0] at hs2r
  obtain ⟨s2, hs2, hp2, _, _, hco2, hr2⟩ := mk_step_pc hs2r
  refine ⟨2, s2, by rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    by rw [hp2, hx1_1]; rfl, ?_, fun _ => hpacc, fun _ => (hr2 .x10).trans hx10_1⟩
  rw [hco2, hco1, CostVec.add_assoc]; exact CostVec.le_refl _

/-! ### Reusable Guard Helpers (1-line branch-to-reject proof rules!) -/

private theorem exec_guard_beq_rej (payload : List Word) (pc : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (s0 : MachineState) (ha0 : K1At payload s0 pc) (hpc : pc < 1019)
    (hcode : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.BEQ rs1 rs2 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * pc)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * {pc_rej}))
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hex : P_exact → s0.getReg rs1 ≠ s0.getReg rs2)
    (hcont : ∀ s1, K1At payload s1 (pc + 1) →
      (∀ r, s1.getReg r = s0.getReg r) → s0.getReg rs1 ≠ s0.getReg rs2 →
      K1Halts s1 remCost P_acc P_exact)
    (hco_ok : ({{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} + remCost).le totCost)
    (hrej_ok : ({{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }} : CostVec).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_pc
    (step_BEQ s0 rs1 rs2 imm (by rw [hcd0, hp0]; exact hcode) hv (fun _ => by rw [hp0, htgt]; exact isAlignedPC_code {pc_rej} (by decide)))
  rw [hcd0] at hcd1; rw [hm0] at hm1
  by_cases heq : s0.getReg rs1 = s0.getReg rs2
  · rw [heq, beq_self_eq_true] at hp1; simp only [↓reduceIte, hp0, htgt] at hp1
    have ha1 : K1At payload s1 {pc_rej} := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1
      (k1Halts_mono (exec_reject payload s1 ha1 P_acc) (CostVec.le_refl _) id (fun h => absurd heq (hex h)))
      hrej_ok
  · rw [beq_false_of_ne heq] at hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
    rw [hp0, code_pc_add4 pc (by omega)] at hp1
    have ha1 : K1At payload s1 (pc + 1) := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1 (hcont s1 ha1 hr1 heq) hco_ok

private theorem exec_guard_bne_rej (payload : List Word) (pc : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (s0 : MachineState) (ha0 : K1At payload s0 pc) (hpc : pc < 1019)
    (hcode : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.BNE rs1 rs2 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * pc)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * {pc_rej}))
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hex : P_exact → s0.getReg rs1 = s0.getReg rs2)
    (hcont : ∀ s1, K1At payload s1 (pc + 1) →
      (∀ r, s1.getReg r = s0.getReg r) → s0.getReg rs1 = s0.getReg rs2 →
      K1Halts s1 remCost P_acc P_exact)
    (hco_ok : ({{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} + remCost).le totCost)
    (hrej_ok : ({{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }} : CostVec).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_pc
    (step_BNE s0 rs1 rs2 imm (by rw [hcd0, hp0]; exact hcode) hv (fun _ => by rw [hp0, htgt]; exact isAlignedPC_code {pc_rej} (by decide)))
  rw [hcd0] at hcd1; rw [hm0] at hm1
  by_cases heq : s0.getReg rs1 = s0.getReg rs2
  · have hbf : (s0.getReg rs1 != s0.getReg rs2) = false := by simp [bne, heq]
    rw [hbf] at hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
    rw [hp0, code_pc_add4 pc (by omega)] at hp1
    have ha1 : K1At payload s1 (pc + 1) := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1 (hcont s1 ha1 hr1 heq) hco_ok
  · have hbt : (s0.getReg rs1 != s0.getReg rs2) = true := by simp [bne, beq_false_of_ne heq]
    rw [hbt] at hp1; simp only [↓reduceIte, hp0, htgt] at hp1
    have ha1 : K1At payload s1 {pc_rej} := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1
      (k1Halts_mono (exec_reject payload s1 ha1 P_acc) (CostVec.le_refl _) id (fun h => absurd (hex h) heq))
      hrej_ok

private theorem exec_guard_bltu_rej (payload : List Word) (pc : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (s0 : MachineState) (ha0 : K1At payload s0 pc) (hpc : pc < 1019)
    (hcode : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.BLTU rs1 rs2 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * pc)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * {pc_rej}))
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hex : P_exact → (s0.getReg rs2).toNat ≤ (s0.getReg rs1).toNat)
    (hcont : ∀ s1, K1At payload s1 (pc + 1) →
      (∀ r, s1.getReg r = s0.getReg r) → (s0.getReg rs2).toNat ≤ (s0.getReg rs1).toNat →
      K1Halts s1 remCost P_acc P_exact)
    (hco_ok : ({{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} + remCost).le totCost)
    (hrej_ok : ({{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }} : CostVec).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_pc
    (step_BLTU s0 rs1 rs2 imm (by rw [hcd0, hp0]; exact hcode) hv (fun _ => by rw [hp0, htgt]; exact isAlignedPC_code {pc_rej} (by decide)))
  rw [hcd0] at hcd1; rw [hm0] at hm1
  by_cases hlt : (s0.getReg rs1).toNat < (s0.getReg rs2).toNat
  · have hbt : BitVec.ult (s0.getReg rs1) (s0.getReg rs2) = true := decide_eq_true hlt
    rw [hbt] at hp1; simp only [↓reduceIte, hp0, htgt] at hp1
    have ha1 : K1At payload s1 {pc_rej} := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1
      (k1Halts_mono (exec_reject payload s1 ha1 P_acc) (CostVec.le_refl _) id (fun h => by have := hex h; omega))
      hrej_ok
  · have hge : (s0.getReg rs2).toNat ≤ (s0.getReg rs1).toNat := by omega
    have hbf : BitVec.ult (s0.getReg rs1) (s0.getReg rs2) = false := decide_eq_false hlt
    rw [hbf] at hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
    rw [hp0, code_pc_add4 pc (by omega)] at hp1
    have ha1 : K1At payload s1 (pc + 1) := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1 (hcont s1 ha1 hr1 hge) hco_ok

private theorem exec_guard_bgeu_rej (payload : List Word) (pc : Nat) (rs1 rs2 : Reg) (imm : BitVec 13)
    (s0 : MachineState) (ha0 : K1At payload s0 pc) (hpc : pc < 1019)
    (hcode : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.BGEU rs1 rs2 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * pc)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * {pc_rej}))
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hex : P_exact → (s0.getReg rs1).toNat < (s0.getReg rs2).toNat)
    (hcont : ∀ s1, K1At payload s1 (pc + 1) →
      (∀ r, s1.getReg r = s0.getReg r) → (s0.getReg rs1).toNat < (s0.getReg rs2).toNat →
      K1Halts s1 remCost P_acc P_exact)
    (hco_ok : ({{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} + remCost).le totCost)
    (hrej_ok : ({{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }} : CostVec).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_pc
    (step_BGEU s0 rs1 rs2 imm (by rw [hcd0, hp0]; exact hcode) hv (fun _ => by rw [hp0, htgt]; exact isAlignedPC_code {pc_rej} (by decide)))
  rw [hcd0] at hcd1; rw [hm0] at hm1
  by_cases hlt : (s0.getReg rs1).toNat < (s0.getReg rs2).toNat
  · have hbf : (!BitVec.ult (s0.getReg rs1) (s0.getReg rs2)) = false := by
      unfold BitVec.ult; rw [decide_eq_true hlt]; rfl
    rw [hbf] at hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
    rw [hp0, code_pc_add4 pc (by omega)] at hp1
    have ha1 : K1At payload s1 (pc + 1) := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1 (hcont s1 ha1 hr1 hlt) hco_ok
  · have hbt : (!BitVec.ult (s0.getReg rs1) (s0.getReg rs2)) = true := by
      unfold BitVec.ult; rw [decide_eq_false hlt]; rfl
    rw [hbt] at hp1; simp only [↓reduceIte, hp0, htgt] at hp1
    have ha1 : K1At payload s1 {pc_rej} := ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩
    exact k1Halts_pre (k1Steps_one hs1) hco1
      (k1Halts_mono (exec_reject payload s1 ha1 P_acc) (CostVec.le_refl _) id (fun h => absurd (hex h) hlt))
      hrej_ok

/-! ### Reusable Block Helpers (`acc_zero`, `acc_imm`, `acc_x6`, `packed_loop`) -/

private theorem exec_acc_zero (payload : List Word) (pc idx : Nat) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.OR .x28 .x28 .x5)))
    (hpc : pc < 1018) (himm : 8 * idx < 2048) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 2) ∧
      s'.cost = s0.cost + {{ alu := 1, mem := 1, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[idx]'hidx = 0#64) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  have haddr : s0.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) =
      IN_BASE + BitVec.ofNat 64 (8 * idx) := by rw [hx10_0]; exact ptr_inBase_add idx (by omega) himm
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 (BitVec.ofNat 12 (8 * idx)) (by rw [hcd0, hp0]; exact h1)
      (by rw [haddr]; exact inBase_valid_dword idx (by omega)))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have hx5_1 : s1.getReg .x5 = payload[idx]'hidx := by
    rw [reg_eq hr1, hm0, haddr]; exact readDword_initPureMem payload idx hidx hmax
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_OR s1 .x28 .x28 .x5 (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  refine ⟨s2, k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2),
    ⟨hp2, hcd2, hm2,
     ((reg_ne hr2 .x1 (by decide)).trans (reg_ne hr1 .x1 (by decide))).trans hx1_0,
     ((reg_ne hr2 .x10 (by decide)).trans (reg_ne hr1 .x10 (by decide))).trans hx10_0,
     ((reg_ne hr2 .x11 (by decide)).trans (reg_ne hr1 .x11 (by decide))).trans hx11_0⟩,
    by rw [hco2, hco1, CostVec.add_assoc]; rfl,
    fun r ⟨hn5, hn28⟩ => (reg_ne hr2 r hn28).trans (reg_ne hr1 r hn5), ?_⟩
  rw [reg_eq hr2, reg_ne hr1 .x28 (by decide), hx5_1]; exact or_eq_zero_iff

private theorem exec_acc_imm (payload : List Word) (pc idx : Nat) (v : BitVec 12) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.XORI .x5 .x5 v)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.OR .x28 .x28 .x5)))
    (hpc : pc < 1017) (himm : 8 * idx < 2048) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 3) ∧
      s'.cost = s0.cost + {{ alu := 2, mem := 1, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[idx]'hidx = BitVec.signExtend 64 v) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  have haddr : s0.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) =
      IN_BASE + BitVec.ofNat 64 (8 * idx) := by rw [hx10_0]; exact ptr_inBase_add idx (by omega) himm
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 (BitVec.ofNat 12 (8 * idx)) (by rw [hcd0, hp0]; exact h1)
      (by rw [haddr]; exact inBase_valid_dword idx (by omega)))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have hx5_1 : s1.getReg .x5 = payload[idx]'hidx := by
    rw [reg_eq hr1, hm0, haddr]; exact readDword_initPureMem payload idx hidx hmax
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_XORI s1 .x5 .x5 v (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  have hx5_2 : s2.getReg .x5 = payload[idx]'hidx ^^^ BitVec.signExtend 64 v := by
    rw [reg_eq hr2, hx5_1]
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide)
    (step_OR s2 .x28 .x28 .x5 (by rw [hcd2, hp2]; exact h3))
  rw [hp2, code_pc_add4 (pc + 2) (by omega)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  refine ⟨s3, k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3),
    ⟨hp3, hcd3, hm3,
     (((reg_ne hr3 .x1 (by decide)).trans (reg_ne hr2 .x1 (by decide))).trans (reg_ne hr1 .x1 (by decide))).trans hx1_0,
     (((reg_ne hr3 .x10 (by decide)).trans (reg_ne hr2 .x10 (by decide))).trans (reg_ne hr1 .x10 (by decide))).trans hx10_0,
     (((reg_ne hr3 .x11 (by decide)).trans (reg_ne hr2 .x11 (by decide))).trans (reg_ne hr1 .x11 (by decide))).trans hx11_0⟩,
    by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    fun r ⟨hn5, hn28⟩ => ((reg_ne hr3 r hn28).trans (reg_ne hr2 r hn5)).trans (reg_ne hr1 r hn5), ?_⟩
  rw [reg_eq hr3, (reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide)), hx5_2,
      or_eq_zero_iff, xor_eq_zero_iff]

private theorem exec_acc_x6 (payload : List Word) (pc idx : Nat) (v : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hx6 : s0.getReg .x6 = v)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.XOR .x5 .x5 .x6)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.OR .x28 .x28 .x5)))
    (hpc : pc < 1017) (himm : 8 * idx < 2048) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 3) ∧
      s'.cost = s0.cost + {{ alu := 2, mem := 1, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[idx]'hidx = v) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  have haddr : s0.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) =
      IN_BASE + BitVec.ofNat 64 (8 * idx) := by rw [hx10_0]; exact ptr_inBase_add idx (by omega) himm
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 (BitVec.ofNat 12 (8 * idx)) (by rw [hcd0, hp0]; exact h1)
      (by rw [haddr]; exact inBase_valid_dword idx (by omega)))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have hx5_1 : s1.getReg .x5 = payload[idx]'hidx := by
    rw [reg_eq hr1, hm0, haddr]; exact readDword_initPureMem payload idx hidx hmax
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_XOR s1 .x5 .x5 .x6 (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  have hx5_2 : s2.getReg .x5 = payload[idx]'hidx ^^^ v := by
    rw [reg_eq hr2, hx5_1, (reg_ne hr1 .x6 (by decide)).trans hx6]
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide)
    (step_OR s2 .x28 .x28 .x5 (by rw [hcd2, hp2]; exact h3))
  rw [hp2, code_pc_add4 (pc + 2) (by omega)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  refine ⟨s3, k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3),
    ⟨hp3, hcd3, hm3,
     (((reg_ne hr3 .x1 (by decide)).trans (reg_ne hr2 .x1 (by decide))).trans (reg_ne hr1 .x1 (by decide))).trans hx1_0,
     (((reg_ne hr3 .x10 (by decide)).trans (reg_ne hr2 .x10 (by decide))).trans (reg_ne hr1 .x10 (by decide))).trans hx10_0,
     (((reg_ne hr3 .x11 (by decide)).trans (reg_ne hr2 .x11 (by decide))).trans (reg_ne hr1 .x11 (by decide))).trans hx11_0⟩,
    by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    fun r ⟨hn5, hn28⟩ => ((reg_ne hr3 r hn28).trans (reg_ne hr2 r hn5)).trans (reg_ne hr1 r hn5), ?_⟩
  rw [reg_eq hr3, (reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide)), hx5_2,
      or_eq_zero_iff, xor_eq_zero_iff]

private theorem exec_set_x6_ptr (payload : List Word) (pc start : Nat) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hstart : start ≤ MAX_ARRAY_LEN) (himm : 8 * start < 2048) (hpc : pc < 1019)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.ADDI .x6 .x10 (BitVec.ofNat 12 (8 * start))))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 1) ∧
      s'.cost = s0.cost + {{ alu := 1, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * start) ∧
      (∀ r, r ≠ .x6 → s'.getReg r = s0.getReg r) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x6 .x10 (BitVec.ofNat 12 (8 * start)) (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  refine ⟨s1, k1Steps_one hs1,
    ⟨hp1, hcd1, hm1, (reg_ne hr1 .x1 (by decide)).trans hx1_0,
     (reg_ne hr1 .x10 (by decide)).trans hx10_0, (reg_ne hr1 .x11 (by decide)).trans hx11_0⟩,
    hco1, by rw [reg_eq hr1, hx10_0]; exact ptr_inBase_add start hstart himm, fun r hr => reg_ne hr1 r hr⟩

private theorem exec_set_x7_end (payload : List Word) (pc start count : Nat) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hx6 : s0.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * start))
    (hsum : start + count ≤ MAX_ARRAY_LEN) (himm : 8 * count < 2048) (hpc : pc < 1019)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.ADDI .x7 .x6 (BitVec.ofNat 12 (8 * count))))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 1) ∧
      s'.cost = s0.cost + {{ alu := 1, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * start) ∧
      s'.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (start + count)) ∧
      (∀ r, r ≠ .x7 → s'.getReg r = s0.getReg r) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x7 .x6 (BitVec.ofNat 12 (8 * count)) (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  refine ⟨s1, k1Steps_one hs1,
    ⟨hp1, hcd1, hm1, (reg_ne hr1 .x1 (by decide)).trans hx1_0,
     (reg_ne hr1 .x10 (by decide)).trans hx10_0, (reg_ne hr1 .x11 (by decide)).trans hx11_0⟩,
    hco1, (reg_ne hr1 .x6 (by decide)).trans hx6,
    by rw [reg_eq hr1, hx6]; exact ptr_add_nat start count hsum himm,
    fun r hr => reg_ne hr1 r hr⟩

private theorem ushiftRight_add (w : Word) (a b : Nat) :
    BitVec.ushiftRight (BitVec.ushiftRight w a) b = BitVec.ushiftRight w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  change ((w >>> a) >>> b).toNat = (w >>> (a + b)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem exec_packed_loop_aux (payload : List Word) (pcLoop endIdx width : Nat)
    (mask : BitVec 12) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hend : endIdx ≤ payload.length) (hpc : pcLoop < 1012) (hw : width < 64)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pcLoop)) = some (encode (.LD .x5 .x6 0#12)))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 1))) = some (encode (.ANDI .x25 .x24 mask)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 2))) = some (encode (.XOR .x5 .x5 .x25)))
    (h4 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 3))) = some (encode (.OR .x28 .x28 .x5)))
    (h5 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 4))) = some (encode (.SRLI .x24 .x24 (BitVec.ofNat 6 width))))
    (h6 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 5))) = some (encode (.ADDI .x6 .x6 8#12)))
    (h7 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 6))) = some (encode (.BLTU .x6 .x7 (BitVec.ofNat 13 (8192 - 24))))) :
    ∀ (rem start : Nat) (packed : Word) (s0 : MachineState),
      (_ : 1 ≤ rem) → (hsum : start + rem = endIdx) →
      K1At payload s0 pcLoop →
      s0.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * start) →
      s0.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * endIdx) →
      s0.getReg .x24 = packed →
      ∃ s', K1Steps s0 s' ∧ K1At payload s' (pcLoop + 7) ∧
        s'.cost = s0.cost + {{ alu := 5 * rem, mem := rem, branch := rem, mulDiv := 0 }} ∧
        s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * endIdx) ∧
        (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
        (s'.getReg .x28 = 0#64 ↔
          s0.getReg .x28 = 0#64 ∧
          ∀ i (hi : i < rem),
            payload[start + i]'(by omega) = (BitVec.ushiftRight packed (width * i) &&& BitVec.signExtend 64 mask)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 _; omega
  | succ rem' ih =>
    intro start packed s0 _ hsum ha0 hx6 hx7 hx24
    obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
    have hlt : start < payload.length := by omega
    have haddr : s0.getReg .x6 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * start) := by
      rw [hx6, add_zero_imm]
    obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
      (step_LD s0 .x5 .x6 0#12 (by rw [hcd0, hp0]; exact h1) (by rw [haddr]; exact inBase_valid_dword start (by omega)))
    rw [hp0, code_pc_add4 pcLoop (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
    have hx5_1 : s1.getReg .x5 = payload[start]'hlt := by
      rw [reg_eq hr1, hm0, haddr]; exact readDword_initPureMem payload start hlt hmax
    obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
      (step_ANDI s1 .x25 .x24 mask (by rw [hcd1, hp1]; exact h2))
    rw [hp1, code_pc_add4 (pcLoop + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
    have hx25_2 : s2.getReg .x25 = packed &&& BitVec.signExtend 64 mask := by
      rw [reg_eq hr2, (reg_ne hr1 .x24 (by decide)).trans hx24]
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide)
      (step_XOR s2 .x5 .x5 .x25 (by rw [hcd2, hp2]; exact h3))
    rw [hp2, code_pc_add4 (pcLoop + 2) (by omega)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hx5_3 : s3.getReg .x5 = payload[start]'hlt ^^^ (packed &&& BitVec.signExtend 64 mask) := by
      rw [reg_eq hr3, (reg_ne hr2 .x5 (by decide)).trans hx5_1, hx25_2]
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide)
      (step_OR s3 .x28 .x28 .x5 (by rw [hcd3, hp3]; exact h4))
    rw [hp3, code_pc_add4 (pcLoop + 3) (by omega)] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
    have hx28_4 : s4.getReg .x28 = s0.getReg .x28 ||| (payload[start]'hlt ^^^ (packed &&& BitVec.signExtend 64 mask)) := by
      rw [reg_eq hr4,
          ((reg_ne hr3 .x28 (by decide)).trans (reg_ne hr2 .x28 (by decide))).trans (reg_ne hr1 .x28 (by decide)),
          hx5_3]
    obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide)
      (step_SRLI s4 .x24 .x24 (BitVec.ofNat 6 width) (by rw [hcd4, hp4]; exact h5))
    rw [hp4, code_pc_add4 (pcLoop + 4) (by omega)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
    have hx24_5 : s5.getReg .x24 = BitVec.ushiftRight packed width := by
      rw [reg_eq hr5,
          (((reg_ne hr4 .x24 (by decide)).trans (reg_ne hr3 .x24 (by decide))).trans (reg_ne hr2 .x24 (by decide))).trans (reg_ne hr1 .x24 (by decide)),
          hx24, show (BitVec.ofNat 6 width).toNat = width from Nat.mod_eq_of_lt hw]
    obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_reg (by decide)
      (step_ADDI s5 .x6 .x6 8#12 (by rw [hcd5, hp5]; exact h6))
    rw [hp5, code_pc_add4 (pcLoop + 5) (by omega)] at hp6; rw [hcd5] at hcd6; rw [hm5] at hm6
    have hx6_6 : s6.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (start + 1)) := by
      rw [reg_eq hr6,
          ((((reg_ne hr5 .x6 (by decide)).trans (reg_ne hr4 .x6 (by decide))).trans (reg_ne hr3 .x6 (by decide))).trans (reg_ne hr2 .x6 (by decide))).trans (reg_ne hr1 .x6 (by decide)),
          hx6]
      exact ptr_add8 start (by omega)
    have hx7_6 : s6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * endIdx) :=
      (((((reg_ne hr6 .x7 (by decide)).trans (reg_ne hr5 .x7 (by decide))).trans (reg_ne hr4 .x7 (by decide))).trans (reg_ne hr3 .x7 (by decide))).trans (reg_ne hr2 .x7 (by decide))).trans ((reg_ne hr1 .x7 (by decide)).trans hx7)
    have hback : s6.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 24)) =
        CODE_BASE + BitVec.ofNat 64 (4 * pcLoop) := by
      rw [hp6]
      apply BitVec.eq_of_toNat_eq
      have hcb : CODE_BASE.toNat = 0x80000000 := rfl
      have hse : (BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 24))).toNat = 2 ^ 64 - 24 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, hcb, hse]
      rw [Nat.mod_eq_of_lt (show 4 * (pcLoop + 5 + 1) < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 0x80000000 + 4 * (pcLoop + 5 + 1) < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 4 * pcLoop < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 0x80000000 + 4 * pcLoop < 2 ^ 64 by omega)]
      have h1 : 0x80000000 + 4 * (pcLoop + 5 + 1) + (2 ^ 64 - 24) = 2 ^ 64 + (0x80000000 + 4 * pcLoop) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s7, hs7, hp7, hcd7, hm7, hco7, hr7⟩ := mk_step_pc
      (step_BLTU s6 .x6 .x7 (BitVec.ofNat 13 (8192 - 24)) (by rw [hcd6, hp6]; exact h7)
        (by decide) (fun _ => by rw [hback]; exact isAlignedPC_code pcLoop (by omega)))
    rw [hcd6] at hcd7; rw [hm6] at hm7
    have hult : BitVec.ult (s6.getReg .x6) (s6.getReg .x7) = decide (start + 1 < endIdx) := by
      rw [hx6_6, hx7_6]; exact ptr_ult_iff (start + 1) endIdx (by omega) (by omega)
    have hst7 : K1Steps s0 s7 :=
      k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans
        (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) (k1Steps_one hs6)) (k1Steps_one hs7)
    have hcost7 : s7.cost = s0.cost + {{ alu := 5, mem := 1, branch := 1, mulDiv := 0 }} := by
      rw [hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
    have hpres7 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x28 → s7.getReg r = s0.getReg r := by
      intro r ⟨hn5, hn6, hn24, hn25, hn28⟩
      exact (hr7 r).trans ((reg_ne hr6 r hn6).trans ((reg_ne hr5 r hn24).trans ((reg_ne hr4 r hn28).trans
        ((reg_ne hr3 r hn5).trans ((reg_ne hr2 r hn25).trans (reg_ne hr1 r hn5))))))
    have hx28_7 : s7.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[start]'hlt = (packed &&& BitVec.signExtend 64 mask) := by
      rw [hr7 .x28, reg_ne hr6 .x28 (by decide), reg_ne hr5 .x28 (by decide), hx28_4, or_eq_zero_iff, xor_eq_zero_iff]
    cases rem' with
    | zero =>
      have hfalse : decide (start + 1 < endIdx) = false := decide_eq_false (by omega)
      rw [hult, hfalse] at hp7; simp only [Bool.false_eq_true, ↓reduceIte] at hp7
      rw [hp6, code_pc_add4 (pcLoop + 6) (by omega)] at hp7
      have hendeq : start + 1 = endIdx := by omega
      refine ⟨s7, hst7,
        ⟨hp7, hcd7, hm7, (hpres7 .x1 (by decide)).trans hx1_0,
         (hpres7 .x10 (by decide)).trans hx10_0, (hpres7 .x11 (by decide)).trans hx11_0⟩,
        hcost7, by rw [hr7 .x6, hx6_6, hendeq], hpres7, ?_⟩
      rw [hx28_7]
      constructor
      · rintro ⟨h28, h0⟩; refine ⟨h28, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0; simpa [BitVec.ushiftRight] using h0
      · rintro ⟨h28, hall⟩; refine ⟨h28, ?_⟩
        simpa [BitVec.ushiftRight] using hall 0 (by omega)
    | succ rem'' =>
      have htrue : decide (start + 1 < endIdx) = true := decide_eq_true (by omega)
      rw [hult, htrue] at hp7; simp only [↓reduceIte, hback] at hp7
      have ha7 : K1At payload s7 pcLoop :=
        ⟨hp7, hcd7, hm7, (hpres7 .x1 (by decide)).trans hx1_0,
         (hpres7 .x10 (by decide)).trans hx10_0, (hpres7 .x11 (by decide)).trans hx11_0⟩
      obtain ⟨s', hst', ha', hco', hx6', hpres', hacc'⟩ :=
        ih (start + 1) (BitVec.ushiftRight packed width) s7 (by omega) (by omega) ha7
          ((hr7 .x6).trans hx6_6) ((hr7 .x7).trans hx7_6)
          ((hr7 .x24).trans ((reg_ne hr6 .x24 (by decide)).trans hx24_5))
      refine ⟨s', k1Steps_trans hst7 hst', ha', ?_, hx6',
        fun r hr => (hpres' r hr).trans (hpres7 r hr), ?_⟩
      · rw [hco', hcost7, CostVec.add_assoc]
        congr 1; rw [costVec_add_mk, CostVec.mk.injEq]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hacc', hx28_7]
        constructor
        · rintro ⟨⟨h28, h0⟩, hrest⟩
          refine ⟨h28, fun i hi => ?_⟩
          cases i with
          | zero => simpa [BitVec.ushiftRight] using h0
          | succ i' =>
            have hstep := hrest i' (by omega)
            rw [ushiftRight_add] at hstep
            have heq1 : start + (i' + 1) = start + 1 + i' := by omega
            have heq2 : width * (i' + 1) = width + width * i' := by rw [Nat.mul_succ, Nat.add_comm]
            simpa [heq1, heq2] using hstep
        · rintro ⟨h28, hall⟩
          refine ⟨⟨h28, by simpa [BitVec.ushiftRight] using hall 0 (by omega)⟩, fun i hi => ?_⟩
          have hstep := hall (i + 1) (by omega)
          rw [ushiftRight_add]
          have heq1 : start + (i + 1) = start + 1 + i := by omega
          have heq2 : width * (i + 1) = width + width * i := by rw [Nat.mul_succ, Nat.add_comm]
          simpa [heq1, heq2] using hstep

private theorem exec_packed_loop (payload : List Word) (pcLoop start count width : Nat)
    (mask : BitVec 12) (packed : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 pcLoop)
    (hx6 : s0.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * start))
    (hx7 : s0.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (start + count)))
    (hx24 : s0.getReg .x24 = packed)
    (hcnt : 1 ≤ count) (hend : start + count ≤ payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hpc : pcLoop < 1012) (hw : width < 64)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pcLoop)) = some (encode (.LD .x5 .x6 0#12)))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 1))) = some (encode (.ANDI .x25 .x24 mask)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 2))) = some (encode (.XOR .x5 .x5 .x25)))
    (h4 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 3))) = some (encode (.OR .x28 .x28 .x5)))
    (h5 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 4))) = some (encode (.SRLI .x24 .x24 (BitVec.ofNat 6 width))))
    (h6 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 5))) = some (encode (.ADDI .x6 .x6 8#12)))
    (h7 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pcLoop + 6))) = some (encode (.BLTU .x6 .x7 (BitVec.ofNat 13 (8192 - 24))))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pcLoop + 7) ∧
      s'.cost = s0.cost + {{ alu := 5 * count, mem := count, branch := count, mulDiv := 0 }} ∧
      s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (start + count)) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔
        s0.getReg .x28 = 0#64 ∧
        ∀ i (hi : i < count),
          payload[start + i]'(by omega) = ((packed >>> (width * i)) &&& BitVec.signExtend 64 mask)) :=
  exec_packed_loop_aux payload pcLoop (start + count) width mask hmax hend hpc hw h1 h2 h3 h4 h5 h6 h7
    count start packed s0 hcnt rfl ha0 hx6 hx7 hx24

private theorem k1_lift_load67 {{pStart pEnd nAlu : Nat}} {{val : Word}}
    (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 pStart)
    (h : ∃ s', stepN nAlu s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pEnd) ∧
      s'.code = K1Code ∧ s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x6 = val ∧
      (∀ r, r ≠ .x6 ∧ r ≠ .x7 → s'.getReg r = s0.getReg r)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' pEnd ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x6 = val ∧
      (∀ r, r ≠ .x6 ∧ r ≠ .x7 → s'.getReg r = s0.getReg r) := by
  rcases h with ⟨s', hr, hp, hcd, hm, hco, hx6, hreg⟩
  obtain ⟨_, _, hm0, hx1, hx10, hx11⟩ := ha0
  exact ⟨s', ⟨nAlu, hr⟩,
    ⟨hp, hcd, hm.trans hm0, (hreg .x1 (by decide)).trans hx1,
     (hreg .x10 (by decide)).trans hx10, (hreg .x11 (by decide)).trans hx11⟩,
    hco, hx6, hreg⟩

private theorem k1_lift_load6 {{pStart pEnd nAlu : Nat}} {{val : Word}}
    (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 pStart)
    (h : ∃ s', stepN nAlu s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pEnd) ∧
      s'.code = K1Code ∧ s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x6 = val ∧
      (∀ r, r ≠ .x6 → s'.getReg r = s0.getReg r)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' pEnd ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x6 = val ∧
      (∀ r, r ≠ .x6 ∧ r ≠ .x7 → s'.getReg r = s0.getReg r) := by
  rcases h with ⟨s', hr, hp, hcd, hm, hco, hx6, hreg⟩
  obtain ⟨_, _, hm0, hx1, hx10, hx11⟩ := ha0
  exact ⟨s', ⟨nAlu, hr⟩,
    ⟨hp, hcd, hm.trans hm0, (hreg .x1 (by decide)).trans hx1,
     (hreg .x10 (by decide)).trans hx10, (hreg .x11 (by decide)).trans hx11⟩,
    hco, hx6, fun r hr => hreg r hr.1⟩

private theorem k1_lift_load2425 {{pStart pEnd nAlu : Nat}} {{val : Word}}
    (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 pStart)
    (h : ∃ s', stepN nAlu s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pEnd) ∧
      s'.code = K1Code ∧ s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x24 = val ∧
      (∀ r, r ≠ .x24 ∧ r ≠ .x25 → s'.getReg r = s0.getReg r)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' pEnd ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x24 = val ∧
      (∀ r, r ≠ .x24 ∧ r ≠ .x25 → s'.getReg r = s0.getReg r) := by
  rcases h with ⟨s', hr, hp, hcd, hm, hco, hx24, hreg⟩
  obtain ⟨_, _, hm0, hx1, hx10, hx11⟩ := ha0
  exact ⟨s', ⟨nAlu, hr⟩,
    ⟨hp, hcd, hm.trans hm0, (hreg .x1 (by decide)).trans hx1,
     (hreg .x10 (by decide)).trans hx10, (hreg .x11 (by decide)).trans hx11⟩,
    hco, hx24, hreg⟩

private theorem k1_lift_load24 {{pStart pEnd nAlu : Nat}} {{val : Word}}
    (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 pStart)
    (h : ∃ s', stepN nAlu s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pEnd) ∧
      s'.code = K1Code ∧ s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x24 = val ∧
      (∀ r, r ≠ .x24 → s'.getReg r = s0.getReg r)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' pEnd ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x24 = val ∧
      (∀ r, r ≠ .x24 ∧ r ≠ .x25 → s'.getReg r = s0.getReg r) := by
  rcases h with ⟨s', hr, hp, hcd, hm, hco, hx24, hreg⟩
  obtain ⟨_, _, hm0, hx1, hx10, hx11⟩ := ha0
  exact ⟨s', ⟨nAlu, hr⟩,
    ⟨hp, hcd, hm.trans hm0, (hreg .x1 (by decide)).trans hx1,
     (hreg .x10 (by decide)).trans hx10, (hreg .x11 (by decide)).trans hx11⟩,
    hco, hx24, fun r hr => hreg r hr.1⟩

/-! ### General 4-Axis CostBound Dominance & Cert Digest Verification -/

private def certDigestStep (h w : Word) : Word :=
  ((h ^^^ w) * 1315#64) + 17#64

private def certDigestList : List Word → Word → Word
  | [], h => h
  | w :: ws, h => certDigestList ws (certDigestStep h w)

private def certDigestPrefix (payload : List Word) (n : Nat) : Word :=
  certDigestList (payload.take n) CERT_SEED_W

private theorem budget_general_within (sLin sLog sQuad sConst : Nat) (b : BudgetExpr)
    (hden : 1 ≤ b.linDen) (hlin : sLin * b.linDen ≤ b.linNum)
    (hlog : sLog ≤ b.logMul) (hquad : sQuad ≤ b.quadMul) (hcon : sConst ≤ b.constVal) (n : Nat) :
    sLin * n + sLog * natLog2 n + sQuad * n * n + sConst ≤ b.eval n := by
  unfold BudgetExpr.eval ceilDiv
  have hne : (b.linDen == 0) = false := by cases h : b.linDen <;> simp_all
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < b.linDen := by omega
  have h1 : sLin * n ≤ (b.linNum * n + b.linDen - 1) / b.linDen := by
    rw [Nat.le_div_iff_mul_le hpos]
    have h2 : sLin * n * b.linDen = (sLin * b.linDen) * n := by rw [Nat.mul_right_comm]
    rw [h2]
    have h3 : (sLin * b.linDen) * n ≤ b.linNum * n := Nat.mul_le_mul_right n hlin
    omega
  have h2 : sLog * natLog2 n ≤ b.logMul * natLog2 n := Nat.mul_le_mul_right _ hlog
  have h3 : sQuad * n * n ≤ b.quadMul * n * n :=
    Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hquad)
  omega

private theorem rvDivu64_ceilDiv (num den : Word)
    (hden1 : 1 ≤ den.toNat) (hdenHi : den.toNat < 65536) (hnumHi : num.toNat < 2 ^ 32) :
    rvDivu64 ((num + den) + BitVec.signExtend 64 4095#12) den =
      BitVec.ofNat 64 (ceilDiv num.toNat den.toNat) := by
  unfold rvDivu64 ceilDiv
  have hne : (den == 0#64) = false := by
    apply beq_false_of_ne; intro h; subst h; simp at hden1
  have hneNat : (den.toNat == 0) = false := by
    cases h : den.toNat with
    | zero => omega
    | succ _ => rfl
  simp only [hne, hneNat, Bool.false_eq_true, ↓reduceIte]
  have hsum : ((num + den) + BitVec.signExtend 64 4095#12).toNat = num.toNat + den.toNat - 1 := by
    have hse : (BitVec.signExtend 64 4095#12).toNat = 2 ^ 64 - 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_add, hse, Nat.mod_eq_of_lt (show num.toNat + den.toNat < 2 ^ 64 by omega)]
    have heq : num.toNat + den.toNat + (2 ^ 64 - 1) = 2 ^ 64 + (num.toNat + den.toNat - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsum]

private theorem ceilDiv_le_num (a b : Nat) (hb : 1 ≤ b) : ceilDiv a b ≤ a := by
  unfold ceilDiv
  have hne : (b == 0) = false := by cases h : b <;> simp_all
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < b := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  have h1 : a ≤ b * a := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right a hpos
  omega

private def AxisFromWords (w0 w1 w2 w3 w4 : Word) : AxisBound :=
  {{ linNum := w0.toNat, linDen := w1.toNat, logMul := w2.toNat, quadMul := w3.toNat, constVal := w4.toNat }}

private def BudgetFromWords (w0 w1 w2 w3 w4 : Word) : BudgetExpr :=
  {{ linNum := w0.toNat, linDen := w1.toNat, logMul := w2.toNat, quadMul := w3.toNat, constVal := w4.toNat }}

private def AxisCheckOK (actLin actLog actConst : Nat) (ax : AxisBound) : Prop :=
  1 ≤ ax.linDen ∧ ax.linDen < 65536 ∧
  ax.linNum < 2 ^ 32 ∧ ax.logMul < 2 ^ 32 ∧ ax.quadMul < 2 ^ 32 ∧ ax.constVal < 2 ^ 32 ∧
  actLin * ax.linDen ≤ ax.linNum ∧ actLog ≤ ax.logMul ∧ actConst ≤ ax.constVal

private def CommonTailCond (payload : List Word) (specLen prefixLen : Nat)
    (al0 lg0 c0 al1 lg1 c1 al2 lg2 c2 al3 lg3 c3 : Nat) (expTag : Word)
    (hlen : payload.length = prefixLen + 3) (hspec : 5 ≤ specLen) (hcb : specLen + 20 ≤ prefixLen) : Prop :=
  let ax0 := AxisFromWords (payload[specLen]'(by omega)) (payload[specLen+1]'(by omega))
               (payload[specLen+2]'(by omega)) (payload[specLen+3]'(by omega)) (payload[specLen+4]'(by omega))
  let ax1 := AxisFromWords (payload[specLen+5]'(by omega)) (payload[specLen+6]'(by omega))
               (payload[specLen+7]'(by omega)) (payload[specLen+8]'(by omega)) (payload[specLen+9]'(by omega))
  let ax2 := AxisFromWords (payload[specLen+10]'(by omega)) (payload[specLen+11]'(by omega))
               (payload[specLen+12]'(by omega)) (payload[specLen+13]'(by omega)) (payload[specLen+14]'(by omega))
  let ax3 := AxisFromWords (payload[specLen+15]'(by omega)) (payload[specLen+16]'(by omega))
               (payload[specLen+17]'(by omega)) (payload[specLen+18]'(by omega)) (payload[specLen+19]'(by omega))
  let bud := BudgetFromWords (payload[specLen-5]'(by omega)) (payload[specLen-4]'(by omega))
               (payload[specLen-3]'(by omega)) (payload[specLen-2]'(by omega)) (payload[specLen-1]'(by omega))
  let sumLin := ceilDiv ax0.linNum ax0.linDen + ceilDiv ax1.linNum ax1.linDen +
                ceilDiv ax2.linNum ax2.linDen + ceilDiv ax3.linNum ax3.linDen
  let sumLog := ax0.logMul + ax1.logMul + ax2.logMul + ax3.logMul
  let sumQuad := ax0.quadMul + ax1.quadMul + ax2.quadMul + ax3.quadMul
  let sumConst := ax0.constVal + ax1.constVal + ax2.constVal + ax3.constVal
  AxisCheckOK al0 lg0 c0 ax0 ∧ AxisCheckOK al1 lg1 c1 ax1 ∧
  AxisCheckOK al2 lg2 c2 ax2 ∧ AxisCheckOK al3 lg3 c3 ax3 ∧
  1 ≤ bud.linDen ∧ bud.linDen < 65536 ∧
  sumLin * bud.linDen ≤ bud.linNum ∧ sumLog ≤ bud.logMul ∧
  sumQuad ≤ bud.quadMul ∧ sumConst ≤ bud.constVal ∧
  payload[prefixLen]'(by omega) = CERT_MAGIC_W ∧
  payload[prefixLen + 1]'(by omega) = expTag ∧
  payload[prefixLen + 2]'(by omega) = certDigestPrefix payload prefixLen

private theorem decodeAxisBound_of_getElem (payload : List Word) (off off' : Nat)
    (hoff : off + 5 = off') (h : off' ≤ payload.length)
    (hden : 1 ≤ (payload[off + 1]'(by omega)).toNat) :
    decodeAxisBoundWirePrefix (payload.drop off) =
      some (AxisFromWords (payload[off]'(by omega)) (payload[off+1]'(by omega))
              (payload[off+2]'(by omega)) (payload[off+3]'(by omega)) (payload[off+4]'(by omega)),
            payload.drop off') := by
  subst hoff
  have hd : payload.drop off =
      payload[off]'(by omega) :: payload[off+1]'(by omega) :: payload[off+2]'(by omega) ::
      payload[off+3]'(by omega) :: payload[off+4]'(by omega) :: payload.drop (off + 5) := by
    repeat (rw [List.drop_eq_getElem_cons (by omega)])
  rw [hd]; unfold decodeAxisBoundWirePrefix AxisFromWords; dsimp only
  rw [ite_eq_left_iff.mpr (fun hn => absurd hden hn)]

private theorem decodeCostBound_of_commonTail (payload : List Word) (specLen prefixLen : Nat)
    (al0 lg0 c0 al1 lg1 c1 al2 lg2 c2 al3 lg3 c3 : Nat) (expTag : Word)
    (hlen : payload.length = prefixLen + 3) (hspec : 5 ≤ specLen) (hcb : specLen + 20 ≤ prefixLen)
    (hcond : CommonTailCond payload specLen prefixLen al0 lg0 c0 al1 lg1 c1 al2 lg2 c2 al3 lg3 c3 expTag hlen hspec hcb) :
    let ax0 := AxisFromWords (payload[specLen]'(by omega)) (payload[specLen+1]'(by omega))
                 (payload[specLen+2]'(by omega)) (payload[specLen+3]'(by omega)) (payload[specLen+4]'(by omega))
    let ax1 := AxisFromWords (payload[specLen+5]'(by omega)) (payload[specLen+6]'(by omega))
                 (payload[specLen+7]'(by omega)) (payload[specLen+8]'(by omega)) (payload[specLen+9]'(by omega))
    let ax2 := AxisFromWords (payload[specLen+10]'(by omega)) (payload[specLen+11]'(by omega))
                 (payload[specLen+12]'(by omega)) (payload[specLen+13]'(by omega)) (payload[specLen+14]'(by omega))
    let ax3 := AxisFromWords (payload[specLen+15]'(by omega)) (payload[specLen+16]'(by omega))
                 (payload[specLen+17]'(by omega)) (payload[specLen+18]'(by omega)) (payload[specLen+19]'(by omega))
    let cb : CostBound := {{ alu := ax0, mem := ax1, branch := ax2, mulDiv := ax3 }}
    let bud := BudgetFromWords (payload[specLen-5]'(by omega)) (payload[specLen-4]'(by omega))
                 (payload[specLen-3]'(by omega)) (payload[specLen-2]'(by omega)) (payload[specLen-1]'(by omega))
    decodeCostBoundWirePrefix (payload.drop specLen) = some (cb, payload.drop (specLen + 20)) ∧
    cb.valid ∧
    (1 ≤ c0 → bud.valid) ∧
    (∀ n, (CostBound.eval
      {{ alu := {{ linNum := al0, linDen := 1, logMul := lg0, quadMul := 0, constVal := c0 }},
        mem := {{ linNum := al1, linDen := 1, logMul := lg1, quadMul := 0, constVal := c1 }},
        branch := {{ linNum := al2, linDen := 1, logMul := lg2, quadMul := 0, constVal := c2 }},
        mulDiv := {{ linNum := al3, linDen := 1, logMul := lg3, quadMul := 0, constVal := c3 }} }} n).le (cb.eval n)) ∧
    (∀ n, cb.totalSteps n ≤ bud.eval n) ∧
    payload[prefixLen]'(by omega) = CERT_MAGIC_W := by
  dsimp only [CommonTailCond] at hcond
  obtain ⟨ha0, ha1, ha2, ha3, hbden, _, hblin, hblog, hbquad, hbcon, hmag, _, _⟩ := hcond
  refine ⟨?_, ⟨ha0.1, ha1.1, ha2.1, ha3.1⟩, fun hc0 => ⟨hbden, by have := ha0.2.2.2.2.2.2.2.2; omega⟩, ?_, ?_, hmag⟩
  · unfold decodeCostBoundWirePrefix
    have hd0 := decodeAxisBound_of_getElem payload specLen (specLen + 5) (by omega) (by omega) ha0.1
    have hd1 := decodeAxisBound_of_getElem payload (specLen + 5) (specLen + 10) (by omega) (by omega) ha1.1
    have hd2 := decodeAxisBound_of_getElem payload (specLen + 10) (specLen + 15) (by omega) (by omega) ha2.1
    have hd3 := decodeAxisBound_of_getElem payload (specLen + 15) (specLen + 20) (by omega) (by omega) ha3.1
    rw [hd0]; dsimp only
    rw [hd1]; dsimp only
    rw [hd2]; dsimp only
    rw [hd3]
  · intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [CostBound.eval, AxisBound.eval, ceilDiv_one, Nat.zero_mul, Nat.add_zero]
      exact axis_eval_ge_lin_log_const al0 lg0 c0 _ ha0.1 ha0.2.2.2.2.2.2.1 ha0.2.2.2.2.2.2.2.1 ha0.2.2.2.2.2.2.2.2 n
    · simp only [CostBound.eval, AxisBound.eval, ceilDiv_one, Nat.zero_mul, Nat.add_zero]
      exact axis_eval_ge_lin_log_const al1 lg1 c1 _ ha1.1 ha1.2.2.2.2.2.2.1 ha1.2.2.2.2.2.2.2.1 ha1.2.2.2.2.2.2.2.2 n
    · simp only [CostBound.eval, AxisBound.eval, ceilDiv_one, Nat.zero_mul, Nat.add_zero]
      exact axis_eval_ge_lin_log_const al2 lg2 c2 _ ha2.1 ha2.2.2.2.2.2.2.1 ha2.2.2.2.2.2.2.2.1 ha2.2.2.2.2.2.2.2.2 n
    · simp only [CostBound.eval, AxisBound.eval, ceilDiv_one, Nat.zero_mul, Nat.add_zero]
      exact axis_eval_ge_lin_log_const al3 lg3 c3 _ ha3.1 ha3.2.2.2.2.2.2.1 ha3.2.2.2.2.2.2.2.1 ha3.2.2.2.2.2.2.2.2 n
  · intro n
    unfold CostBound.totalSteps CostVec.total CostBound.eval
    dsimp only
    have e0 := axis_eval_le_ceil_lin _ ha0.1 n
    have e1 := axis_eval_le_ceil_lin _ ha1.1 n
    have e2 := axis_eval_le_ceil_lin _ ha2.1 n
    have e3 := axis_eval_le_ceil_lin _ ha3.1 n
    have hg := budget_general_within _ _ _ _ _ hbden hblin hblog hbquad hbcon n
    have hmul_add : ∀ a b c d x : Nat, a * x + b * x + c * x + d * x = (a + b + c + d) * x := by
      intro a b c d x; simp only [Nat.add_mul]
    have hquad_add : ∀ a b c d x : Nat, a * x * x + b * x * x + c * x * x + d * x * x = (a + b + c + d) * x * x := by
      intro a b c d x; simp only [Nat.add_mul]
    have hl := hmul_add (ceilDiv (payload[specLen]'(by omega)).toNat (payload[specLen+1]'(by omega)).toNat)
      (ceilDiv (payload[specLen+5]'(by omega)).toNat (payload[specLen+6]'(by omega)).toNat)
      (ceilDiv (payload[specLen+10]'(by omega)).toNat (payload[specLen+11]'(by omega)).toNat)
      (ceilDiv (payload[specLen+15]'(by omega)).toNat (payload[specLen+16]'(by omega)).toNat) n
    have hg2 := hmul_add (payload[specLen+2]'(by omega)).toNat (payload[specLen+7]'(by omega)).toNat
      (payload[specLen+12]'(by omega)).toNat (payload[specLen+17]'(by omega)).toNat (natLog2 n)
    have hq2 := hquad_add (payload[specLen+3]'(by omega)).toNat (payload[specLen+8]'(by omega)).toNat
      (payload[specLen+13]'(by omega)).toNat (payload[specLen+18]'(by omega)).toNat n
    dsimp only [AxisFromWords, BudgetFromWords] at e0 e1 e2 e3 hg ⊢
    omega

{cert_magic_lemma}

private theorem exec_cert_loop_aux (payload : List Word) (prefixLen : Nat)
    (hlen : payload.length = prefixLen + 3) (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    ∀ (rem k : Nat) (hval : Word) (s0 : MachineState),
      1 ≤ rem → k + rem = prefixLen →
      K1At payload s0 {pc_cloop} →
      s0.getReg .x5 = hval →
      s0.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s0.getReg .x7 = 1315#64 →
      s0.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * prefixLen) →
      ∃ s', K1Steps s0 s' ∧ K1At payload s' {pc_dcmp} ∧
        s'.cost = s0.cost + {{ alu := 3 * rem, mem := rem, branch := rem, mulDiv := rem }} ∧
        s'.getReg .x5 = certDigestList ((payload.drop k).take rem) hval ∧
        (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x29 → s'.getReg r = s0.getReg r) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 _; omega
  | succ rem' ih =>
    intro k hval s0 _ hsum ha0 hx5 hx6 hx7 hx20
    obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
    have hk : k < payload.length := by omega
    have haddr : s0.getReg .x6 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * k) := by
      rw [hx6, add_zero_imm]
    obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
      (step_LD s0 .x29 .x6 0#12 (by rw [hcd0, hp0]; exact hc{pc_cloop}) (by rw [haddr]; exact inBase_valid_dword k (by omega)))
    rw [hp0, code_pc_add4 {pc_cloop} (by decide)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
    have hx29_1 : s1.getReg .x29 = payload[k]'hk := by
      rw [reg_eq hr1, hm0, haddr]; exact readDword_initPureMem payload k hk hmax
    obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
      (step_XOR s1 .x5 .x5 .x29 (by rw [hcd1, hp1]; exact hc{pc_cloop + 1}))
    rw [hp1, code_pc_add4 {pc_cloop + 1} (by decide)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
    have hx5_2 : s2.getReg .x5 = hval ^^^ payload[k]'hk := by
      rw [reg_eq hr2, (reg_ne hr1 .x5 (by decide)).trans hx5, hx29_1]
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide)
      (step_MUL s2 .x5 .x5 .x7 (by rw [hcd2, hp2]; exact hc{pc_cloop + 2}))
    rw [hp2, code_pc_add4 {pc_cloop + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hx5_3 : s3.getReg .x5 = (hval ^^^ payload[k]'hk) * 1315#64 := by
      rw [reg_eq hr3, hx5_2, ((reg_ne hr2 .x7 (by decide)).trans (reg_ne hr1 .x7 (by decide))).trans hx7]
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide)
      (step_ADDI s3 .x5 .x5 17#12 (by rw [hcd3, hp3]; exact hc{pc_cloop + 3}))
    rw [hp3, code_pc_add4 {pc_cloop + 3} (by decide)] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
    have hx5_4 : s4.getReg .x5 = certDigestStep hval (payload[k]'hk) := by
      rw [reg_eq hr4, hx5_3]; rfl
    obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide)
      (step_ADDI s4 .x6 .x6 8#12 (by rw [hcd4, hp4]; exact hc{pc_cloop + 4}))
    rw [hp4, code_pc_add4 {pc_cloop + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
    have hx6_5 : s5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [reg_eq hr5,
          (((reg_ne hr4 .x6 (by decide)).trans (reg_ne hr3 .x6 (by decide))).trans (reg_ne hr2 .x6 (by decide))).trans (reg_ne hr1 .x6 (by decide)),
          hx6]
      exact ptr_add8 k (by omega)
    have hx20_5 : s5.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * prefixLen) :=
      ((((reg_ne hr5 .x20 (by decide)).trans (reg_ne hr4 .x20 (by decide))).trans (reg_ne hr3 .x20 (by decide))).trans (reg_ne hr2 .x20 (by decide))).trans ((reg_ne hr1 .x20 (by decide)).trans hx20)
    have hback : s5.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) =
        CODE_BASE + BitVec.ofNat 64 (4 * {pc_cloop}) := by
      rw [hp5]; rfl
    obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_pc
      (step_BLTU s5 .x6 .x20 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd5, hp5]; exact hc{pc_cloop + 5})
        (by decide) (fun _ => by rw [hback]; exact isAlignedPC_code {pc_cloop} (by decide)))
    rw [hcd5] at hcd6; rw [hm5] at hm6
    have hult : BitVec.ult (s5.getReg .x6) (s5.getReg .x20) = decide (k + 1 < prefixLen) := by
      rw [hx6_5, hx20_5]; exact ptr_ult_iff (k + 1) prefixLen (by omega) (by omega)
    have hst6 : K1Steps s0 s6 :=
      k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans
        (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) (k1Steps_one hs6)
    have hco6t : s6.cost = s0.cost + {{ alu := 3, mem := 1, branch := 1, mulDiv := 1 }} := by
      rw [hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
    have hpres6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x29 → s6.getReg r = s0.getReg r := by
      intro r ⟨hn5, hn6, hn29⟩
      exact (hr6 r).trans ((reg_ne hr5 r hn6).trans ((reg_ne hr4 r hn5).trans ((reg_ne hr3 r hn5).trans
        ((reg_ne hr2 r hn5).trans (reg_ne hr1 r hn29)))))
    have hdrop : (payload.drop k).take (rem' + 1) = payload[k]'hk :: (payload.drop (k + 1)).take rem' := by
      rw [List.drop_eq_getElem_cons hk, List.take_succ_cons]
    cases rem' with
    | zero =>
      have hfalse : decide (k + 1 < prefixLen) = false := decide_eq_false (by omega)
      rw [hult, hfalse] at hp6; simp only [Bool.false_eq_true, ↓reduceIte] at hp6
      rw [hp5, code_pc_add4 {pc_cloop + 5} (by decide)] at hp6
      refine ⟨s6, hst6,
        ⟨hp6, hcd6, hm6, (hpres6 .x1 (by decide)).trans hx1_0,
         (hpres6 .x10 (by decide)).trans hx10_0, (hpres6 .x11 (by decide)).trans hx11_0⟩,
        hco6t, ?_, hpres6⟩
      rw [hdrop]; simp only [List.take_zero, certDigestList]
      exact (hr6 .x5).trans ((reg_ne hr5 .x5 (by decide)).trans hx5_4)
    | succ rem'' =>
      have htrue : decide (k + 1 < prefixLen) = true := decide_eq_true (by omega)
      rw [hult, htrue] at hp6; simp only [↓reduceIte, hback] at hp6
      have ha6 : K1At payload s6 {pc_cloop} :=
        ⟨hp6, hcd6, hm6, (hpres6 .x1 (by decide)).trans hx1_0,
         (hpres6 .x10 (by decide)).trans hx10_0, (hpres6 .x11 (by decide)).trans hx11_0⟩
      obtain ⟨s', hst', ha', hco', hx5', hpres'⟩ :=
        ih (k + 1) (certDigestStep hval (payload[k]'hk)) s6 (by omega) (by omega) ha6
          ((hr6 .x5).trans ((reg_ne hr5 .x5 (by decide)).trans hx5_4))
          ((hr6 .x6).trans hx6_5) ((hpres6 .x7 (by decide)).trans hx7) ((hr6 .x20).trans hx20_5)
      refine ⟨s', k1Steps_trans hst6 hst', ha', ?_, ?_, fun r hr => (hpres' r hr).trans (hpres6 r hr)⟩
      · rw [hco', hco6t, CostVec.add_assoc]; congr 1
        rw [costVec_add_mk, CostVec.mk.injEq]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hdrop]; exact hx5'

private theorem exec_one_axis (payload : List Word) (specLen j : Nat)
    (actLin actLog actConst : Nat) (w15 actRem : Word)
    (sLin sLog sQuad sConst : Nat) (s0 : MachineState)
    (hj : j < 4) (hcb : specLen + 20 ≤ payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hal : actLin < 16) (hlg : actLog < 16) (hco : actConst < 16)
    (hsLin : sLin ≤ j * 2 ^ 32) (hsLog : sLog ≤ j * 2 ^ 32)
    (hsQuad : sQuad ≤ j * 2 ^ 32) (hsConst : sConst ≤ j * 2 ^ 32)
    (h15_0 : (w15 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 actLin)
    (h15_1 : (BitVec.ushiftRight w15 4 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 actLog)
    (h15_2 : (BitVec.ushiftRight w15 8 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 actConst)
    (h15_next : BitVec.ushiftRight w15 12 = actRem)
    (ha0 : K1At payload s0 {pc_ax})
    (hx15 : s0.getReg .x15 = w15)
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 sLin)
    (hx17 : s0.getReg .x17 = BitVec.ofNat 64 sLog)
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 sQuad)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 sConst)
    (hx20 : s0.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 5 * j)))
    (hx21 : s0.getReg .x21 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 20)))
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 (2 ^ 32))
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 65536)
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hcont : ∀ s',
      K1At payload s' (if j + 1 < 4 then {pc_ax} else {pc_bud}) →
      AxisCheckOK actLin actLog actConst
        (AxisFromWords (payload[specLen + 5 * j]'(by omega)) (payload[specLen + 5 * j + 1]'(by omega))
          (payload[specLen + 5 * j + 2]'(by omega)) (payload[specLen + 5 * j + 3]'(by omega)) (payload[specLen + 5 * j + 4]'(by omega))) →
      s'.getReg .x15 = actRem →
      s'.getReg .x16 = BitVec.ofNat 64 (sLin + ceilDiv (payload[specLen + 5 * j]'(by omega)).toNat (payload[specLen + 5 * j + 1]'(by omega)).toNat) →
      s'.getReg .x17 = BitVec.ofNat 64 (sLog + (payload[specLen + 5 * j + 2]'(by omega)).toNat) →
      s'.getReg .x18 = BitVec.ofNat 64 (sQuad + (payload[specLen + 5 * j + 3]'(by omega)).toNat) →
      s'.getReg .x19 = BitVec.ofNat 64 (sConst + (payload[specLen + 5 * j + 4]'(by omega)).toNat) →
      s'.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 5 * (j + 1))) →
      (∀ r, r = .x12 ∨ r = .x14 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x28 → s'.getReg r = s0.getReg r) →
      K1Halts s' remCost P_acc P_exact)
    (hrej_exact : P_exact →
      AxisCheckOK actLin actLog actConst
        (AxisFromWords (payload[specLen + 5 * j]'(by omega)) (payload[specLen + 5 * j + 1]'(by omega))
          (payload[specLen + 5 * j + 2]'(by omega)) (payload[specLen + 5 * j + 3]'(by omega)) (payload[specLen + 5 * j + 4]'(by omega))))
    (hcost_ok : ({{ alu := 13, mem := 5, branch := 10, mulDiv := 2 }} + remCost).le totCost)
    (hrej_ok : ({{ alu := 14, mem := 5, branch := 11, mulDiv := 2 }} : CostVec).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  let off := specLen + 5 * j
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  -- Load 5 axis words
  have ha_0 : s0.getReg .x20 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * off) := by rw [hx20, add_zero_imm]
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x20 0#12 (by rw [hcd0, hp0]; exact hc{pc_ax}) (by rw [ha_0]; exact inBase_valid_dword off (by omega)))
  rw [hp0, code_pc_add4 {pc_ax} (by decide)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have hw0 : s1.getReg .x5 = payload[off]'(by omega) := by rw [reg_eq hr1, hm0, ha_0]; exact readDword_initPureMem payload off (by omega) hmax
  have ha_1 : s1.getReg .x20 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (off + 1)) := by
    rw [(reg_ne hr1 .x20 (by decide)).trans hx20]; exact ptr_add_nat off 1 (by omega) (by decide)
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_LD s1 .x6 .x20 8#12 (by rw [hcd1, hp1]; exact hc{pc_ax + 1}) (by rw [ha_1]; exact inBase_valid_dword (off + 1) (by omega)))
  rw [hp1, code_pc_add4 {pc_ax + 1} (by decide)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  have hw1 : s2.getReg .x6 = payload[off + 1]'(by omega) := by rw [reg_eq hr2, hm1, ha_1]; exact readDword_initPureMem payload (off + 1) (by omega) hmax
  have ha_2 : s2.getReg .x20 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * (off + 2)) := by
    rw [((reg_ne hr2 .x20 (by decide)).trans (reg_ne hr1 .x20 (by decide))).trans hx20]; exact ptr_add_nat off 2 (by omega) (by decide)
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide)
    (step_LD s2 .x7 .x20 16#12 (by rw [hcd2, hp2]; exact hc{pc_ax + 2}) (by rw [ha_2]; exact inBase_valid_dword (off + 2) (by omega)))
  rw [hp2, code_pc_add4 {pc_ax + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  have hw2 : s3.getReg .x7 = payload[off + 2]'(by omega) := by rw [reg_eq hr3, hm2, ha_2]; exact readDword_initPureMem payload (off + 2) (by omega) hmax
  have ha_3 : s3.getReg .x20 + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * (off + 3)) := by
    rw [(((reg_ne hr3 .x20 (by decide)).trans (reg_ne hr2 .x20 (by decide))).trans (reg_ne hr1 .x20 (by decide))).trans hx20]; exact ptr_add_nat off 3 (by omega) (by decide)
  obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide)
    (step_LD s3 .x29 .x20 24#12 (by rw [hcd3, hp3]; exact hc{pc_ax + 3}) (by rw [ha_3]; exact inBase_valid_dword (off + 3) (by omega)))
  rw [hp3, code_pc_add4 {pc_ax + 3} (by decide)] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
  have hw3 : s4.getReg .x29 = payload[off + 3]'(by omega) := by rw [reg_eq hr4, hm3, ha_3]; exact readDword_initPureMem payload (off + 3) (by omega) hmax
  have ha_4 : s4.getReg .x20 + BitVec.signExtend 64 32#12 = IN_BASE + BitVec.ofNat 64 (8 * (off + 4)) := by
    rw [((((reg_ne hr4 .x20 (by decide)).trans (reg_ne hr3 .x20 (by decide))).trans (reg_ne hr2 .x20 (by decide))).trans (reg_ne hr1 .x20 (by decide))).trans hx20]; exact ptr_add_nat off 4 (by omega) (by decide)
  obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide)
    (step_LD s4 .x30 .x20 32#12 (by rw [hcd4, hp4]; exact hc{pc_ax + 4}) (by rw [ha_4]; exact inBase_valid_dword (off + 4) (by omega)))
  rw [hp4, code_pc_add4 {pc_ax + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
  have hw4 : s5.getReg .x30 = payload[off + 4]'(by omega) := by rw [reg_eq hr5, hm4, ha_4]; exact readDword_initPureMem payload (off + 4) (by omega) hmax
  have hst5 : K1Steps s0 s5 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)
  have hco5t : s5.cost = s0.cost + {{ alu := 0, mem := 5, branch := 0, mulDiv := 0 }} := by rw [hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
  have hpres5 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 ∧ r ≠ .x30 → s5.getReg r = s0.getReg r := by
    intro r ⟨h5, h6, h7, h29, h30⟩
    exact (reg_ne hr5 r h30).trans ((reg_ne hr4 r h29).trans ((reg_ne hr3 r h7).trans ((reg_ne hr2 r h6).trans (reg_ne hr1 r h5))))
  have hv5 : s5.getReg .x5 = payload[off]'(by omega) := (((reg_ne hr5 .x5 (by decide)).trans (reg_ne hr4 .x5 (by decide))).trans (reg_ne hr3 .x5 (by decide))).trans ((reg_ne hr2 .x5 (by decide)).trans hw0)
  have hv6 : s5.getReg .x6 = payload[off + 1]'(by omega) := ((reg_ne hr5 .x6 (by decide)).trans (reg_ne hr4 .x6 (by decide))).trans ((reg_ne hr3 .x6 (by decide)).trans hw1)
  have hv7 : s5.getReg .x7 = payload[off + 2]'(by omega) := (reg_ne hr5 .x7 (by decide)).trans ((reg_ne hr4 .x7 (by decide)).trans hw2)
  have hv29 : s5.getReg .x29 = payload[off + 3]'(by omega) := (reg_ne hr5 .x29 (by decide)).trans hw3
  have ha5 : K1At payload s5 {pc_ax + 5} :=
    ⟨hp5, hcd5, hm5, (hpres5 .x1 (by decide)).trans hx1_0, (hpres5 .x10 (by decide)).trans hx10_0, (hpres5 .x11 (by decide)).trans hx11_0⟩
  -- 6 range guards using 1-line `exec_guard_*_rej`!
  refine k1Halts_pre (c1 := {{ alu := 13, mem := 0, branch := 10, mulDiv := 2 }} + remCost) hst5 hco5t ?_
    (CostVec.le_trans (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) hcost_ok)
  apply exec_guard_beq_rej payload {pc_ax + 5} .x6 .x0 {br13(pc_ax + 5, pc_rej)} s5 ha5 (by decide) hc{pc_ax + 5} (by decide) rfl
    P_acc P_exact ({{ alu := 13, mem := 0, branch := 9, mulDiv := 2 }} + remCost) ({{ alu := 13, mem := 0, branch := 10, mulDiv := 2 }} + remCost)
    (fun h => by rw [hv6, MachineState.getReg_x0]; intro h0; have h1 := (hrej_exact h).1; dsimp only [AxisFromWords] at h1; dsimp only [off] at h0; rw [h0] at h1; exact absurd h1 (by decide))
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s6 ha6 hr6 hdenNe
  have hden1 : 1 ≤ (payload[off + 1]'(by omega)).toNat := pos_of_ne_zero (by rw [hv6, MachineState.getReg_x0] at hdenNe; exact hdenNe)
  apply exec_guard_bgeu_rej payload {pc_ax + 6} .x6 .x23 {br13(pc_ax + 6, pc_rej)} s6 ha6 (by decide) hc{pc_ax + 6} (by decide) rfl
    P_acc P_exact ({{ alu := 13, mem := 0, branch := 8, mulDiv := 2 }} + remCost) _
    (fun h => by rw [(hr6 .x6).trans hv6, (hr6 .x23).trans ((hpres5 .x23 (by decide)).trans hx23)]; exact (hrej_exact h).2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s7 ha7 hr7 hdenLtW
  have hdenLt : (payload[off + 1]'(by omega)).toNat < 65536 := by
    rw [(hr6 .x6).trans hv6, (hr6 .x23).trans ((hpres5 .x23 (by decide)).trans hx23)] at hdenLtW; exact hdenLtW
  have h22_7 : s7.getReg .x22 = BitVec.ofNat 64 (2 ^ 32) := (hr7 .x22).trans ((hr6 .x22).trans ((hpres5 .x22 (by decide)).trans hx22))
  apply exec_guard_bgeu_rej payload {pc_ax + 7} .x5 .x22 {br13(pc_ax + 7, pc_rej)} s7 ha7 (by decide) hc{pc_ax + 7} (by decide) rfl
    P_acc P_exact ({{ alu := 13, mem := 0, branch := 7, mulDiv := 2 }} + remCost) _
    (fun h => by rw [(hr7 .x5).trans ((hr6 .x5).trans hv5), h22_7]; exact (hrej_exact h).2.2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s8 ha8 hr8 hw0LtW
  have hw0Lt : (payload[off]'(by omega)).toNat < 2 ^ 32 := by rw [(hr7 .x5).trans ((hr6 .x5).trans hv5), h22_7] at hw0LtW; exact hw0LtW
  apply exec_guard_bgeu_rej payload {pc_ax + 8} .x7 .x22 {br13(pc_ax + 8, pc_rej)} s8 ha8 (by decide) hc{pc_ax + 8} (by decide) rfl
    P_acc P_exact ({{ alu := 13, mem := 0, branch := 6, mulDiv := 2 }} + remCost) _
    (fun h => by rw [(hr8 .x7).trans ((hr7 .x7).trans ((hr6 .x7).trans hv7)), (hr8 .x22).trans h22_7]; exact (hrej_exact h).2.2.2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s9 ha9 hr9 hw2LtW
  have hw2Lt : (payload[off + 2]'(by omega)).toNat < 2 ^ 32 := by rw [(hr8 .x7).trans ((hr7 .x7).trans ((hr6 .x7).trans hv7)), (hr8 .x22).trans h22_7] at hw2LtW; exact hw2LtW
  apply exec_guard_bgeu_rej payload {pc_ax + 9} .x29 .x22 {br13(pc_ax + 9, pc_rej)} s9 ha9 (by decide) hc{pc_ax + 9} (by decide) rfl
    P_acc P_exact ({{ alu := 13, mem := 0, branch := 5, mulDiv := 2 }} + remCost) _
    (fun h => by rw [(hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29).trans hv29))), (hr9 .x22).trans ((hr8 .x22).trans h22_7)]; exact (hrej_exact h).2.2.2.2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s10 ha10 hr10 hw3LtW
  have hw3Lt : (payload[off + 3]'(by omega)).toNat < 2 ^ 32 := by rw [(hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29).trans hv29))), (hr9 .x22).trans ((hr8 .x22).trans h22_7)] at hw3LtW; exact hw3LtW
  apply exec_guard_bgeu_rej payload {pc_ax + 10} .x30 .x22 {br13(pc_ax + 10, pc_rej)} s10 ha10 (by decide) hc{pc_ax + 10} (by decide) rfl
    P_acc P_exact ({{ alu := 13, mem := 0, branch := 4, mulDiv := 2 }} + remCost) _
    (fun h => by rw [(hr10 .x30).trans ((hr9 .x30).trans ((hr8 .x30).trans ((hr7 .x30).trans ((hr6 .x30).trans hw4)))), (hr10 .x22).trans ((hr9 .x22).trans ((hr8 .x22).trans h22_7))]; exact (hrej_exact h).2.2.2.2.2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s11 ha11 hr11 hw4LtW
  have hpres11 : ∀ r, s11.getReg r = s5.getReg r := fun r =>
    (hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans (hr6 r)))))
  have hw4Lt : (payload[off + 4]'(by omega)).toNat < 2 ^ 32 := by
    rw [(hr10 .x30).trans ((hr9 .x30).trans ((hr8 .x30).trans ((hr7 .x30).trans ((hr6 .x30).trans hw4)))),
        (hr10 .x22).trans ((hr9 .x22).trans ((hr8 .x22).trans h22_7))] at hw4LtW; exact hw4LtW
  -- Check actLin * linDen <= linNum
  obtain ⟨hp11, hcd11, hm11, hx1_11, hx10_11, hx11_11⟩ := ha11
  obtain ⟨s12, hs12, hp12, hcd12, hm12, hco12, hr12⟩ := mk_step_reg (by decide)
    (step_ANDI s11 .x24 .x15 15#12 (by rw [hcd11, hp11]; exact hc{pc_ax + 11}))
  rw [hp11, code_pc_add4 {pc_ax + 11} (by decide)] at hp12; rw [hcd11] at hcd12; rw [hm11] at hm12
  have hx24_12 : s12.getReg .x24 = BitVec.ofNat 64 actLin := by
    rw [reg_eq hr12, (hpres11 .x15).trans ((hpres5 .x15 (by decide)).trans hx15), h15_0]
  obtain ⟨s13, hs13, hp13, hcd13, hm13, hco13, hr13⟩ := mk_step_reg (by decide)
    (step_MUL s12 .x24 .x24 .x6 (by rw [hcd12, hp12]; exact hc{pc_ax + 12}))
  rw [hp12, code_pc_add4 {pc_ax + 12} (by decide)] at hp13; rw [hcd12] at hcd13; rw [hm12] at hm13
  have hx24_13 : (s13.getReg .x24).toNat = actLin * (payload[off + 1]'(by omega)).toNat := by
    have hmul_lt : actLin * (payload[off + 1]'(by omega)).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hal) (Nat.le_of_lt hdenLt)) (by decide)
    rw [reg_eq hr13, hx24_12, (reg_ne hr12 .x6 (by decide)).trans ((hpres11 .x6).trans hv6),
        BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show actLin < 2 ^ 64 by omega), Nat.mod_eq_of_lt hmul_lt]
  have ha13 : K1At payload s13 {pc_ax + 13} :=
    ⟨hp13, hcd13, hm13, ((reg_ne hr13 .x1 (by decide)).trans (reg_ne hr12 .x1 (by decide))).trans hx1_11,
     ((reg_ne hr13 .x10 (by decide)).trans (reg_ne hr12 .x10 (by decide))).trans hx10_11,
     ((reg_ne hr13 .x11 (by decide)).trans (reg_ne hr12 .x11 (by decide))).trans hx11_11⟩
  refine k1Halts_pre (c1 := {{ alu := 12, mem := 0, branch := 4, mulDiv := 1 }} + remCost) (k1Steps_trans (k1Steps_one hs12) (k1Steps_one hs13)) (by rw [hco13, hco12, CostVec.add_assoc]) ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
  apply exec_guard_bltu_rej payload {pc_ax + 13} .x5 .x24 {br13(pc_ax + 13, pc_rej)} s13 ha13 (by decide) hc{pc_ax + 13} (by decide) rfl
    P_acc P_exact ({{ alu := 12, mem := 0, branch := 3, mulDiv := 1 }} + remCost) ({{ alu := 12, mem := 0, branch := 4, mulDiv := 1 }} + remCost)
    (fun h => by rw [hx24_13, ((reg_ne hr13 .x5 (by decide)).trans (reg_ne hr12 .x5 (by decide))).trans ((hpres11 .x5).trans hv5)]; exact (hrej_exact h).2.2.2.2.2.2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s14 ha14 hr14 hlinOKW
  have hlinOK : actLin * (payload[off + 1]'(by omega)).toNat ≤ (payload[off]'(by omega)).toNat := by
    rw [hx24_13, ((reg_ne hr13 .x5 (by decide)).trans (reg_ne hr12 .x5 (by decide))).trans ((hpres11 .x5).trans hv5)] at hlinOKW; exact hlinOKW
  -- Check actLog <= logMul
  obtain ⟨hp14, hcd14, hm14, hx1_14, hx10_14, hx11_14⟩ := ha14
  obtain ⟨s15, hs15, hp15, hcd15, hm15, hco15, hr15⟩ := mk_step_reg (by decide)
    (step_SRLI s14 .x15 .x15 4#6 (by rw [hcd14, hp14]; exact hc{pc_ax + 14}))
  rw [hp14, code_pc_add4 {pc_ax + 14} (by decide)] at hp15; rw [hcd14] at hcd15; rw [hm14] at hm15
  have hx15_15 : s15.getReg .x15 = BitVec.ushiftRight w15 4 := by
    rw [reg_eq hr15, (hr14 .x15).trans (((reg_ne hr13 .x15 (by decide)).trans (reg_ne hr12 .x15 (by decide))).trans ((hpres11 .x15).trans ((hpres5 .x15 (by decide)).trans hx15)))]; rfl
  obtain ⟨s16, hs16, hp16, hcd16, hm16, hco16, hr16⟩ := mk_step_reg (by decide)
    (step_ANDI s15 .x24 .x15 15#12 (by rw [hcd15, hp15]; exact hc{pc_ax + 15}))
  rw [hp15, code_pc_add4 {pc_ax + 15} (by decide)] at hp16; rw [hcd15] at hcd16; rw [hm15] at hm16
  have hx24_16 : (s16.getReg .x24).toNat = actLog := by
    rw [reg_eq hr16, hx15_15, h15_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha16 : K1At payload s16 {pc_ax + 16} :=
    ⟨hp16, hcd16, hm16, ((reg_ne hr16 .x1 (by decide)).trans (reg_ne hr15 .x1 (by decide))).trans hx1_14,
     ((reg_ne hr16 .x10 (by decide)).trans (reg_ne hr15 .x10 (by decide))).trans hx10_14,
     ((reg_ne hr16 .x11 (by decide)).trans (reg_ne hr15 .x11 (by decide))).trans hx11_14⟩
  refine k1Halts_pre (c1 := {{ alu := 10, mem := 0, branch := 3, mulDiv := 1 }} + remCost) (k1Steps_trans (k1Steps_one hs15) (k1Steps_one hs16)) (by rw [hco16, hco15, CostVec.add_assoc]) ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
  have hv7_16 : s16.getReg .x7 = payload[off + 2]'(by omega) :=
    ((reg_ne hr16 .x7 (by decide)).trans (reg_ne hr15 .x7 (by decide))).trans ((hr14 .x7).trans (((reg_ne hr13 .x7 (by decide)).trans (reg_ne hr12 .x7 (by decide))).trans ((hpres11 .x7).trans hv7)))
  apply exec_guard_bltu_rej payload {pc_ax + 16} .x7 .x24 {br13(pc_ax + 16, pc_rej)} s16 ha16 (by decide) hc{pc_ax + 16} (by decide) rfl
    P_acc P_exact ({{ alu := 10, mem := 0, branch := 2, mulDiv := 1 }} + remCost) ({{ alu := 10, mem := 0, branch := 3, mulDiv := 1 }} + remCost)
    (fun h => by rw [hx24_16, hv7_16]; exact (hrej_exact h).2.2.2.2.2.2.2.1)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s17 ha17 hr17 hlogOKW
  have hlogOK : actLog ≤ (payload[off + 2]'(by omega)).toNat := by rw [hx24_16, hv7_16] at hlogOKW; exact hlogOKW
  -- Check actConst <= constVal
  obtain ⟨hp17, hcd17, hm17, hx1_17, hx10_17, hx11_17⟩ := ha17
  obtain ⟨s18, hs18, hp18, hcd18, hm18, hco18, hr18⟩ := mk_step_reg (by decide)
    (step_SRLI s17 .x15 .x15 4#6 (by rw [hcd17, hp17]; exact hc{pc_ax + 17}))
  rw [hp17, code_pc_add4 {pc_ax + 17} (by decide)] at hp18; rw [hcd17] at hcd18; rw [hm17] at hm18
  have hx15_18 : s18.getReg .x15 = BitVec.ushiftRight w15 8 := by
    rw [reg_eq hr18, (hr17 .x15).trans ((reg_ne hr16 .x15 (by decide)).trans hx15_15), show (4#6 : BitVec 6).toNat = 4 from rfl, ushiftRight_add]
  obtain ⟨s19, hs19, hp19, hcd19, hm19, hco19, hr19⟩ := mk_step_reg (by decide)
    (step_ANDI s18 .x24 .x15 15#12 (by rw [hcd18, hp18]; exact hc{pc_ax + 18}))
  rw [hp18, code_pc_add4 {pc_ax + 18} (by decide)] at hp19; rw [hcd18] at hcd19; rw [hm18] at hm19
  have hx24_19 : (s19.getReg .x24).toNat = actConst := by
    rw [reg_eq hr19, hx15_18, h15_2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha19 : K1At payload s19 {pc_ax + 19} :=
    ⟨hp19, hcd19, hm19, ((reg_ne hr19 .x1 (by decide)).trans (reg_ne hr18 .x1 (by decide))).trans hx1_17,
     ((reg_ne hr19 .x10 (by decide)).trans (reg_ne hr18 .x10 (by decide))).trans hx10_17,
     ((reg_ne hr19 .x11 (by decide)).trans (reg_ne hr18 .x11 (by decide))).trans hx11_17⟩
  refine k1Halts_pre (c1 := {{ alu := 8, mem := 0, branch := 2, mulDiv := 1 }} + remCost) (k1Steps_trans (k1Steps_one hs18) (k1Steps_one hs19)) (by rw [hco19, hco18, CostVec.add_assoc]) ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
  have hpres_mid : ∀ r, r ≠ .x15 ∧ r ≠ .x24 → s19.getReg r = s5.getReg r := fun r ⟨hn15, hn24⟩ =>
    (reg_ne hr19 r hn24).trans ((reg_ne hr18 r hn15).trans ((hr17 r).trans ((reg_ne hr16 r hn24).trans
      ((reg_ne hr15 r hn15).trans ((hr14 r).trans ((reg_ne hr13 r hn24).trans ((reg_ne hr12 r hn24).trans (hpres11 r))))))))
  apply exec_guard_bltu_rej payload {pc_ax + 19} .x30 .x24 {br13(pc_ax + 19, pc_rej)} s19 ha19 (by decide) hc{pc_ax + 19} (by decide) rfl
    P_acc P_exact ({{ alu := 8, mem := 0, branch := 1, mulDiv := 1 }} + remCost) ({{ alu := 8, mem := 0, branch := 2, mulDiv := 1 }} + remCost)
    (fun h => by rw [hx24_19, (hpres_mid .x30 (by decide)).trans hw4]; exact (hrej_exact h).2.2.2.2.2.2.2.2)
    ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s20 ha20 hr20 hconOKW
  have hconOK : actConst ≤ (payload[off + 4]'(by omega)).toNat := by rw [hx24_19, (hpres_mid .x30 (by decide)).trans hw4] at hconOKW; exact hconOKW
  -- Remaining 10 straight-line instructions (s20..s30): shift x15, compute ceilDiv, update x16..x20, BLTU
  obtain ⟨hp20, hcd20, hm20, hx1_20, hx10_20, hx11_20⟩ := ha20
  obtain ⟨s21, hs21, hp21, hcd21, hm21, hco21, hr21⟩ := mk_step_reg (by decide)
    (step_SRLI s20 .x15 .x15 4#6 (by rw [hcd20, hp20]; exact hc{pc_ax + 20}))
  rw [hp20, code_pc_add4 {pc_ax + 20} (by decide)] at hp21; rw [hcd20] at hcd21; rw [hm20] at hm21
  have hx15_21 : s21.getReg .x15 = actRem := by
    rw [reg_eq hr21, (hr20 .x15).trans ((reg_ne hr19 .x15 (by decide)).trans hx15_18), show (4#6 : BitVec 6).toNat = 4 from rfl, ushiftRight_add]; exact h15_next
  obtain ⟨s22, hs22, hp22, hcd22, hm22, hco22, hr22⟩ := mk_step_reg (by decide)
    (step_ADD s21 .x24 .x5 .x6 (by rw [hcd21, hp21]; exact hc{pc_ax + 21}))
  rw [hp21, code_pc_add4 {pc_ax + 21} (by decide)] at hp22; rw [hcd21] at hcd22; rw [hm21] at hm22
  obtain ⟨s23, hs23, hp23, hcd23, hm23, hco23, hr23⟩ := mk_step_reg (by decide)
    (step_ADDI s22 .x24 .x24 4095#12 (by rw [hcd22, hp22]; exact hc{pc_ax + 22}))
  rw [hp22, code_pc_add4 {pc_ax + 22} (by decide)] at hp23; rw [hcd22] at hcd23; rw [hm22] at hm23
  obtain ⟨s24, hs24, hp24, hcd24, hm24, hco24, hr24⟩ := mk_step_reg (by decide)
    (step_DIVU s23 .x24 .x24 .x6 (by rw [hcd23, hp23]; exact hc{pc_ax + 23}))
  rw [hp23, code_pc_add4 {pc_ax + 23} (by decide)] at hp24; rw [hcd23] at hcd24; rw [hm23] at hm24
  have h24_cd : s24.getReg .x24 = BitVec.ofNat 64 (ceilDiv (payload[off]'(by omega)).toNat (payload[off + 1]'(by omega)).toNat) := by
    rw [reg_eq hr24, reg_eq hr23, reg_eq hr22,
        (reg_ne hr23 .x6 (by decide)).trans ((reg_ne hr22 .x6 (by decide)).trans ((reg_ne hr21 .x6 (by decide)).trans ((hr20 .x6).trans ((hpres_mid .x6 (by decide)).trans hv6)))),
        (reg_ne hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hpres_mid .x5 (by decide)).trans hv5)),
        (reg_ne hr21 .x6 (by decide)).trans ((hr20 .x6).trans ((hpres_mid .x6 (by decide)).trans hv6))]
    exact rvDivu64_ceilDiv _ _ hden1 hdenLt hw0Lt
  obtain ⟨s25, hs25, hp25, hcd25, hm25, hco25, hr25⟩ := mk_step_reg (by decide)
    (step_ADD s24 .x16 .x16 .x24 (by rw [hcd24, hp24]; exact hc{pc_ax + 24}))
  rw [hp24, code_pc_add4 {pc_ax + 24} (by decide)] at hp25; rw [hcd24] at hcd25; rw [hm24] at hm25
  obtain ⟨s26, hs26, hp26, hcd26, hm26, hco26, hr26⟩ := mk_step_reg (by decide)
    (step_ADD s25 .x17 .x17 .x7 (by rw [hcd25, hp25]; exact hc{pc_ax + 25}))
  rw [hp25, code_pc_add4 {pc_ax + 25} (by decide)] at hp26; rw [hcd25] at hcd26; rw [hm25] at hm26
  obtain ⟨s27, hs27, hp27, hcd27, hm27, hco27, hr27⟩ := mk_step_reg (by decide)
    (step_ADD s26 .x18 .x18 .x29 (by rw [hcd26, hp26]; exact hc{pc_ax + 26}))
  rw [hp26, code_pc_add4 {pc_ax + 26} (by decide)] at hp27; rw [hcd26] at hcd27; rw [hm26] at hm27
  obtain ⟨s28, hs28, hp28, hcd28, hm28, hco28, hr28⟩ := mk_step_reg (by decide)
    (step_ADD s27 .x19 .x19 .x30 (by rw [hcd27, hp27]; exact hc{pc_ax + 27}))
  rw [hp27, code_pc_add4 {pc_ax + 27} (by decide)] at hp28; rw [hcd27] at hcd28; rw [hm27] at hm28
  obtain ⟨s29, hs29, hp29, hcd29, hm29, hco29, hr29⟩ := mk_step_reg (by decide)
    (step_ADDI s28 .x20 .x20 40#12 (by rw [hcd28, hp28]; exact hc{pc_ax + 28}))
  rw [hp28, code_pc_add4 {pc_ax + 28} (by decide)] at hp29; rw [hcd28] at hcd29; rw [hm28] at hm29
  have hpres_29 : ∀ r, r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x24 → s29.getReg r = s5.getReg r := by
    intro r ⟨h15, h16, h17, h18, h19, h20, h24⟩
    exact (reg_ne hr29 r h20).trans ((reg_ne hr28 r h19).trans ((reg_ne hr27 r h18).trans ((reg_ne hr26 r h17).trans
      ((reg_ne hr25 r h16).trans ((reg_ne hr24 r h24).trans ((reg_ne hr23 r h24).trans ((reg_ne hr22 r h24).trans
        ((reg_ne hr21 r h15).trans ((hr20 r).trans (hpres_mid r ⟨h15, h24⟩))))))))))
  have hx20_29 : s29.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 5 * (j + 1))) := by
    rw [reg_eq hr29,
        (reg_ne hr28 .x20 (by decide)).trans ((reg_ne hr27 .x20 (by decide)).trans ((reg_ne hr26 .x20 (by decide)).trans
          ((reg_ne hr25 .x20 (by decide)).trans ((reg_ne hr24 .x20 (by decide)).trans ((reg_ne hr23 .x20 (by decide)).trans
            ((reg_ne hr22 .x20 (by decide)).trans ((reg_ne hr21 .x20 (by decide)).trans ((hr20 .x20).trans
              ((hpres_mid .x20 (by decide)).trans ((hpres5 .x20 (by decide)).trans hx20)))))))))),
        show (40#12 : BitVec 12) = BitVec.ofNat 12 (8 * 5) from rfl]
    have hpt := ptr_add_nat (specLen + 5 * j) 5 (by omega) (by decide)
    rw [show specLen + 5 * j + 5 = specLen + 5 * (j + 1) by omega] at hpt; exact hpt
  have hx21_29 : s29.getReg .x21 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 20)) :=
    (hpres_29 .x21 (by decide)).trans ((hpres5 .x21 (by decide)).trans hx21)
  have hback : s29.pc + BitVec.signExtend 64 {br13(pc_ax + 29, pc_ax)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ax}) := by
    rw [hp29]; rfl
  obtain ⟨s30, hs30, hp30, hcd30, hm30, hco30, hr30⟩ := mk_step_pc
    (step_BLTU s29 .x20 .x21 {br13(pc_ax + 29, pc_ax)} (by rw [hcd29, hp29]; exact hc{pc_ax + 29})
      (by decide) (fun _ => by rw [hback]; exact isAlignedPC_code {pc_ax} (by decide)))
  rw [hcd29] at hcd30; rw [hm29] at hm30
  have hult : BitVec.ult (s29.getReg .x20) (s29.getReg .x21) = decide (j + 1 < 4) := by
    rw [hx20_29, hx21_29, ptr_ult_iff (specLen + 5 * (j + 1)) (specLen + 20) (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hp30' : s30.pc = CODE_BASE + BitVec.ofNat 64 (4 * (if j + 1 < 4 then {pc_ax} else {pc_bud})) := by
    rw [hult] at hp30
    by_cases hj' : j + 1 < 4
    · simp only [hj', decide_true, ↓reduceIte] at hp30 ⊢; rw [hp30, hback]
    · simp only [hj', decide_false, Bool.false_eq_true, ↓reduceIte] at hp30 ⊢; rw [hp30, hp29]; rfl
  have hst30 : K1Steps s20 s30 :=
    k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans
      (k1Steps_one hs21) (k1Steps_one hs22)) (k1Steps_one hs23)) (k1Steps_one hs24)) (k1Steps_one hs25)) (k1Steps_one hs26))
      (k1Steps_one hs27)) (k1Steps_one hs28)) (k1Steps_one hs29)) (k1Steps_one hs30)
  have hco30t : s30.cost = s20.cost + {{ alu := 8, mem := 0, branch := 1, mulDiv := 1 }} := by
    rw [hco30, hco29, hco28, hco27, hco26, hco25, hco24, hco23, hco22, hco21]; simp [CostVec.add_assoc]; rfl
  have hpres30 : ∀ r, r = .x12 ∨ r = .x14 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x28 → s30.getReg r = s0.getReg r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr30 _).trans ((hpres_29 _ (by decide)).trans (hpres5 _ (by decide)))
  have ha30 : K1At payload s30 (if j + 1 < 4 then {pc_ax} else {pc_bud}) :=
    ⟨hp30', hcd30, hm30,
     (hr30 .x1).trans ((hpres_29 .x1 (by decide)).trans ((hpres5 .x1 (by decide)).trans hx1_0)),
     (hr30 .x10).trans ((hpres_29 .x10 (by decide)).trans ((hpres5 .x10 (by decide)).trans hx10_0)),
     (hr30 .x11).trans ((hpres_29 .x11 (by decide)).trans ((hpres5 .x11 (by decide)).trans hx11_0))⟩
  have hbv_add : ∀ (a b : Nat), BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := fun a b => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  have hbv_of_w : ∀ (w : Word), w = BitVec.ofNat 64 w.toNat := fun w =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
  refine k1Halts_pre hst30 hco30t ?_ (CostVec.le_refl _)
  apply hcont s30 ha30 ⟨hden1, hdenLt, hw0Lt, hw2Lt, hw3Lt, hw4Lt, hlinOK, hlogOK, hconOK⟩
  · exact (hr30 .x15).trans ((reg_ne hr29 .x15 (by decide)).trans ((reg_ne hr28 .x15 (by decide)).trans
      ((reg_ne hr27 .x15 (by decide)).trans ((reg_ne hr26 .x15 (by decide)).trans ((reg_ne hr25 .x15 (by decide)).trans
        ((reg_ne hr24 .x15 (by decide)).trans ((reg_ne hr23 .x15 (by decide)).trans ((reg_ne hr22 .x15 (by decide)).trans hx15_21))))))))
  · rw [(hr30 .x16).trans ((reg_ne hr29 .x16 (by decide)).trans ((reg_ne hr28 .x16 (by decide)).trans
      ((reg_ne hr27 .x16 (by decide)).trans ((reg_ne hr26 .x16 (by decide)).trans (reg_eq hr25))))),
      h24_cd,
      (reg_ne hr24 .x16 (by decide)).trans ((reg_ne hr23 .x16 (by decide)).trans ((reg_ne hr22 .x16 (by decide)).trans
        ((reg_ne hr21 .x16 (by decide)).trans ((hr20 .x16).trans ((hpres_mid .x16 (by decide)).trans ((hpres5 .x16 (by decide)).trans hx16))))))]
    exact hbv_add _ _
  · rw [(hr30 .x17).trans ((reg_ne hr29 .x17 (by decide)).trans ((reg_ne hr28 .x17 (by decide)).trans
      ((reg_ne hr27 .x17 (by decide)).trans (reg_eq hr26)))),
      (reg_ne hr25 .x17 (by decide)).trans ((reg_ne hr24 .x17 (by decide)).trans ((reg_ne hr23 .x17 (by decide)).trans
        ((reg_ne hr22 .x17 (by decide)).trans ((reg_ne hr21 .x17 (by decide)).trans ((hr20 .x17).trans
          ((hpres_mid .x17 (by decide)).trans ((hpres5 .x17 (by decide)).trans hx17))))))),
      (reg_ne hr25 .x7 (by decide)).trans ((reg_ne hr24 .x7 (by decide)).trans ((reg_ne hr23 .x7 (by decide)).trans
        ((reg_ne hr22 .x7 (by decide)).trans ((reg_ne hr21 .x7 (by decide)).trans ((hr20 .x7).trans
          ((hpres_mid .x7 (by decide)).trans hv7))))))]
    exact bv_ofNat_add_word _ _
  · rw [(hr30 .x18).trans ((reg_ne hr29 .x18 (by decide)).trans ((reg_ne hr28 .x18 (by decide)).trans (reg_eq hr27))),
      (reg_ne hr26 .x18 (by decide)).trans ((reg_ne hr25 .x18 (by decide)).trans ((reg_ne hr24 .x18 (by decide)).trans
        ((reg_ne hr23 .x18 (by decide)).trans ((reg_ne hr22 .x18 (by decide)).trans ((reg_ne hr21 .x18 (by decide)).trans
          ((hr20 .x18).trans ((hpres_mid .x18 (by decide)).trans ((hpres5 .x18 (by decide)).trans hx18)))))))),
      (reg_ne hr26 .x29 (by decide)).trans ((reg_ne hr25 .x29 (by decide)).trans ((reg_ne hr24 .x29 (by decide)).trans
        ((reg_ne hr23 .x29 (by decide)).trans ((reg_ne hr22 .x29 (by decide)).trans ((reg_ne hr21 .x29 (by decide)).trans
          ((hr20 .x29).trans ((hpres_mid .x29 (by decide)).trans hv29)))))))]
    exact bv_ofNat_add_word _ _
  · rw [(hr30 .x19).trans ((reg_ne hr29 .x19 (by decide)).trans (reg_eq hr28)),
      (reg_ne hr27 .x19 (by decide)).trans ((reg_ne hr26 .x19 (by decide)).trans ((reg_ne hr25 .x19 (by decide)).trans
        ((reg_ne hr24 .x19 (by decide)).trans ((reg_ne hr23 .x19 (by decide)).trans ((reg_ne hr22 .x19 (by decide)).trans
          ((reg_ne hr21 .x19 (by decide)).trans ((hr20 .x19).trans ((hpres_mid .x19 (by decide)).trans
            ((hpres5 .x19 (by decide)).trans hx19))))))))),
      (reg_ne hr27 .x30 (by decide)).trans ((reg_ne hr26 .x30 (by decide)).trans ((reg_ne hr25 .x30 (by decide)).trans
        ((reg_ne hr24 .x30 (by decide)).trans ((reg_ne hr23 .x30 (by decide)).trans ((reg_ne hr22 .x30 (by decide)).trans
          ((reg_ne hr21 .x30 (by decide)).trans ((hr20 .x30).trans ((hpres_mid .x30 (by decide)).trans hw4))))))))]
    exact bv_ofNat_add_word _ _
  · exact (hr30 .x20).trans hx20_29
  · exact hpres30

private theorem exec_common_tail (payload : List Word) (specLen prefixLen : Nat)
    (al0 lg0 c0 al1 lg1 c1 al2 lg2 c2 al3 lg3 c3 : Nat) (actPacked expTag : Word)
    (hlen : payload.length = prefixLen + 3) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hspec : 5 ≤ specLen) (hcb : specLen + 20 ≤ prefixLen) (hpref : 1 ≤ prefixLen)
    (hbound_n : al0 < 16 ∧ lg0 < 16 ∧ c0 < 16 ∧ al1 < 16 ∧ lg1 < 16 ∧ c1 < 16 ∧
                al2 < 16 ∧ lg2 < 16 ∧ c2 < 16 ∧ al3 < 16 ∧ lg3 < 16 ∧ c3 < 16)
    (hpk0 : (actPacked &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 al0 ∧
            (BitVec.ushiftRight actPacked 4 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 lg0 ∧
            (BitVec.ushiftRight actPacked 8 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 c0)
    (hpk1 : (BitVec.ushiftRight actPacked 12 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 al1 ∧
            (BitVec.ushiftRight (BitVec.ushiftRight actPacked 12) 4 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 lg1 ∧
            (BitVec.ushiftRight (BitVec.ushiftRight actPacked 12) 8 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 c1)
    (hpk2 : (BitVec.ushiftRight actPacked 24 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 al2 ∧
            (BitVec.ushiftRight (BitVec.ushiftRight actPacked 24) 4 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 lg2 ∧
            (BitVec.ushiftRight (BitVec.ushiftRight actPacked 24) 8 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 c2)
    (hpk3 : (BitVec.ushiftRight actPacked 36 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 al3 ∧
            (BitVec.ushiftRight (BitVec.ushiftRight actPacked 36) 4 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 lg3 ∧
            (BitVec.ushiftRight (BitVec.ushiftRight actPacked 36) 8 &&& BitVec.signExtend 64 15#12) = BitVec.ofNat 64 c3)
    (s0 : MachineState) (ha0 : K1At payload s0 {pc_tail})
    (hx12 : s0.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * specLen))
    (hx14 : s0.getReg .x14 = expTag)
    (hx15 : s0.getReg .x15 = actPacked)
    (P_acc P_exact : Prop)
    (hacc_impl : s0.getReg .x28 = 0#64 →
      CommonTailCond payload specLen prefixLen al0 lg0 c0 al1 lg1 c1 al2 lg2 c2 al3 lg3 c3 expTag hlen hspec hcb → P_acc)
    (hex_impl : P_exact →
      s0.getReg .x28 = 0#64 ∧
      CommonTailCond payload specLen prefixLen al0 lg0 c0 al1 lg1 c1 al2 lg2 c2 al3 lg3 c3 expTag hlen hspec hcb) :
    K1Halts s0
      {{ alu := 74 + {cert_magic_alu} + 3 * prefixLen,
         mem := 28 + prefixLen,
         branch := 51 + prefixLen,
         mulDiv := 9 + prefixLen }} P_acc P_exact := by
  obtain ⟨hal0, hlg0, hc0, hal1, hlg1, hc1, hal2, hlg2, hc2, hal3, hlg3, hc3⟩ := hbound_n
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  -- 9 setup instructions at common_tail..axis_loop
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s0 .x16 .x0 0#12 (by rw [hcd0, hp0]; exact hc{pc_tail}))
  rw [hp0, code_pc_add4 {pc_tail} (by decide)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI s1 .x17 .x0 0#12 (by rw [hcd1, hp1]; exact hc{pc_tail + 1}))
  rw [hp1, code_pc_add4 {pc_tail + 1} (by decide)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x18 .x0 0#12 (by rw [hcd2, hp2]; exact hc{pc_tail + 2}))
  rw [hp2, code_pc_add4 {pc_tail + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide) (step_ADDI s3 .x19 .x0 0#12 (by rw [hcd3, hp3]; exact hc{pc_tail + 3}))
  rw [hp3, code_pc_add4 {pc_tail + 3} (by decide)] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
  obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI s4 .x20 .x12 0#12 (by rw [hcd4, hp4]; exact hc{pc_tail + 4}))
  rw [hp4, code_pc_add4 {pc_tail + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
  obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_reg (by decide) (step_ADDI s5 .x21 .x12 160#12 (by rw [hcd5, hp5]; exact hc{pc_tail + 5}))
  rw [hp5, code_pc_add4 {pc_tail + 5} (by decide)] at hp6; rw [hcd5] at hcd6; rw [hm5] at hm6
  obtain ⟨s7, hs7, hp7, hcd7, hm7, hco7, hr7⟩ := mk_step_reg (by decide) (step_ADDI s6 .x22 .x0 1#12 (by rw [hcd6, hp6]; exact hc{pc_tail + 6}))
  rw [hp6, code_pc_add4 {pc_tail + 6} (by decide)] at hp7; rw [hcd6] at hcd7; rw [hm6] at hm7
  obtain ⟨s8, hs8, hp8, hcd8, hm8, hco8, hr8⟩ := mk_step_reg (by decide) (step_SLLI s7 .x22 .x22 32#6 (by rw [hcd7, hp7]; exact hc{pc_tail + 7}))
  rw [hp7, code_pc_add4 {pc_tail + 7} (by decide)] at hp8; rw [hcd7] at hcd8; rw [hm7] at hm8
  obtain ⟨s9, hs9, hp9, hcd9, hm9, hco9, hr9⟩ := mk_step_reg (by decide) (step_LUI s8 .x23 16#20 (by rw [hcd8, hp8]; exact hc{pc_tail + 8}))
  rw [hp8, code_pc_add4 {pc_tail + 8} (by decide)] at hp9; rw [hcd8] at hcd9; rw [hm8] at hm9
  have hst9 : K1Steps s0 s9 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) (k1Steps_one hs6)) (k1Steps_one hs7)) (k1Steps_one hs8)) (k1Steps_one hs9)
  have hco9t : s9.cost = s0.cost + {{ alu := 9, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
  have hpres9 : ∀ r, r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 → s9.getReg r = s0.getReg r := by
    intro r ⟨h16, h17, h18, h19, h20, h21, h22, h23⟩
    exact (reg_ne hr9 r h23).trans ((reg_ne hr8 r h22).trans ((reg_ne hr7 r h22).trans ((reg_ne hr6 r h21).trans
      ((reg_ne hr5 r h20).trans ((reg_ne hr4 r h19).trans ((reg_ne hr3 r h18).trans ((reg_ne hr2 r h17).trans (reg_ne hr1 r h16))))))))
  have ha9 : K1At payload s9 {pc_ax} :=
    ⟨hp9, hcd9, hm9, (hpres9 .x1 (by decide)).trans hx1_0, (hpres9 .x10 (by decide)).trans hx10_0, (hpres9 .x11 (by decide)).trans hx11_0⟩
  have h9_16 : s9.getReg .x16 = BitVec.ofNat 64 0 := by
    rw [(reg_ne hr9 .x16 (by decide)).trans ((reg_ne hr8 .x16 (by decide)).trans ((reg_ne hr7 .x16 (by decide)).trans ((reg_ne hr6 .x16 (by decide)).trans ((reg_ne hr5 .x16 (by decide)).trans ((reg_ne hr4 .x16 (by decide)).trans ((reg_ne hr3 .x16 (by decide)).trans ((reg_ne hr2 .x16 (by decide)).trans (reg_eq hr1)))))))), MachineState.getReg_x0]; rfl
  have h9_17 : s9.getReg .x17 = BitVec.ofNat 64 0 := by
    rw [(reg_ne hr9 .x17 (by decide)).trans ((reg_ne hr8 .x17 (by decide)).trans ((reg_ne hr7 .x17 (by decide)).trans ((reg_ne hr6 .x17 (by decide)).trans ((reg_ne hr5 .x17 (by decide)).trans ((reg_ne hr4 .x17 (by decide)).trans ((reg_ne hr3 .x17 (by decide)).trans (reg_eq hr2))))))), MachineState.getReg_x0]; rfl
  have h9_18 : s9.getReg .x18 = BitVec.ofNat 64 0 := by
    rw [(reg_ne hr9 .x18 (by decide)).trans ((reg_ne hr8 .x18 (by decide)).trans ((reg_ne hr7 .x18 (by decide)).trans ((reg_ne hr6 .x18 (by decide)).trans ((reg_ne hr5 .x18 (by decide)).trans ((reg_ne hr4 .x18 (by decide)).trans (reg_eq hr3)))))), MachineState.getReg_x0]; rfl
  have h9_19 : s9.getReg .x19 = BitVec.ofNat 64 0 := by
    rw [(reg_ne hr9 .x19 (by decide)).trans ((reg_ne hr8 .x19 (by decide)).trans ((reg_ne hr7 .x19 (by decide)).trans ((reg_ne hr6 .x19 (by decide)).trans ((reg_ne hr5 .x19 (by decide)).trans (reg_eq hr4))))), MachineState.getReg_x0]; rfl
  have h9_20 : s9.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 5 * 0)) := by
    rw [(reg_ne hr9 .x20 (by decide)).trans ((reg_ne hr8 .x20 (by decide)).trans ((reg_ne hr7 .x20 (by decide)).trans ((reg_ne hr6 .x20 (by decide)).trans (reg_eq hr5)))),
        (reg_ne hr4 .x12 (by decide)).trans ((reg_ne hr3 .x12 (by decide)).trans ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans hx12))),
        add_zero_imm]; simp
  have h9_21 : s9.getReg .x21 = IN_BASE + BitVec.ofNat 64 (8 * (specLen + 20)) := by
    rw [(reg_ne hr9 .x21 (by decide)).trans ((reg_ne hr8 .x21 (by decide)).trans ((reg_ne hr7 .x21 (by decide)).trans (reg_eq hr6))),
        (reg_ne hr5 .x12 (by decide)).trans ((reg_ne hr4 .x12 (by decide)).trans ((reg_ne hr3 .x12 (by decide)).trans ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans hx12)))),
        show (160#12 : BitVec 12) = BitVec.ofNat 12 (8 * 20) from rfl]
    exact ptr_add_nat specLen 20 (by omega) (by decide)
  have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (2 ^ 32) := by
    rw [(reg_ne hr9 .x22 (by decide)).trans (reg_eq hr8), reg_eq hr7, MachineState.getReg_x0]; rfl
  have h9_23 : s9.getReg .x23 = BitVec.ofNat 64 65536 := by rw [reg_eq hr9]; rfl
  refine k1Halts_pre (c1 := {{ alu := 65 + {cert_magic_alu} + 3 * prefixLen, mem := 28 + prefixLen, branch := 51 + prefixLen, mulDiv := 9 + prefixLen }}) hst9 hco9t ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  -- Unroll 4 calls to `exec_one_axis` (j = 0, 1, 2, 3)!
  apply exec_one_axis payload specLen 0 al0 lg0 c0 actPacked (BitVec.ushiftRight actPacked 12) 0 0 0 0 s9
    (by decide) (by omega) hmax hal0 hlg0 hc0 (by omega) (by omega) (by omega) (by omega)
    hpk0.1 hpk0.2.1 hpk0.2.2 rfl ha9 ((hpres9 .x15 (by decide)).trans hx15) h9_16 h9_17 h9_18 h9_19 h9_20 h9_21 h9_22 h9_23
    P_acc P_exact
    {{ alu := 52 + {cert_magic_alu} + 3 * prefixLen, mem := 23 + prefixLen, branch := 41 + prefixLen, mulDiv := 7 + prefixLen }}
    {{ alu := 65 + {cert_magic_alu} + 3 * prefixLen, mem := 28 + prefixLen, branch := 51 + prefixLen, mulDiv := 9 + prefixLen }}
    ?_ (fun h => (hex_impl h).2.1)
    (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
    (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sa1 ha_a1 hok0 h15_a1 h16_a1 h17_a1 h18_a1 h19_a1 h20_a1 hpr_a1
  have hcd0_le : ceilDiv (payload[specLen + 5 * 0]'(by omega)).toNat (payload[specLen + 5 * 0 + 1]'(by omega)).toNat ≤ 2 ^ 32 := by
    have h1 := ceilDiv_le_num (payload[specLen + 5 * 0]'(by omega)).toNat _ hok0.1; have h2 := hok0.2.2.1; dsimp only [AxisFromWords] at h1 h2; omega
  apply exec_one_axis payload specLen 1 al1 lg1 c1 (BitVec.ushiftRight actPacked 12) (BitVec.ushiftRight actPacked 24) _ _ _ _ sa1
    (by decide) (by omega) hmax hal1 hlg1 hc1
    (by omega) (by have h0 := hok0.2.2.2.1; dsimp only [AxisFromWords] at h0; omega)
    (by have h0 := hok0.2.2.2.2.1; dsimp only [AxisFromWords] at h0; omega)
    (by have h0 := hok0.2.2.2.2.2.1; dsimp only [AxisFromWords] at h0; omega)
    hpk1.1 hpk1.2.1 hpk1.2.2 (ushiftRight_add actPacked 12 12) ha_a1 h15_a1 h16_a1 h17_a1 h18_a1 h19_a1 h20_a1
    ((hpr_a1 .x21 (by decide)).trans h9_21) ((hpr_a1 .x22 (by decide)).trans h9_22) ((hpr_a1 .x23 (by decide)).trans h9_23)
    P_acc P_exact
    {{ alu := 39 + {cert_magic_alu} + 3 * prefixLen, mem := 18 + prefixLen, branch := 31 + prefixLen, mulDiv := 5 + prefixLen }} _
    ?_ (fun h => (hex_impl h).2.2.1)
    (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
    (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sa2 ha_a2 hok1 h15_a2 h16_a2 h17_a2 h18_a2 h19_a2 h20_a2 hpr_a2
  have hcd1_le : ceilDiv (payload[specLen + 5 * 1]'(by omega)).toNat (payload[specLen + 5 * 1 + 1]'(by omega)).toNat ≤ 2 ^ 32 := by
    have h1 := ceilDiv_le_num (payload[specLen + 5 * 1]'(by omega)).toNat _ hok1.1; have h2 := hok1.2.2.1; dsimp only [AxisFromWords] at h1 h2; omega
  apply exec_one_axis payload specLen 2 al2 lg2 c2 (BitVec.ushiftRight actPacked 24) (BitVec.ushiftRight actPacked 36) _ _ _ _ sa2
    (by decide) (by omega) hmax hal2 hlg2 hc2
    (by omega) (by have h0 := hok0.2.2.2.1; have h1 := hok1.2.2.2.1; dsimp only [AxisFromWords] at h0 h1; omega)
    (by have h0 := hok0.2.2.2.2.1; have h1 := hok1.2.2.2.2.1; dsimp only [AxisFromWords] at h0 h1; omega)
    (by have h0 := hok0.2.2.2.2.2.1; have h1 := hok1.2.2.2.2.2.1; dsimp only [AxisFromWords] at h0 h1; omega)
    hpk2.1 hpk2.2.1 hpk2.2.2 (ushiftRight_add actPacked 24 12) ha_a2 h15_a2 h16_a2 h17_a2 h18_a2 h19_a2 h20_a2
    ((hpr_a2 .x21 (by decide)).trans ((hpr_a1 .x21 (by decide)).trans h9_21))
    ((hpr_a2 .x22 (by decide)).trans ((hpr_a1 .x22 (by decide)).trans h9_22))
    ((hpr_a2 .x23 (by decide)).trans ((hpr_a1 .x23 (by decide)).trans h9_23))
    P_acc P_exact
    {{ alu := 26 + {cert_magic_alu} + 3 * prefixLen, mem := 13 + prefixLen, branch := 21 + prefixLen, mulDiv := 3 + prefixLen }} _
    ?_ (fun h => (hex_impl h).2.2.2.1)
    (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
    (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sa3 ha_a3 hok2 h15_a3 h16_a3 h17_a3 h18_a3 h19_a3 h20_a3 hpr_a3
  have hcd2_le : ceilDiv (payload[specLen + 5 * 2]'(by omega)).toNat (payload[specLen + 5 * 2 + 1]'(by omega)).toNat ≤ 2 ^ 32 := by
    have h1 := ceilDiv_le_num (payload[specLen + 5 * 2]'(by omega)).toNat _ hok2.1; have h2 := hok2.2.2.1; dsimp only [AxisFromWords] at h1 h2; omega
  apply exec_one_axis payload specLen 3 al3 lg3 c3 (BitVec.ushiftRight actPacked 36) (BitVec.ushiftRight actPacked 48) _ _ _ _ sa3
    (by decide) (by omega) hmax hal3 hlg3 hc3
    (by omega) (by have h0 := hok0.2.2.2.1; have h1 := hok1.2.2.2.1; have h2 := hok2.2.2.2.1; dsimp only [AxisFromWords] at h0 h1 h2; omega)
    (by have h0 := hok0.2.2.2.2.1; have h1 := hok1.2.2.2.2.1; have h2 := hok2.2.2.2.2.1; dsimp only [AxisFromWords] at h0 h1 h2; omega)
    (by have h0 := hok0.2.2.2.2.2.1; have h1 := hok1.2.2.2.2.2.1; have h2 := hok2.2.2.2.2.2.1; dsimp only [AxisFromWords] at h0 h1 h2; omega)
    hpk3.1 hpk3.2.1 hpk3.2.2 (ushiftRight_add actPacked 36 12) ha_a3 h15_a3 h16_a3 h17_a3 h18_a3 h19_a3 h20_a3
    ((hpr_a3 .x21 (by decide)).trans ((hpr_a2 .x21 (by decide)).trans ((hpr_a1 .x21 (by decide)).trans h9_21)))
    ((hpr_a3 .x22 (by decide)).trans ((hpr_a2 .x22 (by decide)).trans ((hpr_a1 .x22 (by decide)).trans h9_22)))
    ((hpr_a3 .x23 (by decide)).trans ((hpr_a2 .x23 (by decide)).trans ((hpr_a1 .x23 (by decide)).trans h9_23)))
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 8 + prefixLen, branch := 11 + prefixLen, mulDiv := 1 + prefixLen }} _
    ?_ (fun h => (hex_impl h).2.2.2.2.1)
    (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
    (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sb0 ha_b0 hok3 _ h16_b0 h17_b0 h18_b0 h19_b0 _ hpr_b0
  change K1At payload sb0 {pc_bud} at ha_b0
  have hpr_all : ∀ r, r = .x12 ∨ r = .x14 ∨ r = .x23 ∨ r = .x28 → sb0.getReg r = s9.getReg r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hpr_b0 _ (by decide)).trans ((hpr_a3 _ (by decide)).trans ((hpr_a2 _ (by decide)).trans (hpr_a1 _ (by decide))))
  have hb0_12 : sb0.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * specLen) :=
    (hpr_all .x12 (by decide)).trans ((hpres9 .x12 (by decide)).trans hx12)
  have hb0_14 : sb0.getReg .x14 = expTag :=
    (hpr_all .x14 (by decide)).trans ((hpres9 .x14 (by decide)).trans hx14)
  have hb0_23 : sb0.getReg .x23 = BitVec.ofNat 64 65536 :=
    (hpr_all .x23 (by decide)).trans h9_23
  have hb0_28 : sb0.getReg .x28 = s0.getReg .x28 :=
    (hpr_all .x28 (by decide)).trans (hpres9 .x28 (by decide))
  have hcd3_le : ceilDiv (payload[specLen + 5 * 3]'(by omega)).toNat (payload[specLen + 5 * 3 + 1]'(by omega)).toNat ≤ 2 ^ 32 := by
    have h1 := ceilDiv_le_num (payload[specLen + 5 * 3]'(by omega)).toNat _ hok3.1; have h2 := hok3.2.2.1; dsimp only [AxisFromWords] at h1 h2; omega
  -- Simplify leading `0 +` in sums for budget comparison!
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at h16_b0 h17_b0 h18_b0 h19_b0
  -- Load 5 words of spec.budget at x12 - 40 .. x12 - 8
  obtain ⟨hpb0, hcdb0, hmb0, hx1_b0, hx10_b0, hx11_b0⟩ := ha_b0
  have hba0 : sb0.getReg .x12 + BitVec.signExtend 64 4056#12 = IN_BASE + BitVec.ofNat 64 (8 * (specLen - 5)) := by
    rw [hb0_12]; exact ptr_sub_const specLen 5 hspec (by omega) (by decide) (by decide)
  obtain ⟨sb1, hsb1, hpb1, hcdb1, hmb1, hcob1, hrb1⟩ := mk_step_reg (by decide)
    (step_LD sb0 .x5 .x12 4056#12 (by rw [hcdb0, hpb0]; exact hc{pc_bud}) (by rw [hba0]; exact inBase_valid_dword (specLen - 5) (by omega)))
  rw [hpb0, code_pc_add4 {pc_bud} (by decide)] at hpb1; rw [hcdb0] at hcdb1; rw [hmb0] at hmb1
  have hbw0 : sb1.getReg .x5 = payload[specLen - 5]'(by omega) := by rw [reg_eq hrb1, hmb0, hba0]; exact readDword_initPureMem payload (specLen - 5) (by omega) hmax
  have hba1 : sb1.getReg .x12 + BitVec.signExtend 64 4064#12 = IN_BASE + BitVec.ofNat 64 (8 * (specLen - 4)) := by
    rw [(reg_ne hrb1 .x12 (by decide)).trans hb0_12]; exact ptr_sub_const specLen 4 (by omega) (by omega) (by decide) (by decide)
  obtain ⟨sb2, hsb2, hpb2, hcdb2, hmb2, hcob2, hrb2⟩ := mk_step_reg (by decide)
    (step_LD sb1 .x6 .x12 4064#12 (by rw [hcdb1, hpb1]; exact hc{pc_bud + 1}) (by rw [hba1]; exact inBase_valid_dword (specLen - 4) (by omega)))
  rw [hpb1, code_pc_add4 {pc_bud + 1} (by decide)] at hpb2; rw [hcdb1] at hcdb2; rw [hmb1] at hmb2
  have hbw1 : sb2.getReg .x6 = payload[specLen - 4]'(by omega) := by rw [reg_eq hrb2, hmb1, hba1]; exact readDword_initPureMem payload (specLen - 4) (by omega) hmax
  have hba2 : sb2.getReg .x12 + BitVec.signExtend 64 4072#12 = IN_BASE + BitVec.ofNat 64 (8 * (specLen - 3)) := by
    rw [((reg_ne hrb2 .x12 (by decide)).trans (reg_ne hrb1 .x12 (by decide))).trans hb0_12]; exact ptr_sub_const specLen 3 (by omega) (by omega) (by decide) (by decide)
  obtain ⟨sb3, hsb3, hpb3, hcdb3, hmb3, hcob3, hrb3⟩ := mk_step_reg (by decide)
    (step_LD sb2 .x7 .x12 4072#12 (by rw [hcdb2, hpb2]; exact hc{pc_bud + 2}) (by rw [hba2]; exact inBase_valid_dword (specLen - 3) (by omega)))
  rw [hpb2, code_pc_add4 {pc_bud + 2} (by decide)] at hpb3; rw [hcdb2] at hcdb3; rw [hmb2] at hmb3
  have hbw2 : sb3.getReg .x7 = payload[specLen - 3]'(by omega) := by rw [reg_eq hrb3, hmb2, hba2]; exact readDword_initPureMem payload (specLen - 3) (by omega) hmax
  have hba3 : sb3.getReg .x12 + BitVec.signExtend 64 4080#12 = IN_BASE + BitVec.ofNat 64 (8 * (specLen - 2)) := by
    rw [(((reg_ne hrb3 .x12 (by decide)).trans (reg_ne hrb2 .x12 (by decide))).trans (reg_ne hrb1 .x12 (by decide))).trans hb0_12]; exact ptr_sub_const specLen 2 (by omega) (by omega) (by decide) (by decide)
  obtain ⟨sb4, hsb4, hpb4, hcdb4, hmb4, hcob4, hrb4⟩ := mk_step_reg (by decide)
    (step_LD sb3 .x29 .x12 4080#12 (by rw [hcdb3, hpb3]; exact hc{pc_bud + 3}) (by rw [hba3]; exact inBase_valid_dword (specLen - 2) (by omega)))
  rw [hpb3, code_pc_add4 {pc_bud + 3} (by decide)] at hpb4; rw [hcdb3] at hcdb4; rw [hmb3] at hmb4
  have hbw3 : sb4.getReg .x29 = payload[specLen - 2]'(by omega) := by rw [reg_eq hrb4, hmb3, hba3]; exact readDword_initPureMem payload (specLen - 2) (by omega) hmax
  have hba4 : sb4.getReg .x12 + BitVec.signExtend 64 4088#12 = IN_BASE + BitVec.ofNat 64 (8 * (specLen - 1)) := by
    rw [((((reg_ne hrb4 .x12 (by decide)).trans (reg_ne hrb3 .x12 (by decide))).trans (reg_ne hrb2 .x12 (by decide))).trans (reg_ne hrb1 .x12 (by decide))).trans hb0_12]; exact ptr_sub_const specLen 1 (by omega) (by omega) (by decide) (by decide)
  obtain ⟨sb5, hsb5, hpb5, hcdb5, hmb5, hcob5, hrb5⟩ := mk_step_reg (by decide)
    (step_LD sb4 .x30 .x12 4088#12 (by rw [hcdb4, hpb4]; exact hc{pc_bud + 4}) (by rw [hba4]; exact inBase_valid_dword (specLen - 1) (by omega)))
  rw [hpb4, code_pc_add4 {pc_bud + 4} (by decide)] at hpb5; rw [hcdb4] at hcdb5; rw [hmb4] at hmb5
  have hbw4 : sb5.getReg .x30 = payload[specLen - 1]'(by omega) := by rw [reg_eq hrb5, hmb4, hba4]; exact readDword_initPureMem payload (specLen - 1) (by omega) hmax
  have hstb5 : K1Steps sb0 sb5 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hsb1) (k1Steps_one hsb2)) (k1Steps_one hsb3)) (k1Steps_one hsb4)) (k1Steps_one hsb5)
  have hcob5t : sb5.cost = sb0.cost + {{ alu := 0, mem := 5, branch := 0, mulDiv := 0 }} := by rw [hcob5, hcob4, hcob3, hcob2, hcob1]; simp [CostVec.add_assoc]; rfl
  have hprb5 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 ∧ r ≠ .x30 → sb5.getReg r = sb0.getReg r := by
    intro r ⟨h5, h6, h7, h29, h30⟩
    exact (reg_ne hrb5 r h30).trans ((reg_ne hrb4 r h29).trans ((reg_ne hrb3 r h7).trans ((reg_ne hrb2 r h6).trans (reg_ne hrb1 r h5))))
  have hbv5 : sb5.getReg .x5 = payload[specLen - 5]'(by omega) := (((reg_ne hrb5 .x5 (by decide)).trans (reg_ne hrb4 .x5 (by decide))).trans (reg_ne hrb3 .x5 (by decide))).trans ((reg_ne hrb2 .x5 (by decide)).trans hbw0)
  have hbv6 : sb5.getReg .x6 = payload[specLen - 4]'(by omega) := ((reg_ne hrb5 .x6 (by decide)).trans (reg_ne hrb4 .x6 (by decide))).trans ((reg_ne hrb3 .x6 (by decide)).trans hbw1)
  have hbv7 : sb5.getReg .x7 = payload[specLen - 3]'(by omega) := (reg_ne hrb5 .x7 (by decide)).trans ((reg_ne hrb4 .x7 (by decide)).trans hbw2)
  have hbv29 : sb5.getReg .x29 = payload[specLen - 2]'(by omega) := (reg_ne hrb5 .x29 (by decide)).trans hbw3
  have hab5 : K1At payload sb5 {pc_bud + 5} :=
    ⟨hpb5, hcdb5, hmb5, (hprb5 .x1 (by decide)).trans hx1_b0, (hprb5 .x10 (by decide)).trans hx10_b0, (hprb5 .x11 (by decide)).trans hx11_b0⟩
  refine k1Halts_pre (c1 := {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 11 + prefixLen, mulDiv := 1 + prefixLen }}) hstb5 hcob5t ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  -- Budget guards
  apply exec_guard_beq_rej payload {pc_bud + 5} .x6 .x0 {br13(pc_bud + 5, pc_rej)} sb5 hab5 (by decide) hc{pc_bud + 5} (by decide) rfl
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 10 + prefixLen, mulDiv := 1 + prefixLen }}
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 11 + prefixLen, mulDiv := 1 + prefixLen }}
    (fun h => by rw [hbv6, MachineState.getReg_x0]; intro h0; have h1 := (hex_impl h).2.2.2.2.2.1; dsimp only [BudgetFromWords] at h1; rw [h0] at h1; exact absurd h1 (by decide))
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sb6 hab6 hrb6 hbdenNe
  have hbden1 : 1 ≤ (payload[specLen - 4]'(by omega)).toNat := pos_of_ne_zero (by rw [hbv6, MachineState.getReg_x0] at hbdenNe; exact hbdenNe)
  apply exec_guard_bgeu_rej payload {pc_bud + 6} .x6 .x23 {br13(pc_bud + 6, pc_rej)} sb6 hab6 (by decide) hc{pc_bud + 6} (by decide) rfl
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 9 + prefixLen, mulDiv := 1 + prefixLen }} _
    (fun h => by rw [(hrb6 .x6).trans hbv6, (hrb6 .x23).trans ((hprb5 .x23 (by decide)).trans hb0_23)]; exact (hex_impl h).2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sb7 hab7 hrb7 hbdenLtW
  have hbdenLt : (payload[specLen - 4]'(by omega)).toNat < 65536 := by
    rw [(hrb6 .x6).trans hbv6, (hrb6 .x23).trans ((hprb5 .x23 (by decide)).trans hb0_23)] at hbdenLtW; exact hbdenLtW
  -- MUL x24, x16, x6
  obtain ⟨hpb7, hcdb7, hmb7, hx1_b7, hx10_b7, hx11_b7⟩ := hab7
  obtain ⟨sb8, hsb8, hpb8, hcdb8, hmb8, hcob8, hrb8⟩ := mk_step_reg (by decide)
    (step_MUL sb7 .x24 .x16 .x6 (by rw [hcdb7, hpb7]; exact hc{pc_bud + 7}))
  rw [hpb7, code_pc_add4 {pc_bud + 7} (by decide)] at hpb8; rw [hcdb7] at hcdb8; rw [hmb7] at hmb8
  have h24_mul : (sb8.getReg .x24).toNat =
      (ceilDiv (payload[specLen]'(by omega)).toNat (payload[specLen + 1]'(by omega)).toNat +
       ceilDiv (payload[specLen + 5]'(by omega)).toNat (payload[specLen + 6]'(by omega)).toNat +
       ceilDiv (payload[specLen + 10]'(by omega)).toNat (payload[specLen + 11]'(by omega)).toNat +
       ceilDiv (payload[specLen + 15]'(by omega)).toNat (payload[specLen + 16]'(by omega)).toNat) *
      (payload[specLen - 4]'(by omega)).toNat := by
    rw [reg_eq hrb8, (hrb7 .x16).trans ((hrb6 .x16).trans ((hprb5 .x16 (by decide)).trans h16_b0)),
        (hrb7 .x6).trans ((hrb6 .x6).trans hbv6), BitVec.toNat_mul, BitVec.toNat_ofNat]
    simp only [show specLen + 5 * 0 = specLen by omega] at hcd0_le
    simp only [show specLen + 5 * 1 = specLen + 5 by omega, show specLen + 5 * 2 = specLen + 10 by omega,
               show specLen + 5 * 3 = specLen + 15 by omega, show specLen + 5 * 1 + 1 = specLen + 6 by omega,
               show specLen + 5 * 2 + 1 = specLen + 11 by omega, show specLen + 5 * 3 + 1 = specLen + 16 by omega] at hcd1_le hcd2_le hcd3_le ⊢
    have hsum_lt :
        ceilDiv (payload[specLen]'(by omega)).toNat (payload[specLen + 1]'(by omega)).toNat +
        ceilDiv (payload[specLen + 5]'(by omega)).toNat (payload[specLen + 6]'(by omega)).toNat +
        ceilDiv (payload[specLen + 10]'(by omega)).toNat (payload[specLen + 11]'(by omega)).toNat +
        ceilDiv (payload[specLen + 15]'(by omega)).toNat (payload[specLen + 16]'(by omega)).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hsum_lt]
    have hmul_lt :
        (ceilDiv (payload[specLen]'(by omega)).toNat (payload[specLen + 1]'(by omega)).toNat +
         ceilDiv (payload[specLen + 5]'(by omega)).toNat (payload[specLen + 6]'(by omega)).toNat +
         ceilDiv (payload[specLen + 10]'(by omega)).toNat (payload[specLen + 11]'(by omega)).toNat +
         ceilDiv (payload[specLen + 15]'(by omega)).toNat (payload[specLen + 16]'(by omega)).toNat) *
        (payload[specLen - 4]'(by omega)).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (show _ ≤ 4 * 2 ^ 32 by omega) (Nat.le_of_lt hbdenLt)) (by decide)
    rw [Nat.mod_eq_of_lt hmul_lt]
  have hab8 : K1At payload sb8 {pc_bud + 8} :=
    ⟨hpb8, hcdb8, hmb8, (reg_ne hrb8 .x1 (by decide)).trans hx1_b7, (reg_ne hrb8 .x10 (by decide)).trans hx10_b7, (reg_ne hrb8 .x11 (by decide)).trans hx11_b7⟩
  have hprb8 : ∀ r, r ≠ .x24 → sb8.getReg r = sb5.getReg r := fun r hr => (reg_ne hrb8 r hr).trans ((hrb7 r).trans (hrb6 r))
  refine k1Halts_pre (c1 := {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 9 + prefixLen, mulDiv := prefixLen }}) (k1Steps_one hsb8) hcob8 ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  -- 4 budget inequality guards
  apply exec_guard_bltu_rej payload {pc_bud + 8} .x5 .x24 {br13(pc_bud + 8, pc_rej)} sb8 hab8 (by decide) hc{pc_bud + 8} (by decide) rfl
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 8 + prefixLen, mulDiv := prefixLen }}
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 9 + prefixLen, mulDiv := prefixLen }}
    (fun h => by rw [h24_mul, (hprb8 .x5 (by decide)).trans hbv5]; exact (hex_impl h).2.2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sb9 hab9 hrb9 hblinW
  have hblin := hblinW; rw [h24_mul, (hprb8 .x5 (by decide)).trans hbv5] at hblin
  have h17_nat : (sb9.getReg .x17).toNat = (payload[specLen + 2]'(by omega)).toNat + (payload[specLen + 7]'(by omega)).toNat + (payload[specLen + 12]'(by omega)).toNat + (payload[specLen + 17]'(by omega)).toNat := by
    rw [(hrb9 .x17).trans ((hprb8 .x17 (by decide)).trans ((hprb5 .x17 (by decide)).trans h17_b0)), BitVec.toNat_ofNat]
    have h0 := hok0.2.2.2.1; have h1 := hok1.2.2.2.1; have h2 := hok2.2.2.2.1; have h3 := hok3.2.2.2.1
    dsimp only [AxisFromWords] at h0 h1 h2 h3
    simp only [show specLen + 5 * 0 + 2 = specLen + 2 by omega] at h0
    simp only [show specLen + 5 * 1 + 2 = specLen + 7 by omega] at h1 ⊢
    simp only [show specLen + 5 * 2 + 2 = specLen + 12 by omega] at h2 ⊢
    simp only [show specLen + 5 * 3 + 2 = specLen + 17 by omega] at h3 ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
  apply exec_guard_bltu_rej payload {pc_bud + 9} .x7 .x17 {br13(pc_bud + 9, pc_rej)} sb9 hab9 (by decide) hc{pc_bud + 9} (by decide) rfl
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 7 + prefixLen, mulDiv := prefixLen }} _
    (fun h => by rw [h17_nat, (hrb9 .x7).trans ((hprb8 .x7 (by decide)).trans hbv7)]; exact (hex_impl h).2.2.2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sb10 hab10 hrb10 hblogW
  have hblog := hblogW; rw [h17_nat, (hrb9 .x7).trans ((hprb8 .x7 (by decide)).trans hbv7)] at hblog
  have h18_nat : (sb10.getReg .x18).toNat = (payload[specLen + 3]'(by omega)).toNat + (payload[specLen + 8]'(by omega)).toNat + (payload[specLen + 13]'(by omega)).toNat + (payload[specLen + 18]'(by omega)).toNat := by
    rw [(hrb10 .x18).trans ((hrb9 .x18).trans ((hprb8 .x18 (by decide)).trans ((hprb5 .x18 (by decide)).trans h18_b0))), BitVec.toNat_ofNat]
    have h0 := hok0.2.2.2.2.1; have h1 := hok1.2.2.2.2.1; have h2 := hok2.2.2.2.2.1; have h3 := hok3.2.2.2.2.1
    dsimp only [AxisFromWords] at h0 h1 h2 h3
    simp only [show specLen + 5 * 0 + 3 = specLen + 3 by omega] at h0
    simp only [show specLen + 5 * 1 + 3 = specLen + 8 by omega] at h1 ⊢
    simp only [show specLen + 5 * 2 + 3 = specLen + 13 by omega] at h2 ⊢
    simp only [show specLen + 5 * 3 + 3 = specLen + 18 by omega] at h3 ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
  apply exec_guard_bltu_rej payload {pc_bud + 10} .x29 .x18 {br13(pc_bud + 10, pc_rej)} sb10 hab10 (by decide) hc{pc_bud + 10} (by decide) rfl
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 6 + prefixLen, mulDiv := prefixLen }} _
    (fun h => by rw [h18_nat, (hrb10 .x29).trans ((hrb9 .x29).trans ((hprb8 .x29 (by decide)).trans hbv29))]; exact (hex_impl h).2.2.2.2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sb11 hab11 hrb11 hbquadW
  have hbquad := hbquadW; rw [h18_nat, (hrb10 .x29).trans ((hrb9 .x29).trans ((hprb8 .x29 (by decide)).trans hbv29))] at hbquad
  have h19_nat : (sb11.getReg .x19).toNat = (payload[specLen + 4]'(by omega)).toNat + (payload[specLen + 9]'(by omega)).toNat + (payload[specLen + 14]'(by omega)).toNat + (payload[specLen + 19]'(by omega)).toNat := by
    rw [(hrb11 .x19).trans ((hrb10 .x19).trans ((hrb9 .x19).trans ((hprb8 .x19 (by decide)).trans ((hprb5 .x19 (by decide)).trans h19_b0)))), BitVec.toNat_ofNat]
    have h0 := hok0.2.2.2.2.2.1; have h1 := hok1.2.2.2.2.2.1; have h2 := hok2.2.2.2.2.2.1; have h3 := hok3.2.2.2.2.2.1
    dsimp only [AxisFromWords] at h0 h1 h2 h3
    simp only [show specLen + 5 * 0 + 4 = specLen + 4 by omega] at h0
    simp only [show specLen + 5 * 1 + 4 = specLen + 9 by omega] at h1 ⊢
    simp only [show specLen + 5 * 2 + 4 = specLen + 14 by omega] at h2 ⊢
    simp only [show specLen + 5 * 3 + 4 = specLen + 19 by omega] at h3 ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
  apply exec_guard_bltu_rej payload {pc_bud + 11} .x30 .x19 {br13(pc_bud + 11, pc_rej)} sb11 hab11 (by decide) hc{pc_bud + 11} (by decide) rfl
    P_acc P_exact
    {{ alu := 13 + {cert_magic_alu} + 3 * prefixLen, mem := 3 + prefixLen, branch := 5 + prefixLen, mulDiv := prefixLen }} _
    (fun h => by rw [h19_nat, (hrb11 .x30).trans ((hrb10 .x30).trans ((hrb9 .x30).trans ((hprb8 .x30 (by decide)).trans hbw4)))]; exact (hex_impl h).2.2.2.2.2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sc0 ha_c0 hrc0 hbconW
  have hbcon := hbconW; rw [h19_nat, (hrb11 .x30).trans ((hrb10 .x30).trans ((hrb9 .x30).trans ((hprb8 .x30 (by decide)).trans hbw4)))] at hbcon
  have hprc0 : ∀ r, r = .x14 ∨ r = .x28 → sc0.getReg r = sb0.getReg r := by
    intro r hr; rcases hr with rfl | rfl <;>
      exact (hrc0 _).trans ((hrb11 _).trans ((hrb10 _).trans ((hrb9 _).trans ((hprb8 _ (by decide)).trans (hprb5 _ (by decide))))))
  -- Certificate verification at cert_chk!
  obtain ⟨hpc0, hcdc0, hmc0, hx1_c0, hx10_c0, hx11_c0⟩ := ha_c0
  obtain ⟨sc1, hsc1, hpc1, hcdc1, hmc1, hcoc1, hrc1⟩ := mk_step_reg (by decide)
    (step_ADDI sc0 .x20 .x11 4093#12 (by rw [hcdc0, hpc0]; exact hc{pc_cert}))
  rw [hpc0, code_pc_add4 {pc_cert} (by decide)] at hpc1; rw [hcdc0] at hcdc1; rw [hmc0] at hmc1
  have hc1_20 : sc1.getReg .x20 = BitVec.ofNat 64 prefixLen := by
    rw [reg_eq hrc1, hx11_c0, hlen]; apply BitVec.eq_of_toNat_eq
    have hma : MAX_ARRAY_LEN = 1024 := rfl
    have hse : (BitVec.signExtend 64 4093#12).toNat = 2 ^ 64 - 3 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse,
        Nat.mod_eq_of_lt (show prefixLen + 3 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show prefixLen < 2 ^ 64 by omega)]
    have heq : prefixLen + 3 + (2 ^ 64 - 3) = 2 ^ 64 + prefixLen := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨sc2, hsc2, hpc2, hcdc2, hmc2, hcoc2, hrc2⟩ := mk_step_reg (by decide)
    (step_SLLI sc1 .x20 .x20 3#6 (by rw [hcdc1, hpc1]; exact hc{pc_cert + 1}))
  rw [hpc1, code_pc_add4 {pc_cert + 1} (by decide)] at hpc2; rw [hcdc1] at hcdc2; rw [hmc1] at hmc2
  have hc2_20 : sc2.getReg .x20 = BitVec.ofNat 64 (8 * prefixLen) := by
    rw [reg_eq hrc2, hc1_20, show (3#6 : BitVec 6).toNat = 3 from rfl]; exact sll3_mul8 prefixLen (by omega)
  obtain ⟨sc3, hsc3, hpc3, hcdc3, hmc3, hcoc3, hrc3⟩ := mk_step_reg (by decide)
    (step_ADD sc2 .x20 .x10 .x20 (by rw [hcdc2, hpc2]; exact hc{pc_cert + 2}))
  rw [hpc2, code_pc_add4 {pc_cert + 2} (by decide)] at hpc3; rw [hcdc2] at hcdc3; rw [hmc2] at hmc3
  have hc3_20 : sc3.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * prefixLen) := by
    rw [reg_eq hrc3, (reg_ne hrc2 .x10 (by decide)).trans ((reg_ne hrc1 .x10 (by decide)).trans hx10_c0), hc2_20]
  have hca0 : sc3.getReg .x20 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * prefixLen) := by rw [hc3_20, add_zero_imm]
  obtain ⟨sc4, hsc4, hpc4, hcdc4, hmc4, hcoc4, hrc4⟩ := mk_step_reg (by decide)
    (step_LD sc3 .x5 .x20 0#12 (by rw [hcdc3, hpc3]; exact hc{pc_cert + 3}) (by rw [hca0]; exact inBase_valid_dword prefixLen (by omega)))
  rw [hpc3, code_pc_add4 {pc_cert + 3} (by decide)] at hpc4; rw [hcdc3] at hcdc4; rw [hmc3] at hmc4
  have hc4_5 : sc4.getReg .x5 = payload[prefixLen]'(by omega) := by rw [reg_eq hrc4, hmc3, hca0]; exact readDword_initPureMem payload prefixLen (by omega) hmax
  have ha_c4 : K1At payload sc4 {pc_cert + 4} :=
    ⟨hpc4, hcdc4, hmc4,
     (((reg_ne hrc4 .x1 (by decide)).trans (reg_ne hrc3 .x1 (by decide))).trans ((reg_ne hrc2 .x1 (by decide)).trans (reg_ne hrc1 .x1 (by decide)))).trans hx1_c0,
     (((reg_ne hrc4 .x10 (by decide)).trans (reg_ne hrc3 .x10 (by decide))).trans ((reg_ne hrc2 .x10 (by decide)).trans (reg_ne hrc1 .x10 (by decide)))).trans hx10_c0,
     (((reg_ne hrc4 .x11 (by decide)).trans (reg_ne hrc3 .x11 (by decide))).trans ((reg_ne hrc2 .x11 (by decide)).trans (reg_ne hrc1 .x11 (by decide)))).trans hx11_c0⟩
  obtain ⟨sc5, hstc5, ha_c5, hcoc5, hc5_6, hrc5⟩ :=
    {cert_magic_lift} payload sc4 ha_c4 (exec_load_cert_magic sc4 ha_c4.1 ha_c4.2.1)
  have hstc_pre : K1Steps sc0 sc5 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hsc1) (k1Steps_one hsc2)) (k1Steps_one hsc3)) (k1Steps_one hsc4)) hstc5
  have hcoc_pre : sc5.cost = sc0.cost + {{ alu := 3 + {cert_magic_alu}, mem := 1, branch := 0, mulDiv := 0 }} := by
    rw [hcoc5, hcoc4, hcoc3, hcoc2, hcoc1]; simp [CostVec.add_assoc]; rfl
  have hprc5 : ∀ r, r = .x14 ∨ r = .x28 → sc5.getReg r = sb0.getReg r := by
    intro r hr; rcases hr with rfl | rfl <;>
      exact (hrc5 _ (by decide)).trans ((reg_ne hrc4 _ (by decide)).trans ((reg_ne hrc3 _ (by decide)).trans ((reg_ne hrc2 _ (by decide)).trans ((reg_ne hrc1 _ (by decide)).trans (hprc0 _ (by decide))))))
  have hc5_20 : sc5.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * prefixLen) :=
    (hrc5 .x20 (by decide)).trans ((reg_ne hrc4 .x20 (by decide)).trans hc3_20)
  have hc5_5 : sc5.getReg .x5 = payload[prefixLen]'(by omega) := (hrc5 .x5 (by decide)).trans hc4_5
  refine k1Halts_pre (c1 := {{ alu := 10 + 3 * prefixLen, mem := 2 + prefixLen, branch := 5 + prefixLen, mulDiv := prefixLen }}) hstc_pre hcoc_pre ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  -- Check cert[0] == CERT_MAGIC
  apply exec_guard_bne_rej payload {pc_after_magic} .x5 .x6 {br13(pc_after_magic, pc_rej)} sc5 ha_c5 (by decide) hc{pc_after_magic} (by decide) rfl
    P_acc P_exact
    {{ alu := 10 + 3 * prefixLen, mem := 2 + prefixLen, branch := 4 + prefixLen, mulDiv := prefixLen }}
    {{ alu := 10 + 3 * prefixLen, mem := 2 + prefixLen, branch := 5 + prefixLen, mulDiv := prefixLen }}
    (fun h => by rw [hc5_5, hc5_6]; exact (hex_impl h).2.2.2.2.2.2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sc6 ha_c6 hrc6 hmagEqW
  have hmagEq : payload[prefixLen]'(by omega) = CERT_MAGIC_W := by rw [hc5_5, hc5_6] at hmagEqW; exact hmagEqW
  -- Load cert[1] and check == x14 (expTag)
  obtain ⟨hpc6, hcdc6, hmc6, hx1_c6, hx10_c6, hx11_c6⟩ := ha_c6
  have hca1 : sc6.getReg .x20 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (prefixLen + 1)) := by
    rw [(hrc6 .x20).trans hc5_20]; exact ptr_add_nat prefixLen 1 (by omega) (by decide)
  obtain ⟨sc7, hsc7, hpc7, hcdc7, hmc7, hcoc7, hrc7⟩ := mk_step_reg (by decide)
    (step_LD sc6 .x5 .x20 8#12 (by rw [hcdc6, hpc6]; exact hc{pc_after_magic + 1}) (by rw [hca1]; exact inBase_valid_dword (prefixLen + 1) (by omega)))
  rw [hpc6, code_pc_add4 {pc_after_magic + 1} (by decide)] at hpc7; rw [hcdc6] at hcdc7; rw [hmc6] at hmc7
  have hc7_5 : sc7.getReg .x5 = payload[prefixLen + 1]'(by omega) := by rw [reg_eq hrc7, hmc6, hca1]; exact readDword_initPureMem payload (prefixLen + 1) (by omega) hmax
  have ha_c7 : K1At payload sc7 {pc_after_magic + 2} :=
    ⟨hpc7, hcdc7, hmc7, (reg_ne hrc7 .x1 (by decide)).trans hx1_c6, (reg_ne hrc7 .x10 (by decide)).trans hx10_c6, (reg_ne hrc7 .x11 (by decide)).trans hx11_c6⟩
  refine k1Halts_pre (c1 := {{ alu := 10 + 3 * prefixLen, mem := 1 + prefixLen, branch := 4 + prefixLen, mulDiv := prefixLen }}) (k1Steps_one hsc7) hcoc7 ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  have hc7_14 : sc7.getReg .x14 = expTag := (reg_ne hrc7 .x14 (by decide)).trans ((hrc6 .x14).trans ((hprc5 .x14 (by decide)).trans hb0_14))
  apply exec_guard_bne_rej payload {pc_after_magic + 2} .x5 .x14 {br13(pc_after_magic + 2, pc_rej)} sc7 ha_c7 (by decide) hc{pc_after_magic + 2} (by decide) rfl
    P_acc P_exact
    {{ alu := 10 + 3 * prefixLen, mem := 1 + prefixLen, branch := 3 + prefixLen, mulDiv := prefixLen }}
    {{ alu := 10 + 3 * prefixLen, mem := 1 + prefixLen, branch := 4 + prefixLen, mulDiv := prefixLen }}
    (fun h => by rw [hc7_5, hc7_14]; exact (hex_impl h).2.2.2.2.2.2.2.2.2.2.2.2.1)
    ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega)) (costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  intro sc8 ha_c8 hrc8 htagEqW
  have htagEq : payload[prefixLen + 1]'(by omega) = expTag := by rw [hc7_5, hc7_14] at htagEqW; exact htagEqW
  -- Init cert_loop: SRLI x5, x6, 32; ADDI x6, x10, 0; ADDI x7, x0, 1315
  obtain ⟨hpc8, hcdc8, hmc8, hx1_c8, hx10_c8, hx11_c8⟩ := ha_c8
  obtain ⟨sc9, hsc9, hpc9, hcdc9, hmc9, hcoc9, hrc9⟩ := mk_step_reg (by decide)
    (step_SRLI sc8 .x5 .x6 32#6 (by rw [hcdc8, hpc8]; exact hc{pc_after_magic + 3}))
  rw [hpc8, code_pc_add4 {pc_after_magic + 3} (by decide)] at hpc9; rw [hcdc8] at hcdc9; rw [hmc8] at hmc9
  have hc9_5 : sc9.getReg .x5 = CERT_SEED_W := by
    rw [reg_eq hrc9, (hrc8 .x6).trans ((reg_ne hrc7 .x6 (by decide)).trans ((hrc6 .x6).trans hc5_6))]; rfl
  obtain ⟨sc10, hsc10, hpc10, hcdc10, hmc10, hcoc10, hrc10⟩ := mk_step_reg (by decide)
    (step_ADDI sc9 .x6 .x10 0#12 (by rw [hcdc9, hpc9]; exact hc{pc_after_magic + 4}))
  rw [hpc9, code_pc_add4 {pc_after_magic + 4} (by decide)] at hpc10; rw [hcdc9] at hcdc10; rw [hmc9] at hmc10
  have hc10_6 : sc10.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
    rw [reg_eq hrc10, (reg_ne hrc9 .x10 (by decide)).trans hx10_c8, add_zero_imm]; simp
  obtain ⟨sc11, hsc11, hpc11, hcdc11, hmc11, hcoc11, hrc11⟩ := mk_step_reg (by decide)
    (step_ADDI sc10 .x7 .x0 1315#12 (by rw [hcdc10, hpc10]; exact hc{pc_after_magic + 5}))
  rw [hpc10, code_pc_add4 {pc_after_magic + 5} (by decide)] at hpc11; rw [hcdc10] at hcdc11; rw [hmc10] at hmc11
  have hc11_7 : sc11.getReg .x7 = 1315#64 := by rw [reg_eq hrc11, MachineState.getReg_x0]; rfl
  have ha_c11 : K1At payload sc11 {pc_cloop} :=
    ⟨hpc11, hcdc11, hmc11,
     ((reg_ne hrc11 .x1 (by decide)).trans ((reg_ne hrc10 .x1 (by decide)).trans (reg_ne hrc9 .x1 (by decide)))).trans hx1_c8,
     ((reg_ne hrc11 .x10 (by decide)).trans ((reg_ne hrc10 .x10 (by decide)).trans (reg_ne hrc9 .x10 (by decide)))).trans hx10_c8,
     ((reg_ne hrc11 .x11 (by decide)).trans ((reg_ne hrc10 .x11 (by decide)).trans (reg_ne hrc9 .x11 (by decide)))).trans hx11_c8⟩
  have hc11_20 : sc11.getReg .x20 = IN_BASE + BitVec.ofNat 64 (8 * prefixLen) :=
    ((reg_ne hrc11 .x20 (by decide)).trans ((reg_ne hrc10 .x20 (by decide)).trans (reg_ne hrc9 .x20 (by decide)))).trans ((hrc8 .x20).trans ((reg_ne hrc7 .x20 (by decide)).trans ((hrc6 .x20).trans hc5_20)))
  have hc11_28 : sc11.getReg .x28 = s0.getReg .x28 :=
    ((reg_ne hrc11 .x28 (by decide)).trans ((reg_ne hrc10 .x28 (by decide)).trans (reg_ne hrc9 .x28 (by decide)))).trans ((hrc8 .x28).trans ((reg_ne hrc7 .x28 (by decide)).trans ((hrc6 .x28).trans ((hprc5 .x28 (by decide)).trans hb0_28))))
  -- Run cert_loop!
  obtain ⟨sc12, hstc12, ha_c12, hcoc12, hc12_5, hrc12⟩ :=
    exec_cert_loop_aux payload prefixLen hlen hmax prefixLen 0 CERT_SEED_W sc11 hpref (Nat.zero_add prefixLen) ha_c11
      ((reg_ne hrc11 .x5 (by decide)).trans ((reg_ne hrc10 .x5 (by decide)).trans hc9_5))
      ((reg_ne hrc11 .x6 (by decide)).trans hc10_6) hc11_7 hc11_20
  simp only [List.drop_zero] at hc12_5
  -- Load cert[2] at x20 + 16
  obtain ⟨hpc12, hcdc12, hmc12, hx1_c12, hx10_c12, hx11_c12⟩ := ha_c12
  have hca2 : sc12.getReg .x20 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * (prefixLen + 2)) := by
    rw [(hrc12 .x20 (by decide)).trans hc11_20]; exact ptr_add_nat prefixLen 2 (by omega) (by decide)
  obtain ⟨sc13, hsc13, hpc13, hcdc13, hmc13, hcoc13, hrc13⟩ := mk_step_reg (by decide)
    (step_LD sc12 .x29 .x20 16#12 (by rw [hcdc12, hpc12]; exact hc{pc_dcmp}) (by rw [hca2]; exact inBase_valid_dword (prefixLen + 2) (by omega)))
  rw [hpc12, code_pc_add4 {pc_dcmp} (by decide)] at hpc13; rw [hcdc12] at hcdc13; rw [hmc12] at hmc13
  have hc13_29 : sc13.getReg .x29 = payload[prefixLen + 2]'(by omega) := by
    rw [reg_eq hrc13, hmc12, hca2]; exact readDword_initPureMem payload (prefixLen + 2) (by omega) hmax
  have hc13_5 : sc13.getReg .x5 = certDigestPrefix payload prefixLen :=
    (reg_ne hrc13 .x5 (by decide)).trans hc12_5
  have ha_c13 : K1At payload sc13 {pc_dcmp + 1} :=
    ⟨hpc13, hcdc13, hmc13, (reg_ne hrc13 .x1 (by decide)).trans hx1_c12, (reg_ne hrc13 .x10 (by decide)).trans hx10_c12, (reg_ne hrc13 .x11 (by decide)).trans hx11_c12⟩
  have hst_lp : K1Steps sc8 sc13 :=
    k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hsc9) (k1Steps_one hsc10)) (k1Steps_one hsc11)) hstc12) (k1Steps_one hsc13)
  have hco_lp : sc13.cost = sc8.cost + {{ alu := 3 + 3 * prefixLen, mem := 1 + prefixLen, branch := prefixLen, mulDiv := prefixLen }} := by
    rw [hcoc13, hcoc12, hcoc11, hcoc10, hcoc9]; simp only [CostVec.add_assoc]; congr 1
    simp only [costVec_add_mk, CostVec.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine k1Halts_pre (c1 := {{ alu := 7, mem := 0, branch := 3, mulDiv := 0 }}) hst_lp hco_lp ?_ (by rw [costVec_add_mk]; exact costVec_le_mk (by omega) (by omega) (by omega) (by omega))
  -- Check x5 == cert[2]
  apply exec_guard_bne_rej payload {pc_dcmp + 1} .x5 .x29 {br13(pc_dcmp + 1, pc_rej)} sc13 ha_c13 (by decide) hc{pc_dcmp + 1} (by decide) rfl
    P_acc P_exact
    {{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }}
    {{ alu := 7, mem := 0, branch := 3, mulDiv := 0 }}
    (fun h => by rw [hc13_5, hc13_29]; exact ((hex_impl h).2.2.2.2.2.2.2.2.2.2.2.2.2).symm)
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro sc14 ha_c14 hrc14 hdigEqW
  have hdigEq : payload[prefixLen + 2]'(by omega) = certDigestPrefix payload prefixLen := by
    rw [hc13_5, hc13_29] at hdigEqW; exact hdigEqW.symm
  -- Final check: BNE x28, x0 -> reject, else ACCEPT!
  have hc14_28 : sc14.getReg .x28 = s0.getReg .x28 :=
    (hrc14 .x28).trans ((reg_ne hrc13 .x28 (by decide)).trans ((hrc12 .x28 (by decide)).trans hc11_28))
  apply exec_guard_bne_rej payload {pc_fin} .x28 .x0 {br13(pc_fin, pc_rej)} sc14 ha_c14 (by decide) hc{pc_fin} (by decide) rfl
    P_acc P_exact
    {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }}
    {{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }}
    (fun h => by rw [hc14_28, MachineState.getReg_x0]; exact (hex_impl h).1)
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro sc15 ha_c15 _ h28EqW
  have h28Eq : s0.getReg .x28 = 0#64 := by rw [hc14_28, MachineState.getReg_x0] at h28EqW; exact h28EqW
  apply exec_accept payload sc15 ha_c15 P_acc P_exact
  apply hacc_impl h28Eq
  refine ⟨hok0, hok1, hok2, hok3, hbden1, hbdenLt, hblin, hblog, hbquad, hbcon, hmagEq, htagEq, hdigEq⟩

/-! ### 1-line `unpackInstWords` Lemmas for All 9 Verified Templates -/

private theorem unpack_sum (tail : List Word) :
    unpackInstWords 9
      ({fmt_bv64(lib.pack_inst_words(lib.TARGET_SUM_WORDS)[0])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_SUM_WORDS)[1])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_SUM_WORDS)[2])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_SUM_WORDS)[3])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_SUM_WORDS)[4])} :: tail) =
      some (sumWords, tail) := rfl

private theorem unpack_ext_single (tail : List Word) :
    unpackInstWords 2
      ({fmt_bv64(lib.pack_inst_words(lib.TARGET_EXT_SINGLE_WORDS)[0])} :: tail) =
      some (extremumSingleWords, tail) := rfl

private theorem unpack_dot (tail : List Word) :
    unpackInstWords 13
      ({fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[0])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[1])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[2])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[3])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[4])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[5])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_DOT_WORDS)[6])} :: tail) =
      some (dotWords, tail) := rfl

private theorem unpack_bsearch (tail : List Word) :
    unpackInstWords 17
      ({fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[0])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[1])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[2])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[3])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[4])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[5])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[6])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[7])} ::
       {fmt_bv64(lib.pack_inst_words(lib.TARGET_BSEARCH_WORDS)[8])} :: tail) =
      some (bsearchWords, tail) := rfl

private theorem unpack_count (op : CmpOp) (tail : List Word) :
    unpackInstWords 10
      ({fmt_bv64(lib.pack_inst_words(lib.target_count_words(0))[0])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_count_words(0))[1])} ::
       ((({fmt_bv64(lib.target_count_words(0)[5])}) <<< 32) ||| BitVec.zeroExtend 64 (encode (cmpBranchInstr op 8#13 true))) ::
       {fmt_bv64(lib.pack_inst_words(lib.target_count_words(0))[3])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_count_words(0))[4])} :: tail) =
      some (countWords op, tail) := by cases op <;> rfl

private theorem unpack_contains (op : CmpOp) (tail : List Word) :
    unpackInstWords 10
      ({fmt_bv64(lib.pack_inst_words(lib.target_contains_words(0))[0])} ::
       ((BitVec.zeroExtend 64 (encode (cmpBranchInstr op 20#13 false)) <<< 32) ||| {fmt_bv64(lib.target_contains_words(0)[2])}) ::
       {fmt_bv64(lib.pack_inst_words(lib.target_contains_words(0))[2])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_contains_words(0))[3])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_contains_words(0))[4])} :: tail) =
      some (containsWords op, tail) := by cases op <;> rfl

private theorem unpack_first (op : CmpOp) (tail : List Word) :
    unpackInstWords 10
      ({fmt_bv64(lib.pack_inst_words(lib.target_first_words(0))[0])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_first_words(0))[1])} ::
       ((({fmt_bv64(lib.target_first_words(0)[5])}) <<< 32) ||| BitVec.zeroExtend 64 (encode (cmpBranchInstr op 12#13 false))) ::
       {fmt_bv64(lib.pack_inst_words(lib.target_first_words(0))[3])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_first_words(0))[4])} :: tail) =
      some (firstWords op, tail) := by cases op <;> rfl

private theorem unpack_ext_full (isMax isLarge : Bool) (tail : List Word) :
    unpackInstWords 15
      ({fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[0])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[1])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[2])} ::
       ((BitVec.zeroExtend 64 (encode (extremumW7Instr isMax isLarge)) <<< 32) ||| {fmt_bv64(lib.TARGET_EXT_FIXED[6])}) ::
       {fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[4])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[5])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[6])} ::
       {fmt_bv64(lib.pack_inst_words(lib.target_ext_words(False, False))[7])} :: tail) =
      some (extremumWords isMax isLarge, tail) := by cases isMax <;> cases isLarge <;> rfl
"""


def emit_cmp_branch_lemma(name: str, info: Dict[str, int]) -> str:
    """Emit the exact Lean theorem for `cmp_branch_compact` (`count`, `contains`, `first`)."""
    p0 = info["p0"]
    p_01 = info["p_01"]
    p_34 = info["p_34"]
    p_done = info["p_done"]
    p_end = info["p_end"]
    off = info["off"]
    neg = bool(info["negate"])
    neg_lean = "true" if neg else "false"
    base01 = info["base01"]
    base25 = info["base25"]
    base34 = info["base34"]
    lo12 = info["lo12"]
    op_r = info["op_reg"]
    dst_r = info["dst_reg"]

    def br13(src: int, dst: int) -> str:
        return lib.fmt_bv(13, (dst - src) * 4)

    def j21(src: int, dst: int) -> str:
        return lib.fmt_bv(21, (dst - src) * 4)

    # Max ALU/BR steps across all 3 paths:
    #   path 01: ADDI(1a), BLTU(1b), LUI(1a), JAL(1b) + tail(4 or 5 a) -> 6/7 alu, 2 br
    #   path 34: ADDI, BLTU, ADDI, BLTU, LUI + tail -> 7/8 alu, 2 br
    #   path 25: ADDI, BLTU, ADDI, BLTU, LUI, JAL + tail -> 7/8 alu, 3 br
    max_alu = 8 if neg else 7
    max_br = 3
    xori_step = ""
    if neg:
        xori_step = f"""
    obtain ⟨st2, hst2, hpt2, hcdt2, hmt2, hcot2, hrt2⟩ := mk_step_reg (by decide)
      (step_XORI st1 .x5 .x5 1#12 (by rw [hcdt1, hpt1]; exact hc{p_done + 1}))
    rw [hpt1, code_pc_add4 {p_done + 1} (by decide)] at hpt2; rw [hcdt1] at hcdt2; rw [hmt1] at hmt2"""
        tail_idx_base = p_done + 2
        prev_st = "st2"
        x5_expr_after = "((op &&& BitVec.signExtend 64 1#12) ^^^ BitVec.signExtend 64 1#12)"
        x5_rw = "rw [reg_eq hrt2, reg_eq hrt1, hop_d]"
        dst_from_tail = "(reg_ne hrt2 .x23 (by decide)).trans (reg_ne hrt1 .x23 (by decide))"
        pres_tail_pre = "(reg_ne hrt2 r h5).trans (reg_ne hrt1 r h5)"
        st_pre_chain = "k1Steps_trans (k1Steps_one hst1) (k1Steps_one hst2)"
        co_pre_rws = "hcot2, hcot1"
        tail_alu = 5
    else:
        tail_idx_base = p_done + 1
        prev_st = "st1"
        x5_expr_after = "(op &&& BitVec.signExtend 64 1#12)"
        x5_rw = "rw [reg_eq hrt1, hop_d]"
        dst_from_tail = "reg_ne hrt1 .x23 (by decide)"
        pres_tail_pre = "reg_ne hrt1 r h5"
        st_pre_chain = "k1Steps_one hst1"
        co_pre_rws = "hcot1"
        tail_alu = 4

    return f"""
private theorem exec_cmp_branch_{name} (payload : List Word) (op : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 {p0}) (hop : s0.getReg .x{op_r} = op) (hop5 : op.toNat ≤ 5) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' {p_end} ∧
      s'.cost.le (s0.cost + {{ alu := {max_alu}, mem := 0, branch := {max_br}, mulDiv := 0 }}) ∧
      s'.getReg .x{dst_r} = BitVec.zeroExtend 64 (encode (cmpBranchInstr (cmpOfWord op) {off}#13 {neg_lean})) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x{dst_r} → s'.getReg r = s0.getReg r) := by
  have htail : ∀ (sd : MachineState) (hi20 : BitVec 20),
      K1At payload sd {p_done} →
      sd.getReg .x{op_r} = op →
      sd.getReg .x{dst_r} = immU64 hi20 →
      (((immU64 hi20) + ({x5_expr_after} <<< 12)) + BitVec.signExtend 64 {lib.fmt_bv(12, lo12)}) =
        BitVec.zeroExtend 64 (encode (cmpBranchInstr (cmpOfWord op) {off}#13 {neg_lean})) →
      ∃ sf, K1Steps sd sf ∧ K1At payload sf {p_end} ∧
        sf.cost = sd.cost + {{ alu := {tail_alu}, mem := 0, branch := 0, mulDiv := 0 }} ∧
        sf.getReg .x{dst_r} = BitVec.zeroExtend 64 (encode (cmpBranchInstr (cmpOfWord op) {off}#13 {neg_lean})) ∧
        (∀ r, r ≠ .x5 ∧ r ≠ .x{dst_r} → sf.getReg r = sd.getReg r) := by
    intro sd hi20 had hop_d hdst_d hval_eq
    obtain ⟨hpd, hcdd, hmd, hx1d, hx10d, hx11d⟩ := had
    obtain ⟨st1, hst1, hpt1, hcdt1, hmt1, hcot1, hrt1⟩ := mk_step_reg (by decide)
      (step_ANDI sd .x5 .x{op_r} 1#12 (by rw [hcdd, hpd]; exact hc{p_done}))
    rw [hpd, code_pc_add4 {p_done} (by decide)] at hpt1; rw [hcdd] at hcdt1; rw [hmd] at hmt1{xori_step}
    have hx5_a : {prev_st}.getReg .x5 = {x5_expr_after} := by {x5_rw}
    obtain ⟨st3, hst3, hpt3, hcdt3, hmt3, hcot3, hrt3⟩ := mk_step_reg (by decide)
      (step_SLLI {prev_st} .x5 .x5 12#6 (by rw [hcdt{prev_st[2:]}, hpt{prev_st[2:]}]; exact hc{tail_idx_base}))
    rw [hpt{prev_st[2:]}, code_pc_add4 {tail_idx_base} (by decide)] at hpt3; rw [hcdt{prev_st[2:]}] at hcdt3; rw [hmt{prev_st[2:]}] at hmt3
    obtain ⟨st4, hst4, hpt4, hcdt4, hmt4, hcot4, hrt4⟩ := mk_step_reg (by decide)
      (step_ADD st3 .x{dst_r} .x{dst_r} .x5 (by rw [hcdt3, hpt3]; exact hc{tail_idx_base + 1}))
    rw [hpt3, code_pc_add4 {tail_idx_base + 1} (by decide)] at hpt4; rw [hcdt3] at hcdt4; rw [hmt3] at hmt4
    obtain ⟨st5, hst5, hpt5, hcdt5, hmt5, hcot5, hrt5⟩ := mk_step_reg (by decide)
      (step_ADDI st4 .x{dst_r} .x{dst_r} {lib.fmt_bv(12, lo12)} (by rw [hcdt4, hpt4]; exact hc{tail_idx_base + 2}))
    rw [hpt4, code_pc_add4 {tail_idx_base + 2} (by decide)] at hpt5; rw [hcdt4] at hcdt5; rw [hmt4] at hmt5
    have hpr : ∀ r, r ≠ .x5 ∧ r ≠ .x{dst_r} → st5.getReg r = sd.getReg r := fun r ⟨h5, hd⟩ =>
      (reg_ne hrt5 r hd).trans ((reg_ne hrt4 r hd).trans ((reg_ne hrt3 r h5).trans ({pres_tail_pre})))
    refine ⟨st5, k1Steps_trans (k1Steps_trans (k1Steps_trans ({st_pre_chain}) (k1Steps_one hst3)) (k1Steps_one hst4)) (k1Steps_one hst5),
      ⟨hpt5, hcdt5, hmt5, (hpr .x1 (by decide)).trans hx1d, (hpr .x10 (by decide)).trans hx10d, (hpr .x11 (by decide)).trans hx11d⟩,
      by rw [hcot5, hcot4, hcot3, {co_pre_rws}]; simp [CostVec.add_assoc]; rfl, ?_, hpr⟩
    rw [reg_eq hrt5, reg_eq hrt4, reg_eq hrt3, hx5_a, (reg_ne hrt3 .x{dst_r} (by decide)).trans (({dst_from_tail}).trans hdst_d),
        show (12#6 : BitVec 6).toNat = 12 from rfl]
    exact hval_eq
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x5 .x0 2#12 (by rw [hcd0, hp0]; exact hc{p0}))
  rw [hp0, code_pc_add4 {p0} (by decide)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have h1_5 : s1.getReg .x5 = 2#64 := by rw [reg_eq hr1, MachineState.getReg_x0]; rfl
  have h1_op : s1.getReg .x{op_r} = op := (reg_ne hr1 .x{op_r} (by decide)).trans hop
  have hbr01 : s1.pc + BitVec.signExtend 64 {br13(p0 + 1, p_01)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_01}) := by rw [hp1]; rfl
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_pc
    (step_BLTU s1 .x{op_r} .x5 {br13(p0 + 1, p_01)} (by rw [hcd1, hp1]; exact hc{p0 + 1}) (by decide)
      (fun _ => by rw [hbr01]; exact isAlignedPC_code {p_01} (by decide)))
  rw [hcd1] at hcd2; rw [hm1] at hm2
  rcases cmp_of_le5 hop5 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- op = 0 -> branch to c01
    rw [h1_op, h1_5] at hp2; simp only [show BitVec.ult 0#64 2#64 = true from rfl, ↓reduceIte, hbr01] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_LUI s2 .x{dst_r} {lib.fmt_bv(20, base01)} (by rw [hcd2, hp2]; exact hc{p_01}))
    rw [hp2, code_pc_add4 {p_01} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hj : s3.pc + BitVec.signExtend 64 {j21(p_01 + 1, p_done)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_done}) := by rw [hp3]; rfl
    have hs4r := step_JAL s3 .x0 {j21(p_01 + 1, p_done)} (by rw [hcd3, hp3]; exact hc{p_01 + 1}) (by decide) (by rw [hj]; exact isAlignedPC_code {p_done} (by decide))
    rw [MachineState.setReg_x0] at hs4r
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc hs4r
    rw [hj] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
    have hpr4 : ∀ r, r ≠ .x5 ∧ r ≠ .x{dst_r} → s4.getReg r = s0.getReg r := fun r ⟨h5, hd⟩ => (hr4 r).trans ((reg_ne hr3 r hd).trans ((hr2 r).trans (reg_ne hr1 r h5)))
    have ha4 : K1At payload s4 {p_done} := ⟨hp4, hcd4, hm4, (hpr4 .x1 (by decide)).trans hx1_0, (hpr4 .x10 (by decide)).trans hx10_0, (hpr4 .x11 (by decide)).trans hx11_0⟩
    obtain ⟨sf, hstf, haf, hcof, hdstf, hprf⟩ := htail s4 {lib.fmt_bv(20, base01)} ha4 ((hpr4 .x{op_r} (by decide)).trans hop) ((hr4 .x{dst_r}).trans (reg_eq hr3)) (by decide)
    exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) hstf,
      haf, by rw [hcof, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      hdstf, fun r ⟨h5, _, hd⟩ => (hprf r ⟨h5, hd⟩).trans (hpr4 r ⟨h5, hd⟩)⟩
  · -- op = 1 -> branch to c01
    rw [h1_op, h1_5] at hp2; simp only [show BitVec.ult 1#64 2#64 = true from rfl, ↓reduceIte, hbr01] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_LUI s2 .x{dst_r} {lib.fmt_bv(20, base01)} (by rw [hcd2, hp2]; exact hc{p_01}))
    rw [hp2, code_pc_add4 {p_01} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hj : s3.pc + BitVec.signExtend 64 {j21(p_01 + 1, p_done)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_done}) := by rw [hp3]; rfl
    have hs4r := step_JAL s3 .x0 {j21(p_01 + 1, p_done)} (by rw [hcd3, hp3]; exact hc{p_01 + 1}) (by decide) (by rw [hj]; exact isAlignedPC_code {p_done} (by decide))
    rw [MachineState.setReg_x0] at hs4r
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc hs4r
    rw [hj] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
    have hpr4 : ∀ r, r ≠ .x5 ∧ r ≠ .x{dst_r} → s4.getReg r = s0.getReg r := fun r ⟨h5, hd⟩ => (hr4 r).trans ((reg_ne hr3 r hd).trans ((hr2 r).trans (reg_ne hr1 r h5)))
    have ha4 : K1At payload s4 {p_done} := ⟨hp4, hcd4, hm4, (hpr4 .x1 (by decide)).trans hx1_0, (hpr4 .x10 (by decide)).trans hx10_0, (hpr4 .x11 (by decide)).trans hx11_0⟩
    obtain ⟨sf, hstf, haf, hcof, hdstf, hprf⟩ := htail s4 {lib.fmt_bv(20, base01)} ha4 ((hpr4 .x{op_r} (by decide)).trans hop) ((hr4 .x{dst_r}).trans (reg_eq hr3)) (by decide)
    exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) hstf,
      haf, by rw [hcof, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      hdstf, fun r ⟨h5, _, hd⟩ => (hprf r ⟨h5, hd⟩).trans (hpr4 r ⟨h5, hd⟩)⟩
  · -- op = 2 -> fall through both, base25
    rw [h1_op, h1_5] at hp2; simp only [show BitVec.ult 2#64 2#64 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp2
    rw [hp1, code_pc_add4 {p0 + 1} (by decide)] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x6 .x{op_r} 4093#12 (by rw [hcd2, hp2]; exact hc{p0 + 2}))
    rw [hp2, code_pc_add4 {p0 + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hbr34 : s3.pc + BitVec.signExtend 64 {br13(p0 + 3, p_34)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_34}) := by rw [hp3]; rfl
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc (step_BLTU s3 .x6 .x5 {br13(p0 + 3, p_34)} (by rw [hcd3, hp3]; exact hc{p0 + 3}) (by decide) (fun _ => by rw [hbr34]; exact isAlignedPC_code {p_34} (by decide)))
    rw [hcd3] at hcd4; rw [hm3] at hm4
    have h3_6 : s3.getReg .x6 = 2#64 + BitVec.signExtend 64 4093#12 := by rw [reg_eq hr3, (hr2 .x{op_r}).trans h1_op]
    rw [h3_6, (reg_ne hr3 .x5 (by decide)).trans ((hr2 .x5).trans h1_5)] at hp4
    simp only [show BitVec.ult (2#64 + BitVec.signExtend 64 4093#12) 2#64 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp4
    rw [hp3, code_pc_add4 {p0 + 3} (by decide)] at hp4
    obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x{dst_r} {lib.fmt_bv(20, base25)} (by rw [hcd4, hp4]; exact hc{p0 + 4}))
    rw [hp4, code_pc_add4 {p0 + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
    have hj : s5.pc + BitVec.signExtend 64 {j21(p0 + 5, p_done)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_done}) := by rw [hp5]; rfl
    have hs6r := step_JAL s5 .x0 {j21(p0 + 5, p_done)} (by rw [hcd5, hp5]; exact hc{p0 + 5}) (by decide) (by rw [hj]; exact isAlignedPC_code {p_done} (by decide))
    rw [MachineState.setReg_x0] at hs6r
    obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_pc hs6r
    rw [hj] at hp6; rw [hcd5] at hcd6; rw [hm5] at hm6
    have hpr6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x{dst_r} → s6.getReg r = s0.getReg r := fun r ⟨h5, h6, hd⟩ => (hr6 r).trans ((reg_ne hr5 r hd).trans ((hr4 r).trans ((reg_ne hr3 r h6).trans ((hr2 r).trans (reg_ne hr1 r h5)))))
    have ha6 : K1At payload s6 {p_done} := ⟨hp6, hcd6, hm6, (hpr6 .x1 (by decide)).trans hx1_0, (hpr6 .x10 (by decide)).trans hx10_0, (hpr6 .x11 (by decide)).trans hx11_0⟩
    obtain ⟨sf, hstf, haf, hcof, hdstf, hprf⟩ := htail s6 {lib.fmt_bv(20, base25)} ha6 ((hpr6 .x{op_r} (by decide)).trans hop) ((hr6 .x{dst_r}).trans (reg_eq hr5)) (by decide)
    exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) (k1Steps_one hs6)) hstf,
      haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      hdstf, fun r ⟨h5, h6, hd⟩ => (hprf r ⟨h5, hd⟩).trans (hpr6 r ⟨h5, h6, hd⟩)⟩
  · -- op = 3 -> branch to c34
    rw [h1_op, h1_5] at hp2; simp only [show BitVec.ult 3#64 2#64 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp2
    rw [hp1, code_pc_add4 {p0 + 1} (by decide)] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x6 .x{op_r} 4093#12 (by rw [hcd2, hp2]; exact hc{p0 + 2}))
    rw [hp2, code_pc_add4 {p0 + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hbr34 : s3.pc + BitVec.signExtend 64 {br13(p0 + 3, p_34)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_34}) := by rw [hp3]; rfl
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc (step_BLTU s3 .x6 .x5 {br13(p0 + 3, p_34)} (by rw [hcd3, hp3]; exact hc{p0 + 3}) (by decide) (fun _ => by rw [hbr34]; exact isAlignedPC_code {p_34} (by decide)))
    rw [hcd3] at hcd4; rw [hm3] at hm4
    have h3_6 : s3.getReg .x6 = 3#64 + BitVec.signExtend 64 4093#12 := by rw [reg_eq hr3, (hr2 .x{op_r}).trans h1_op]
    rw [h3_6, (reg_ne hr3 .x5 (by decide)).trans ((hr2 .x5).trans h1_5)] at hp4
    simp only [show BitVec.ult (3#64 + BitVec.signExtend 64 4093#12) 2#64 = true from rfl, ↓reduceIte, hbr34] at hp4
    obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x{dst_r} {lib.fmt_bv(20, base34)} (by rw [hcd4, hp4]; exact hc{p_34}))
    rw [hp4, code_pc_add4 {p_34} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
    have hpr5 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x{dst_r} → s5.getReg r = s0.getReg r := fun r ⟨h5, h6, hd⟩ => (reg_ne hr5 r hd).trans ((hr4 r).trans ((reg_ne hr3 r h6).trans ((hr2 r).trans (reg_ne hr1 r h5))))
    have ha5 : K1At payload s5 {p_done} := ⟨hp5, hcd5, hm5, (hpr5 .x1 (by decide)).trans hx1_0, (hpr5 .x10 (by decide)).trans hx10_0, (hpr5 .x11 (by decide)).trans hx11_0⟩
    obtain ⟨sf, hstf, haf, hcof, hdstf, hprf⟩ := htail s5 {lib.fmt_bv(20, base34)} ha5 ((hpr5 .x{op_r} (by decide)).trans hop) (reg_eq hr5) (by decide)
    exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hstf,
      haf, by rw [hcof, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      hdstf, fun r ⟨h5, h6, hd⟩ => (hprf r ⟨h5, hd⟩).trans (hpr5 r ⟨h5, h6, hd⟩)⟩
  · -- op = 4 -> branch to c34
    rw [h1_op, h1_5] at hp2; simp only [show BitVec.ult 4#64 2#64 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp2
    rw [hp1, code_pc_add4 {p0 + 1} (by decide)] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x6 .x{op_r} 4093#12 (by rw [hcd2, hp2]; exact hc{p0 + 2}))
    rw [hp2, code_pc_add4 {p0 + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hbr34 : s3.pc + BitVec.signExtend 64 {br13(p0 + 3, p_34)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_34}) := by rw [hp3]; rfl
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc (step_BLTU s3 .x6 .x5 {br13(p0 + 3, p_34)} (by rw [hcd3, hp3]; exact hc{p0 + 3}) (by decide) (fun _ => by rw [hbr34]; exact isAlignedPC_code {p_34} (by decide)))
    rw [hcd3] at hcd4; rw [hm3] at hm4
    have h3_6 : s3.getReg .x6 = 4#64 + BitVec.signExtend 64 4093#12 := by rw [reg_eq hr3, (hr2 .x{op_r}).trans h1_op]
    rw [h3_6, (reg_ne hr3 .x5 (by decide)).trans ((hr2 .x5).trans h1_5)] at hp4
    simp only [show BitVec.ult (4#64 + BitVec.signExtend 64 4093#12) 2#64 = true from rfl, ↓reduceIte, hbr34] at hp4
    obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x{dst_r} {lib.fmt_bv(20, base34)} (by rw [hcd4, hp4]; exact hc{p_34}))
    rw [hp4, code_pc_add4 {p_34} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
    have hpr5 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x{dst_r} → s5.getReg r = s0.getReg r := fun r ⟨h5, h6, hd⟩ => (reg_ne hr5 r hd).trans ((hr4 r).trans ((reg_ne hr3 r h6).trans ((hr2 r).trans (reg_ne hr1 r h5))))
    have ha5 : K1At payload s5 {p_done} := ⟨hp5, hcd5, hm5, (hpr5 .x1 (by decide)).trans hx1_0, (hpr5 .x10 (by decide)).trans hx10_0, (hpr5 .x11 (by decide)).trans hx11_0⟩
    obtain ⟨sf, hstf, haf, hcof, hdstf, hprf⟩ := htail s5 {lib.fmt_bv(20, base34)} ha5 ((hpr5 .x{op_r} (by decide)).trans hop) (reg_eq hr5) (by decide)
    exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hstf,
      haf, by rw [hcof, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      hdstf, fun r ⟨h5, h6, hd⟩ => (hprf r ⟨h5, hd⟩).trans (hpr5 r ⟨h5, h6, hd⟩)⟩
  · -- op = 5 -> fall through both, base25
    rw [h1_op, h1_5] at hp2; simp only [show BitVec.ult 5#64 2#64 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp2
    rw [hp1, code_pc_add4 {p0 + 1} (by decide)] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x6 .x{op_r} 4093#12 (by rw [hcd2, hp2]; exact hc{p0 + 2}))
    rw [hp2, code_pc_add4 {p0 + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hbr34 : s3.pc + BitVec.signExtend 64 {br13(p0 + 3, p_34)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_34}) := by rw [hp3]; rfl
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc (step_BLTU s3 .x6 .x5 {br13(p0 + 3, p_34)} (by rw [hcd3, hp3]; exact hc{p0 + 3}) (by decide) (fun _ => by rw [hbr34]; exact isAlignedPC_code {p_34} (by decide)))
    rw [hcd3] at hcd4; rw [hm3] at hm4
    have h3_6 : s3.getReg .x6 = 5#64 + BitVec.signExtend 64 4093#12 := by rw [reg_eq hr3, (hr2 .x{op_r}).trans h1_op]
    rw [h3_6, (reg_ne hr3 .x5 (by decide)).trans ((hr2 .x5).trans h1_5)] at hp4
    simp only [show BitVec.ult (5#64 + BitVec.signExtend 64 4093#12) 2#64 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp4
    rw [hp3, code_pc_add4 {p0 + 3} (by decide)] at hp4
    obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x{dst_r} {lib.fmt_bv(20, base25)} (by rw [hcd4, hp4]; exact hc{p0 + 4}))
    rw [hp4, code_pc_add4 {p0 + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
    have hj : s5.pc + BitVec.signExtend 64 {j21(p0 + 5, p_done)} = CODE_BASE + BitVec.ofNat 64 (4 * {p_done}) := by rw [hp5]; rfl
    have hs6r := step_JAL s5 .x0 {j21(p0 + 5, p_done)} (by rw [hcd5, hp5]; exact hc{p0 + 5}) (by decide) (by rw [hj]; exact isAlignedPC_code {p_done} (by decide))
    rw [MachineState.setReg_x0] at hs6r
    obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_pc hs6r
    rw [hj] at hp6; rw [hcd5] at hcd6; rw [hm5] at hm6
    have hpr6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x{dst_r} → s6.getReg r = s0.getReg r := fun r ⟨h5, h6, hd⟩ => (hr6 r).trans ((reg_ne hr5 r hd).trans ((hr4 r).trans ((reg_ne hr3 r h6).trans ((hr2 r).trans (reg_ne hr1 r h5)))))
    have ha6 : K1At payload s6 {p_done} := ⟨hp6, hcd6, hm6, (hpr6 .x1 (by decide)).trans hx1_0, (hpr6 .x10 (by decide)).trans hx10_0, (hpr6 .x11 (by decide)).trans hx11_0⟩
    obtain ⟨sf, hstf, haf, hcof, hdstf, hprf⟩ := htail s6 {lib.fmt_bv(20, base25)} ha6 ((hpr6 .x{op_r} (by decide)).trans hop) ((hr6 .x{dst_r}).trans (reg_eq hr5)) (by decide)
    exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) (k1Steps_one hs6)) hstf,
      haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      hdstf, fun r ⟨h5, h6, hd⟩ => (hprf r ⟨h5, hd⟩).trans (hpr6 r ⟨h5, h6, hd⟩)⟩
"""


def emit_k1_blocks_lean(
    b: K1Builder, cmp_infos: Dict[str, Dict[str, int]]
) -> Tuple[str, Dict[str, List[Tuple[int, int]]], Dict[str, Tuple[int, int, int, int]], Dict[str, Tuple[int, List[int]]]]:
    """Emit all trace block lemmas, setup load_const lemmas, and cmp_branch lemmas."""
    parts: List[str] = ["\n/-! ## Section 2: Trace Block Lemmas, Setup Constant Loads & Cmp Switches -/\n"]
    block_checks: Dict[str, List[Tuple[int, int]]] = {}
    block_costs: Dict[str, Tuple[int, int, int, int]] = {}
    const_meta: Dict[str, Tuple[int, List[int]]] = {}

    acc_blocks = [
        ("blk_single_hdr", "single_hdr", 57),
        ("blk_sum_spec", "sum_spec", 57),
        ("blk_sum_code", "sum_code", 57),
        ("blk_count_spec", "count_spec", 61),
        ("blk_count_code1", "count_code1", 61),
        ("blk_count_code2", "count_code2", 61),
        ("blk_ext_w4", "ext_w4", 68),
        ("blk_ext_spec", "ext_spec", 61),
        ("blk_ext_single_code", "ext_single_code", 61),
        ("blk_ext_full_code1", "ext_full_code1", 68),
        ("blk_ext_full_code2", "ext_full_code2", 68),
        ("blk_contains_spec", "contains_spec", 70),
        ("blk_contains_code1", "contains_code1", 70),
        ("blk_contains_code2", "contains_code2", 70),
        ("blk_dot_hdr", "dot_hdr", 73),
        ("blk_dot_spec", "dot_spec", 73),
        ("blk_dot_code", "dot_code", 73),
        ("blk_first_spec1", "first_spec1", 94),
        ("blk_first_spec2", "first_spec2", 94),
        ("blk_first_code1", "first_code1", 94),
        ("blk_first_code2", "first_code2", 94),
        ("blk_bsearch_body", "bsearch_body", 109),
    ]
    for lname, tname, min_len in acc_blocks:
        p0, p1 = b.trace_spans[tname]
        src, chks, cost = emit_trace_block_lemma(lname, b.traces[tname], p0, p1, min_len)
        parts.append(src)
        block_checks[lname] = chks
        block_costs[lname] = cost

    # Emit standalone constant load lemmas for setup & mid-family word loads
    const_traces = [
        ("sum_setup_consts", ["ld_sum_tag", "ld_sum_act"]),
        ("count_w55_hi", ["ld_count_w55_hi"]),
        ("count_act", ["ld_count_act"]),
        ("ext_single_act", ["ld_ext_single_act"]),
        ("ext_w60_lo", ["ld_ext_w60_lo"]),
        ("ext_full_act", ["ld_ext_full_act"]),
        ("contains_w63_lo", ["ld_contains_w63_lo"]),
        ("contains_act", ["ld_contains_act"]),
        ("dot_setup_consts", ["ld_dot_tag", "ld_dot_act"]),
        ("first_w88_hi", ["ld_first_w88_hi"]),
        ("first_act", ["ld_first_act"]),
        ("bsearch_setup_consts", ["ld_bsearch_tag", "ld_bsearch_act"]),
    ]
    for tname, lnames in const_traces:
        tr = b.traces[tname]
        assert len(tr) == len(lnames), f"{tname}: expected {len(lnames)}, got {len(tr)}"
        for lname, item in zip(lnames, tr):
            _, rd, val, ops = item
            src, n_alu, written = emit_load_const_lemma(lname, rd, val, ops)
            parts.append(src)
            const_meta[lname] = (n_alu, written)

    for cname in ("count", "contains", "first"):
        parts.append(emit_cmp_branch_lemma(cname, cmp_infos[cname]))

    return "\n".join(parts), block_checks, block_costs, const_meta


def make_witness_payloads() -> Dict[str, List[int]]:
    """Build the 2 positive and 2 negative witness payloads for hardened CheckerSound."""
    # Positive 1: SumMod64 [1..64], tie=.any, bud=(8,1,0,0,16), candBound=sumBound, valid cert
    spec1 = lib.wire_sum(1, 64, 0, (8, 1, 0, 0, 16))
    cb1 = [2, 1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    code1 = [len(lib.TARGET_SUM_WORDS)] + lib.pack_inst_words(lib.TARGET_SUM_WORDS)
    pref1 = spec1 + cb1 + code1
    assert len(pref1) == 54
    pos1 = pref1 + lib.make_cert_words(pref1, lib.FAM_SUM, 0, len(lib.TARGET_SUM_WORDS))
    neg1 = pref1 + [0, pos1[55], pos1[56]]

    # Positive 2: Argmin n=1 [1..1], tie=.smallest (1), bud=(0,1,0,0,16), candBound=extremumSingleBound
    spec2 = lib.wire_extremum(False, 1, 1, 1, (0, 1, 0, 0, 16))
    cb2 = [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    code2 = [len(lib.TARGET_EXT_SINGLE_WORDS)] + lib.pack_inst_words(lib.TARGET_EXT_SINGLE_WORDS)
    pref2 = spec2 + cb2 + code2
    assert len(pref2) == 58
    pos2 = pref2 + lib.make_cert_words(pref2, lib.FAM_ARGMIN, 1, len(lib.TARGET_EXT_SINGLE_WORDS))
    neg2 = pref2 + [0, pos2[59], pos2[60]]

    return {"pos1": pos1, "pos2": pos2, "neg1": neg1, "neg2": neg2}


def fmt_word_list_lean(ws: List[int], indent: str = "  ") -> str:
    rows: List[str] = []
    for i in range(0, len(ws), 4):
        rows.append(indent + ", ".join(fmt_bv64(w) for w in ws[i : i + 4]))
    return "[\n" + ",\n".join(rows) + "\n]"


def emit_unpack_blk_ok(h_name: str, checks: List[Tuple[int, int]], prefix: str = "hw_", indent: str = "    ") -> str:
    """Destructure `blk_*_OK` conjunction into `hw_{idx}` hypotheses."""
    if not checks:
        return ""
    if len(checks) == 1:
        return f"{indent}have {prefix}{checks[0][0]} := {h_name}"
    names = ", ".join(f"{prefix}{idx}" for idx, _ in checks)
    return f"{indent}obtain ⟨{names}⟩ := {h_name}"


def build_drop_chain_expr(start: int, end: int, proof_map: Dict[int, str]) -> str:
    """Build a single closed term proving `payload.drop start = w_start :: ... :: payload.drop end`."""
    acc = f"(rfl : payload.drop {end} = payload.drop {end})"
    for i in range(end - 1, start - 1, -1):
        if i in proof_map:
            pf = proof_map[i]
            acc = f"cons_drop_eq (by omega) ({pf}) ({acc})"
        else:
            acc = f"cons_drop_eq (by omega) (rfl : payload[{i}]'(by omega) = payload[{i}]'(by omega)) ({acc})"
    return acc


def emit_k1_families_lean(
    b: K1Builder,
    block_checks: Dict[str, List[Tuple[int, int]]],
    block_costs: Dict[str, Tuple[int, int, int, int]],
    const_meta: Dict[str, Tuple[int, List[int]]],
    witnesses: Dict[str, List[int]],
) -> str:
    """Emit Section 3: helpers, witness payloads, and all 8 family soundness theorems."""
    m = b.marks
    pc_rej = m["reject"]
    pc_tail = m["common_tail"]
    cert_magic_alu = len(b.traces["cert_magic"][0][3])

    def br13(src: int, dst: int) -> str:
        return lib.fmt_bv(13, (dst - src) * 4)

    def j21(src: int, dst: int) -> str:
        return lib.fmt_bv(21, (dst - src) * 4)

    def lift_for(lname: str) -> str:
        _, written = const_meta[lname]
        return "k1_lift_load2" if len(written) == 2 else "k1_lift_load1"

    def wregs(lname: str) -> List[int]:
        return const_meta[lname][1]

    # Helpers header + witness payloads (so exec_fam_sum & exec_fam_ext_single can reference posPayload1/2)
    parts: List[str] = []
    parts.append(f"""
/-! ## Section 3: Reusable Family Glue Helpers, Concrete Witnesses & All 8 Family Theorems -/

private def posPayload1 : List Word := {fmt_word_list_lean(witnesses['pos1'])}

private def posPayload2 : List Word := {fmt_word_list_lean(witnesses['pos2'])}

private def negPayload1 : List Word := {fmt_word_list_lean(witnesses['neg1'])}

private def negPayload2 : List Word := {fmt_word_list_lean(witnesses['neg2'])}

private theorem soundPayloadWithCert_of_parts (payload : List Word)
    (specLen prefixLen : Nat) (spec : WrelaSpec) (candWords : List InstWord) (candBound : CostBound)
    (hspec : decodeSpecWirePrefix payload = some (spec, payload.drop specLen))
    (hcb : decodeCostBoundWirePrefix (payload.drop specLen) = some (candBound, payload.drop (specLen + 20)))
    (hcnt_lt : specLen + 20 < payload.length)
    (hcnt_le : (payload[specLen + 20]'hcnt_lt).toNat ≤ MAX_CODE_WORDS)
    (hunp : unpackInstWords (payload[specLen + 20]'hcnt_lt).toNat (payload.drop (specLen + 21)) =
      some (candWords, payload.drop prefixLen))
    (htc : TotalCorrect spec candWords candBound)
    (hwb : WithinBudget spec candBound)
    (hnv : NonVacuous spec)
    (hlen : payload.length = prefixLen + 3)
    (hmag : payload[prefixLen]'(by omega) = CERT_MAGIC_W) :
    SoundPayloadWithCert payload := by
  refine ⟨⟨spec, candWords, candBound, ?_, htc, hwb, hnv⟩, fun _ => ?_⟩
  · unfold decodeCheckerInputWire
    rw [hspec]; dsimp only
    rw [hcb]; dsimp only
    rw [List.drop_eq_getElem_cons hcnt_lt]; dsimp only
    rw [ite_eq_left_iff.mpr (fun hn => absurd hcnt_le hn)]
    rw [hunp]
  · have heq : payload.length - 3 = prefixLen := by omega
    simpa [heq] using hmag

private theorem k1_lift_load1 {{pStart pEnd nAlu : Nat}} {{rd : Reg}} {{val : Word}}
    (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 pStart)
    (h1 : rd ≠ .x1) (h10 : rd ≠ .x10) (h11 : rd ≠ .x11)
    (h : ∃ s', stepN nAlu s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pEnd) ∧
      s'.code = K1Code ∧ s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg rd = val ∧
      (∀ r, r ≠ rd → s'.getReg r = s0.getReg r)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' pEnd ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg rd = val ∧
      (∀ r, r ≠ rd → s'.getReg r = s0.getReg r) := by
  rcases h with ⟨s', hr, hp, hcd, hm, hco, hrd, hreg⟩
  obtain ⟨_, _, hm0, hx1, hx10, hx11⟩ := ha0
  exact ⟨s', ⟨nAlu, hr⟩,
    ⟨hp, hcd, hm.trans hm0, (hreg .x1 h1.symm).trans hx1,
     (hreg .x10 h10.symm).trans hx10, (hreg .x11 h11.symm).trans hx11⟩,
    hco, hrd, hreg⟩

private theorem k1_lift_load2 {{pStart pEnd nAlu : Nat}} {{r1 r2 rd : Reg}} {{val : Word}}
    (payload : List Word) (s0 : MachineState) (ha0 : K1At payload s0 pStart)
    (h1 : .x1 ≠ r1 ∧ .x1 ≠ r2) (h10 : .x10 ≠ r1 ∧ .x10 ≠ r2) (h11 : .x11 ≠ r1 ∧ .x11 ≠ r2)
    (h : ∃ s', stepN nAlu s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * pEnd) ∧
      s'.code = K1Code ∧ s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg rd = val ∧
      (∀ r, r ≠ r1 ∧ r ≠ r2 → s'.getReg r = s0.getReg r)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' pEnd ∧
      s'.cost = s0.cost + {{ alu := nAlu, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg rd = val ∧
      (∀ r, r ≠ r1 ∧ r ≠ r2 → s'.getReg r = s0.getReg r) := by
  rcases h with ⟨s', hr, hp, hcd, hm, hco, hrd, hreg⟩
  obtain ⟨_, _, hm0, hx1, hx10, hx11⟩ := ha0
  exact ⟨s', ⟨nAlu, hr⟩,
    ⟨hp, hcd, hm.trans hm0, (hreg .x1 h1).trans hx1,
     (hreg .x10 h10).trans hx10, (hreg .x11 h11).trans hx11⟩,
    hco, hrd, hreg⟩

private theorem exec_jal (payload : List Word) (pc dst : Nat) (imm : BitVec 21) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hdst : dst < 1020)
    (hcode : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.JAL .x0 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * pc)) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * dst)) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' dst ∧
      s'.cost = s0.cost + {{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} ∧
      (∀ r, s'.getReg r = s0.getReg r) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  have hsr := step_JAL s0 .x0 imm (by rw [hcd0, hp0]; exact hcode) hv
    (by rw [hp0, htgt]; exact isAlignedPC_code dst hdst)
  rw [MachineState.setReg_x0] at hsr
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_pc hsr
  rw [hp0, htgt] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  exact ⟨s1, k1Steps_one hs1,
    ⟨hp1, hcd1, hm1, (hr1 .x1).trans hx1_0, (hr1 .x10).trans hx10_0, (hr1 .x11).trans hx11_0⟩,
    hco1, hr1⟩

private theorem exec_ld_in (payload : List Word) (pc idx : Nat) (rd : Reg) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hrd0 : rd ≠ .x0) (hrd1 : rd ≠ .x1) (hrd10 : rd ≠ .x10) (hrd11 : rd ≠ .x11)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hpc : pc < 1019) (himm : 8 * idx < 2048)
    (hcode : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.LD rd .x10 (BitVec.ofNat 12 (8 * idx))))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 1) ∧
      s'.cost = s0.cost + {{ alu := 0, mem := 1, branch := 0, mulDiv := 0 }} ∧
      s'.getReg rd = payload[idx]'hidx ∧
      (∀ r, r ≠ rd → s'.getReg r = s0.getReg r) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  have haddr : s0.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) =
      IN_BASE + BitVec.ofNat 64 (8 * idx) := by rw [hx10_0]; exact ptr_inBase_add idx (by omega) himm
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg hrd0
    (step_LD s0 rd .x10 (BitVec.ofNat 12 (8 * idx)) (by rw [hcd0, hp0]; exact hcode)
      (by rw [haddr]; exact inBase_valid_dword idx (by omega)))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  exact ⟨s1, k1Steps_one hs1,
    ⟨hp1, hcd1, hm1, (reg_ne hr1 .x1 hrd1.symm).trans hx1_0,
     (reg_ne hr1 .x10 hrd10.symm).trans hx10_0, (reg_ne hr1 .x11 hrd11.symm).trans hx11_0⟩,
    hco1, by rw [reg_eq hr1, hm0, haddr]; exact readDword_initPureMem payload idx hidx hmax,
    fun r hr => reg_ne hr1 r hr⟩

private theorem exec_ld_lt_rej (payload : List Word) (pc idx k : Nat) (rd : Reg) (imm : BitVec 13)
    (s0 : MachineState) (ha0 : K1At payload s0 pc)
    (hrd0 : rd ≠ .x0) (hrd1 : rd ≠ .x1) (hrd5 : rd ≠ .x5) (hrd10 : rd ≠ .x10) (hrd11 : rd ≠ .x11)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hpc : pc < 1016) (himm : 8 * idx < 2048) (hk : k < 2048)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.LD rd .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.ADDI .x5 .x0 (BitVec.ofNat 12 k))))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.BGEU rd .x5 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * {pc_rej}))
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hex : P_exact → (payload[idx]'hidx).toNat < k)
    (hcont : ∀ s', K1At payload s' (pc + 3) →
      s'.getReg rd = payload[idx]'hidx → (payload[idx]'hidx).toNat < k →
      (∀ r, r ≠ .x5 ∧ r ≠ rd → s'.getReg r = s0.getReg r) →
      K1Halts s' remCost P_acc P_exact)
    (hco_ok : ({{ alu := 1, mem := 1, branch := 1, mulDiv := 0 }} + remCost).le totCost)
    (hrem_rej : ({{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} : CostVec).le remCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨s1, hst1, ha1, hco1, hrd1v, hr1⟩ := exec_ld_in payload pc idx rd s0 ha0 hrd0 hrd1 hrd10 hrd11 hidx hmax (by omega) himm h1
  obtain ⟨hp1, hcd1, hm1, hx1_1, hx10_1, hx11_1⟩ := ha1
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_ADDI s1 .x5 .x0 (BitVec.ofNat 12 k) (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  have h5_nat : (s2.getReg .x5).toNat = k := by
    rw [reg_eq hr2, MachineState.getReg_x0, BitVec.zero_add, BitVec.toNat_signExtend]
    have ht : (BitVec.ofNat 12 k).toNat = k := Nat.mod_eq_of_lt (by omega)
    have hmsb : (BitVec.ofNat 12 k).msb = false := by
      rw [BitVec.msb_eq_decide, ht]; exact decide_eq_false (by omega)
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, ht]
    omega
  have hrd2v : s2.getReg rd = payload[idx]'hidx := (reg_ne hr2 rd hrd5).trans hrd1v
  have ha2 : K1At payload s2 (pc + 2) :=
    ⟨hp2, hcd2, hm2, (reg_ne hr2 .x1 (by decide)).trans hx1_1,
     (reg_ne hr2 .x10 (by decide)).trans hx10_1, (reg_ne hr2 .x11 (by decide)).trans hx11_1⟩
  have hst2 : K1Steps s0 s2 := k1Steps_trans hst1 (k1Steps_one hs2)
  have hco2t : s2.cost = s0.cost + {{ alu := 1, mem := 1, branch := 0, mulDiv := 0 }} := by
    rw [hco2, hco1, CostVec.add_assoc]; rfl
  refine k1Halts_pre (c1 := {{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} + remCost) hst2 hco2t ?_
    (CostVec.le_trans (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) hco_ok)
  apply exec_guard_bgeu_rej payload (pc + 2) rd .x5 imm s2 ha2 (by omega) h3 hv htgt
    P_acc P_exact remCost ({{ alu := 0, mem := 0, branch := 1, mulDiv := 0 }} + remCost)
    (fun h => by rw [hrd2v, h5_nat]; exact hex h)
    ?_ (CostVec.le_refl _)
    (CostVec.le_trans ⟨by decide, by decide, by decide, by decide⟩ (CostVec.add_le_add (CostVec.le_refl _) hrem_rej))
  intro s3 ha3 hr3 hltW
  have hlt : (payload[idx]'hidx).toNat < k := by rw [hrd2v, h5_nat] at hltW; exact hltW
  exact hcont s3 ha3 ((hr3 rd).trans hrd2v) hlt (fun r ⟨hn5, hnrd⟩ => (hr3 r).trans ((reg_ne hr2 r hn5).trans (hr1 r hnrd)))

private theorem exec_acc_reg (payload : List Word) (pc idx : Nat) (rs : Reg) (v : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hrs5 : rs ≠ .x5) (hrs : s0.getReg rs = v)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hpc : pc < 1017) (himm : 8 * idx < 2048)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.XOR .x5 .x5 rs)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.OR .x28 .x28 .x5))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 3) ∧
      s'.cost = s0.cost + {{ alu := 2, mem := 1, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[idx]'hidx = v) := by
  obtain ⟨s1, hst1, ha1, hco1, hx5_1, hr1⟩ := exec_ld_in payload pc idx .x5 s0 ha0 (by decide) (by decide) (by decide) (by decide) hidx hmax (by omega) himm h1
  obtain ⟨hp1, hcd1, hm1, hx1_1, hx10_1, hx11_1⟩ := ha1
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_XOR s1 .x5 .x5 rs (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  have hx5_2 : s2.getReg .x5 = payload[idx]'hidx ^^^ v := by
    rw [reg_eq hr2, hx5_1, (hr1 rs hrs5).trans hrs]
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide)
    (step_OR s2 .x28 .x28 .x5 (by rw [hcd2, hp2]; exact h3))
  rw [hp2, code_pc_add4 (pc + 2) (by omega)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  refine ⟨s3, k1Steps_trans (k1Steps_trans hst1 (k1Steps_one hs2)) (k1Steps_one hs3),
    ⟨hp3, hcd3, hm3,
     ((reg_ne hr3 .x1 (by decide)).trans (reg_ne hr2 .x1 (by decide))).trans hx1_1,
     ((reg_ne hr3 .x10 (by decide)).trans (reg_ne hr2 .x10 (by decide))).trans hx10_1,
     ((reg_ne hr3 .x11 (by decide)).trans (reg_ne hr2 .x11 (by decide))).trans hx11_1⟩,
    by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    fun r ⟨hn5, hn28⟩ => (reg_ne hr3 r hn28).trans ((reg_ne hr2 r hn5).trans (hr1 r hn5)), ?_⟩
  rw [reg_eq hr3, (reg_ne hr2 .x28 (by decide)).trans (hr1 .x28 (by decide)), hx5_2, or_eq_zero_iff, xor_eq_zero_iff]

private theorem exec_xori_or28 (payload : List Word) (pc : Nat) (rs : Reg) (imm : BitVec 12) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hpc : pc < 1018)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.XORI .x5 rs imm)))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.OR .x28 .x28 .x5))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 2) ∧
      s'.cost = s0.cost + {{ alu := 2, mem := 0, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ s0.getReg rs = BitVec.signExtend 64 imm) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_XORI s0 .x5 rs imm (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide)
    (step_OR s1 .x28 .x28 .x5 (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  refine ⟨s2, k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2),
    ⟨hp2, hcd2, hm2,
     ((reg_ne hr2 .x1 (by decide)).trans (reg_ne hr1 .x1 (by decide))).trans hx1_0,
     ((reg_ne hr2 .x10 (by decide)).trans (reg_ne hr1 .x10 (by decide))).trans hx10_0,
     ((reg_ne hr2 .x11 (by decide)).trans (reg_ne hr1 .x11 (by decide))).trans hx11_0⟩,
    by rw [hco2, hco1, CostVec.add_assoc]; rfl,
    fun r ⟨hn5, hn28⟩ => (reg_ne hr2 r hn28).trans (reg_ne hr1 r hn5), ?_⟩
  rw [reg_eq hr2, reg_ne hr1 .x28 (by decide), reg_eq hr1, or_eq_zero_iff, xor_eq_zero_iff]

private theorem exec_set_x12_ptr (payload : List Word) (pc specLen : Nat) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hs : specLen ≤ MAX_ARRAY_LEN) (himm : 8 * specLen < 2048) (hpc : pc < 1019)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.ADDI .x12 .x10 (BitVec.ofNat 12 (8 * specLen))))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 1) ∧
      s'.cost = s0.cost + {{ alu := 1, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * specLen) ∧
      (∀ r, r ≠ .x12 → s'.getReg r = s0.getReg r) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x12 .x10 (BitVec.ofNat 12 (8 * specLen)) (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  exact ⟨s1, k1Steps_one hs1,
    ⟨hp1, hcd1, hm1, (reg_ne hr1 .x1 (by decide)).trans hx1_0,
     (reg_ne hr1 .x10 (by decide)).trans hx10_0, (reg_ne hr1 .x11 (by decide)).trans hx11_0⟩,
    hco1, by rw [reg_eq hr1, hx10_0]; exact ptr_inBase_add specLen hs himm,
    fun r hr => reg_ne hr1 r hr⟩

private theorem exec_build_tag_setup (payload : List Word) (pc specLen : Nat) (fam cnt : BitVec 12) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hs : specLen ≤ MAX_ARRAY_LEN) (himm : 8 * specLen < 2048) (hpc : pc < 1013)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.ADDI .x12 .x10 (BitVec.ofNat 12 (8 * specLen)))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.ADDI .x14 .x0 fam)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.SLLI .x14 .x14 32#6)))
    (h4 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 3))) = some (encode (.SLLI .x5 .x21 16#6)))
    (h5 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 4))) = some (encode (.OR .x14 .x14 .x5)))
    (h6 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 5))) = some (encode (.ADDI .x14 .x14 cnt))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 6) ∧
      s'.cost = s0.cost + {{ alu := 6, mem := 0, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * specLen) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x14 → s'.getReg r = s0.getReg r) := by
  obtain ⟨s1, hst1, ha1, hco1, hx12_1, hr1⟩ := exec_set_x12_ptr payload pc specLen s0 ha0 hs himm (by omega) h1
  obtain ⟨hp1, hcd1, hm1, hx1_1, hx10_1, hx11_1⟩ := ha1
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI s1 .x14 .x0 fam (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI s2 .x14 .x14 32#6 (by rw [hcd2, hp2]; exact h3))
  rw [hp2, code_pc_add4 (pc + 2) (by omega)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide) (step_SLLI s3 .x5 .x21 16#6 (by rw [hcd3, hp3]; exact h4))
  rw [hp3, code_pc_add4 (pc + 3) (by omega)] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
  obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_OR s4 .x14 .x14 .x5 (by rw [hcd4, hp4]; exact h5))
  rw [hp4, code_pc_add4 (pc + 4) (by omega)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
  obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_reg (by decide) (step_ADDI s5 .x14 .x14 cnt (by rw [hcd5, hp5]; exact h6))
  rw [hp5, code_pc_add4 (pc + 5) (by omega)] at hp6; rw [hcd5] at hcd6; rw [hm5] at hm6
  have hpr : ∀ r, r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x14 → s6.getReg r = s0.getReg r := fun r ⟨h5, h12, h14⟩ =>
    (reg_ne hr6 r h14).trans ((reg_ne hr5 r h14).trans ((reg_ne hr4 r h5).trans
      ((reg_ne hr3 r h14).trans ((reg_ne hr2 r h14).trans (hr1 r h12)))))
  exact ⟨s6, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst1 (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) (k1Steps_one hs6),
    ⟨hp6, hcd6, hm6,
     (reg_ne hr6 .x1 (by decide)).trans ((reg_ne hr5 .x1 (by decide)).trans ((reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans hx1_1)))),
     (reg_ne hr6 .x10 (by decide)).trans ((reg_ne hr5 .x10 (by decide)).trans ((reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans hx10_1)))),
     (reg_ne hr6 .x11 (by decide)).trans ((reg_ne hr5 .x11 (by decide)).trans ((reg_ne hr4 .x11 (by decide)).trans ((reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans hx11_1))))⟩,
    by rw [hco6, hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl,
    (reg_ne hr6 .x12 (by decide)).trans ((reg_ne hr5 .x12 (by decide)).trans ((reg_ne hr4 .x12 (by decide)).trans ((reg_ne hr3 .x12 (by decide)).trans ((reg_ne hr2 .x12 (by decide)).trans hx12_1)))),
    hpr⟩

private theorem exec_slli6_or23_acc (payload : List Word) (pc idx : Nat) (vhi vlo : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hx6 : s0.getReg .x6 = vhi) (hx23 : s0.getReg .x23 = vlo)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN) (hpc : pc < 1014) (himm : 8 * idx < 2048)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.SLLI .x6 .x6 32#6)))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.OR .x6 .x6 .x23)))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h4 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 3))) = some (encode (.XOR .x5 .x5 .x6)))
    (h5 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 4))) = some (encode (.OR .x28 .x28 .x5))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 5) ∧
      s'.cost = s0.cost + {{ alu := 4, mem := 1, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[idx]'hidx = ((vhi <<< 32) ||| vlo)) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_SLLI s0 .x6 .x6 32#6 (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide) (step_OR s1 .x6 .x6 .x23 (by rw [hcd1, hp1]; exact h2))
  rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2; rw [hcd1] at hcd2; rw [hm1] at hm2
  have hx6_2 : s2.getReg .x6 = (vhi <<< 32) ||| vlo := by
    rw [reg_eq hr2, reg_eq hr1, hx6, (reg_ne hr1 .x23 (by decide)).trans hx23]; rfl
  have ha2 : K1At payload s2 (pc + 2) :=
    ⟨hp2, hcd2, hm2, ((reg_ne hr2 .x1 (by decide)).trans (reg_ne hr1 .x1 (by decide))).trans hx1_0,
     ((reg_ne hr2 .x10 (by decide)).trans (reg_ne hr1 .x10 (by decide))).trans hx10_0,
     ((reg_ne hr2 .x11 (by decide)).trans (reg_ne hr1 .x11 (by decide))).trans hx11_0⟩
  obtain ⟨s3, hst3, ha3, hco3, hr3, hacc3⟩ := exec_acc_reg payload (pc + 2) idx .x6 ((vhi <<< 32) ||| vlo) s2 ha2 (by decide) hx6_2 hidx hmax (by omega) himm h3 h4 h5
  refine ⟨s3, k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) hst3, ha3,
    by rw [hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl,
    fun r ⟨h5, h6, h28⟩ => (hr3 r ⟨h5, h28⟩).trans ((reg_ne hr2 r h6).trans (reg_ne hr1 r h6)), ?_⟩
  rw [hacc3, (reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide))]

private theorem exec_or67_acc (payload : List Word) (pc idx : Nat) (vhi vlo : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 pc) (hx6 : s0.getReg .x6 = vhi) (hx7 : s0.getReg .x7 = vlo)
    (hidx : idx < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN) (hpc : pc < 1015) (himm : 8 * idx < 2048)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.OR .x6 .x6 .x7)))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (h3 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 2))) = some (encode (.XOR .x5 .x5 .x6)))
    (h4 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 3))) = some (encode (.OR .x28 .x28 .x5))) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' (pc + 4) ∧
      s'.cost = s0.cost + {{ alu := 3, mem := 1, branch := 0, mulDiv := 0 }} ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (s'.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ payload[idx]'hidx = (vhi ||| vlo)) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_OR s0 .x6 .x6 .x7 (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have hx6_1 : s1.getReg .x6 = vhi ||| vlo := by rw [reg_eq hr1, hx6, hx7]
  have ha1 : K1At payload s1 (pc + 1) :=
    ⟨hp1, hcd1, hm1, (reg_ne hr1 .x1 (by decide)).trans hx1_0, (reg_ne hr1 .x10 (by decide)).trans hx10_0, (reg_ne hr1 .x11 (by decide)).trans hx11_0⟩
  obtain ⟨s2, hst2, ha2, hco2, hr2, hacc2⟩ := exec_acc_reg payload (pc + 1) idx .x6 (vhi ||| vlo) s1 ha1 (by decide) hx6_1 hidx hmax (by omega) himm h2 h3 h4
  refine ⟨s2, k1Steps_trans (k1Steps_one hs1) hst2, ha2,
    by rw [hco2, hco1]; simp [CostVec.add_assoc]; rfl,
    fun r ⟨h5, h6, h28⟩ => (hr2 r ⟨h5, h28⟩).trans (reg_ne hr1 r h6), ?_⟩
  rw [hacc2, reg_ne hr1 .x28 (by decide)]
""")

    # ------------------------------------------------------------------
    # Family 1: SumMod64 (`fam_sum` @ pc=33, len=57, specLen=28, prefixLen=54)
    # ------------------------------------------------------------------
    sum_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_single_hdr"] + block_checks["blk_sum_spec"]}
    sum_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_sum_code"] if idx >= 49}
    sum_tag = lib.make_family_tag(lib.FAM_SUM, 0, 9)
    pc_sum_tie = m["sum_tie"]
    pc_sum_setup = m["sum_setup"]
    pc_sum_jmp = m["sum_jmp"]
    alu_sum_tag = const_meta["ld_sum_tag"][0]
    alu_sum_act = const_meta["ld_sum_act"][0]
    parts.append(f"""
private theorem exec_fam_sum (payload : List Word) (hlen : payload.length = 57)
    (hmin1 : 1 ≤ (payload[2]'(by omega)).toNat)
    (hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_sum']})
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega)) :
    K1Halts s0 {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) (payload = posPayload1) := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_sum_spec payload (by omega) hmax s0 ha0
  refine k1Halts_pre (c1 := {{ alu := 800, mem := 180, branch := 230, mulDiv := 120 }}) hst1 hco1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ld_lt_rej payload {pc_sum_tie} 22 3 .x20 {br13(pc_sum_tie + 2, pc_rej)} s1 ha1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_sum_tie} hc{pc_sum_tie + 1} hc{pc_sum_tie + 2} (by decide) rfl
    (SoundPayloadWithCert payload) (payload = posPayload1)
    {{ alu := 790, mem := 175, branch := 225, mulDiv := 120 }} {{ alu := 800, mem := 180, branch := 230, mulDiv := 120 }}
    (fun h => by subst h; change (posPayload1[22]'(by decide)).toNat < 3; decide) ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s2 ha2 _ htie3 hr2
  obtain ⟨s3, hst3, ha3, hco3, _, hacc3⟩ := blk_sum_code payload (by omega) hmax s2 ha2
  obtain ⟨s4, hst4, ha4, hco4, hx12_4, hr4⟩ := exec_set_x12_ptr payload {pc_sum_setup} 28 s3 ha3 (by decide) (by decide) (by decide) hc{pc_sum_setup}
  obtain ⟨s5, hst5, ha5, hco5, hx14_5, hr5⟩ := {lift_for('ld_sum_tag')} payload s4 ha4 (by decide) (by decide) (by decide) (ld_sum_tag s4 ha4.1 ha4.2.1)
  obtain ⟨s6, hst6, ha6, hco6, hx15_6, hr6⟩ := {lift_for('ld_sum_act')} payload s5 ha5 (by decide) (by decide) (by decide) (ld_sum_act s5 ha5.1 ha5.2.1)
  obtain ⟨s7, hst7, ha7, hco7, hr7⟩ := exec_jal payload {pc_sum_jmp} {pc_tail} {j21(pc_sum_jmp, pc_tail)} s6 ha6 (by decide) hc{pc_sum_jmp} (by decide) rfl
  have hst_all : K1Steps s2 s7 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst3 hst4) hst5) hst6) hst7
  have hco_all : s7.cost = s2.cost + {{ alu := {block_costs['blk_sum_code'][0] + 1 + alu_sum_tag + alu_sum_act}, mem := {block_costs['blk_sum_code'][1]}, branch := 1, mulDiv := 0 }} := by
    rw [hco7, hco6, hco5, hco4, hco3]; simp [CostVec.add_assoc]; rfl
  have h28_7 : s7.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega) ∧ blk_sum_spec_OK payload (by omega) ∧ blk_sum_code_OK payload (by omega) := by
    rw [hr7 .x28, hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide), hacc3, hr2 .x28 (by decide), hacc1, h28_0, and_assoc]
  refine k1Halts_pre (c1 := {{ alu := 74 + {cert_magic_alu} + 3 * 54, mem := 28 + 54, branch := 51 + 54, mulDiv := 9 + 54 }}) hst_all hco_all ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_common_tail payload 28 54 2 0 4 1 0 0 1 0 1 0 0 0 {fmt_bv64(ACT_SUM)} {fmt_bv64(sum_tag)}
    (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s7 ha7 ((hr7 .x12).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4)))
    ((hr7 .x14).trans ((hr6 .x14 (by decide)).trans hx14_5)) ((hr7 .x15).trans hx15_6)
    (SoundPayloadWithCert payload) (payload = posPayload1)
  · intro h28 hct
    obtain ⟨hsh, hss, hsc⟩ := h28_7.mp h28
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='    ')}
{emit_unpack_blk_ok('hss', block_checks['blk_sum_spec'], indent='    ')}
{emit_unpack_blk_ok('hsc', block_checks['blk_sum_code'], indent='    ')}
    obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 28 54 2 0 4 1 0 0 1 0 1 0 0 0 {fmt_bv64(sum_tag)} (by omega) (by decide) (by decide) hct
    have hsp_drop := {build_drop_chain_expr(0, 28, sum_spec_pmap)}
    rw [List.drop_zero] at hsp_drop
    have hsp_dec : decodeSpecWirePrefix payload = some (sumSpec (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (tieOfWord (payload[22]'(by omega))) (BudgetFromWords (payload[23]'(by omega)) (payload[24]'(by omega)) (payload[25]'(by omega)) (payload[26]'(by omega)) (payload[27]'(by omega))), payload.drop 28) :=
      (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_sum _ _ _ _ _ _ _ _ (payload.drop 28) (by omega) hct.2.2.2.2.1)
    have hcd_drop := {build_drop_chain_expr(49, 54, sum_code_pmap)}
    have hunp : unpackInstWords (payload[48]'(by omega)).toNat (payload.drop 49) = some (sumWords, payload.drop 54) := by
      rw [hw_48, hcd_drop]; exact unpack_sum _
    exact soundPayloadWithCert_of_parts payload 28 54 _ sumWords _ hsp_dec hcb_dec (by omega) (by rw [hw_48]; decide) hunp
      (totalCorrect_pure_cost_mono (sum_totalCorrect _ _ _ _) hcb_val hdom)
      ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
      (sum_nonVacuous _ _ hmin1 hminmax hmax1024 _ _) (by omega) hmag
  · intro hpos; subst hpos
    have hsh_p : blk_single_hdr_OK posPayload1 (by decide) := by dsimp only [blk_single_hdr_OK]; decide
    have hss_p : blk_sum_spec_OK posPayload1 (by decide) := by dsimp only [blk_sum_spec_OK]; decide
    have hsc_p : blk_sum_code_OK posPayload1 (by decide) := by dsimp only [blk_sum_code_OK]; decide
    refine ⟨h28_7.mpr ⟨hsh_p, hss_p, hsc_p⟩, ?_⟩
    change CommonTailCond posPayload1 28 54 2 0 4 1 0 0 1 0 1 0 0 0 {fmt_bv64(sum_tag)} rfl (by decide) (by decide)
    exact ⟨by dsimp only [AxisCheckOK, AxisFromWords]; decide, by dsimp only [AxisCheckOK, AxisFromWords]; decide, by dsimp only [AxisCheckOK, AxisFromWords]; decide, by dsimp only [AxisCheckOK, AxisFromWords]; decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
""")

    # ------------------------------------------------------------------
    # Family 2: CountPred(op) (`fam_count` @ pc=111, len=61, specLen=32, prefixLen=58)
    # ------------------------------------------------------------------
    cnt_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_single_hdr"] + block_checks["blk_count_spec"]}
    cnt_spec_pmap[4] = "hw_4"
    cnt_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_count_code1"] + block_checks["blk_count_code2"] if idx >= 53}
    cnt_code_pmap[55] = "hw_55"
    pc_cnt_ot = m["count_op_tie"]
    pc_cnt_w55_chk = m["count_w55_chk"]
    pc_cnt_setup = m["count_setup"]
    pc_cnt_jmp = m["count_jmp"]
    cnt0_w5 = lib.target_count_words(0)[5]
    parts.append(f"""
private theorem exec_fam_count (payload : List Word) (hlen : payload.length = 61)
    (hmin1 : 1 ≤ (payload[2]'(by omega)).toNat)
    (hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_count']})
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega) ∧ payload[4]'(by omega) = 1#64) :
    K1Halts s0 {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) False := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_count_spec payload (by omega) hmax s0 ha0
  refine k1Halts_pre (c1 := {{ alu := 780, mem := 180, branch := 230, mulDiv := 120 }}) hst1 hco1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ld_lt_rej payload {pc_cnt_ot} 19 6 .x21 {br13(pc_cnt_ot + 2, pc_rej)} s1 ha1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_cnt_ot} hc{pc_cnt_ot + 1} hc{pc_cnt_ot + 2} (by decide) rfl
    (SoundPayloadWithCert payload) False
    {{ alu := 770, mem := 175, branch := 225, mulDiv := 120 }} {{ alu := 780, mem := 180, branch := 230, mulDiv := 120 }}
    False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s2 ha2 hx21_2 hop6 hr2
  apply exec_ld_lt_rej payload {pc_cnt_ot + 3} 26 3 .x20 {br13(pc_cnt_ot + 5, pc_rej)} s2 ha2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_cnt_ot + 3} hc{pc_cnt_ot + 4} hc{pc_cnt_ot + 5} (by decide) rfl
    (SoundPayloadWithCert payload) False
    {{ alu := 760, mem := 170, branch := 220, mulDiv := 120 }} {{ alu := 770, mem := 175, branch := 225, mulDiv := 120 }}
    False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s3 ha3 _ htie3 hr3
  obtain ⟨s4, hst4, ha4, hco4, hr4, hacc4⟩ := blk_count_code1 payload (by omega) hmax s3 ha3
  have hx21_4 : s4.getReg .x21 = payload[19]'(by omega) := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans hx21_2)
  obtain ⟨s5, hst5, ha5, hco5, hx23_5, hr5⟩ := exec_cmp_branch_count payload (payload[19]'(by omega)) s4 ha4 hx21_4 (by omega)
  obtain ⟨s6, hst6, ha6, hco6, hx6_6, hr6⟩ := {lift_for('ld_count_w55_hi')} payload s5 ha5 (by decide) (by decide) (by decide) (ld_count_w55_hi s5 ha5.1 ha5.2.1)
  obtain ⟨s7, hst7, ha7, hco7, hr7, hacc7⟩ := exec_slli6_or23_acc payload {pc_cnt_w55_chk} 55 {fmt_bv64(cnt0_w5)} _ s6 ha6 hx6_6 ((hr6 .x23 (by decide)).trans hx23_5) (by omega) hmax (by decide) (by decide) hc{pc_cnt_w55_chk} hc{pc_cnt_w55_chk + 1} hc{pc_cnt_w55_chk + 2} hc{pc_cnt_w55_chk + 3} hc{pc_cnt_w55_chk + 4}
  obtain ⟨s8, hst8, ha8, hco8, hr8, hacc8⟩ := blk_count_code2 payload (by omega) hmax s7 ha7
  obtain ⟨s9, hst9, ha9, hco9, hx12_9, hr9⟩ := exec_build_tag_setup payload {pc_cnt_setup} 32 4#12 10#12 s8 ha8 (by decide) (by decide) (by decide) hc{pc_cnt_setup} hc{pc_cnt_setup + 1} hc{pc_cnt_setup + 2} hc{pc_cnt_setup + 3} hc{pc_cnt_setup + 4} hc{pc_cnt_setup + 5}
  obtain ⟨s10, hst10, ha10, hco10, hx15_10, hr10⟩ := {lift_for('ld_count_act')} payload s9 ha9 (by decide) (by decide) (by decide) (ld_count_act s9 ha9.1 ha9.2.1)
  obtain ⟨s11, hst11, ha11, hco11, hr11⟩ := exec_jal payload {pc_cnt_jmp} {pc_tail} {j21(pc_cnt_jmp, pc_tail)} s10 ha10 (by decide) hc{pc_cnt_jmp} (by decide) rfl
  have hst_all : K1Steps s3 s11 :=
    k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst4 hst5) hst6) hst7) hst8) hst9) hst10) hst11
  have hco_le : s11.cost.le (s3.cost + {{ alu := 80, mem := 10, branch := 10, mulDiv := 0 }}) := by
    rw [hco11, hco10, hco9, hco8, hco7, hco6]
    have h1 := CostVec.add_le_add hco5 (CostVec.le_refl ({{ alu := 2 + 4 + {block_costs['blk_count_code2'][0]} + 6 + {const_meta['ld_count_act'][0]}, mem := 1 + {block_costs['blk_count_code2'][1]}, branch := 1, mulDiv := 0 }} : CostVec))
    rw [hco4] at h1; simp only [CostVec.add_assoc] at h1 ⊢
    exact CostVec.le_trans h1 (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
  have htail : K1Halts s11 {{ alu := 74 + {cert_magic_alu} + 3 * 58, mem := 28 + 58, branch := 51 + 58, mulDiv := 9 + 58 }} (SoundPayloadWithCert payload) False := by
    apply exec_common_tail payload 32 58 2 0 4 1 0 0 2 0 1 0 0 0 {fmt_bv64(ACT_COUNT)} (s11.getReg .x14)
      (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s11 ha11 ((hr11 .x12).trans ((hr10 .x12 (by decide)).trans hx12_9)) rfl ((hr11 .x15).trans hx15_10)
      (SoundPayloadWithCert payload) False
    · intro h28 hct
      rw [hr11 .x28, hr10 .x28 (by decide), hr9 .x28 (by decide), hacc8, hacc7, hr6 .x28 (by decide), hr5 .x28 (by decide), hacc4, hr3 .x28 (by decide), hr2 .x28 (by decide), hacc1, h28_0] at h28
      obtain ⟨⟨⟨⟨⟨hsh, hw_4⟩, hcs⟩, hcc1⟩, hw_55⟩, hcc2⟩ := h28
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='      ')}
{emit_unpack_blk_ok('hcs', block_checks['blk_count_spec'], indent='      ')}
{emit_unpack_blk_ok('hcc1', block_checks['blk_count_code1'], indent='      ')}
{emit_unpack_blk_ok('hcc2', block_checks['blk_count_code2'], indent='      ')}
      obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 32 58 2 0 4 1 0 0 2 0 1 0 0 0 _ (by omega) (by decide) (by decide) hct
      have hsp_drop := {build_drop_chain_expr(0, 32, cnt_spec_pmap)}
      rw [List.drop_zero] at hsp_drop
      have hsp_dec : decodeSpecWirePrefix payload = some (countSpec (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (cmpOfWord (payload[19]'(by omega))) (tieOfWord (payload[26]'(by omega))) (BudgetFromWords (payload[27]'(by omega)) (payload[28]'(by omega)) (payload[29]'(by omega)) (payload[30]'(by omega)) (payload[31]'(by omega))), payload.drop 32) :=
        (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_count _ _ _ _ _ _ _ _ _ (payload.drop 32) (by omega) (by omega) hct.2.2.2.2.1)
      have hcd_drop := {build_drop_chain_expr(53, 58, cnt_code_pmap)}
      have hunp : unpackInstWords (payload[52]'(by omega)).toNat (payload.drop 53) = some (countWords (cmpOfWord (payload[19]'(by omega))), payload.drop 58) := by
        rw [hw_52, hcd_drop]; exact unpack_count _ _
      exact soundPayloadWithCert_of_parts payload 32 58 _ (countWords _) _ hsp_dec hcb_dec (by omega) (by rw [hw_52]; decide) hunp
        (totalCorrect_pure_cost_mono (count_totalCorrect _ _ _ _ _) hcb_val hdom)
        ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
        (count_nonVacuous _ _ hmin1 hminmax hmax1024 _ _ _) (by omega) hmag
    · exact False.elim
  rcases hst_all with ⟨n0, hn0⟩; rcases htail with ⟨n1, sf, hn1, hpc, hcost, hacc, _⟩
  refine ⟨n0 + n1, sf, by rw [stepN_add, hn0]; exact hn1, hpc, ?_, hacc, False.elim⟩
  exact CostVec.le_trans hcost (CostVec.le_trans (CostVec.add_le_add hco_le (CostVec.le_refl _))
    (by simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
""")

    # ------------------------------------------------------------------
    # Family 3: Extremum Shared Prefix + Single (len=61) + Full (len=68)
    # ------------------------------------------------------------------
    ext_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_single_hdr"] + block_checks["blk_ext_spec"]}
    ext_spec_pmap[4] = "hw_4"
    ext_spec_pmap[24] = "hw_24"
    ext_spec_pmap[28] = "hw_28"
    ext_single_code_pmap = {57: "hw_57"}
    ext_full_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_ext_full_code1"] + block_checks["blk_ext_full_code2"] if idx >= 57}
    ext_full_code_pmap[60] = "hw_60"
    pc_ext_dir = m["ext_dir"]
    pc_ext_max = m["ext_is_max"]
    pc_ext_dd = m["ext_dir_done"]
    pc_ext_s_code = m["ext_single_code"]
    pc_ext_s_setup = m["ext_single_setup"]
    pc_ext_s_jmp = m["ext_single_jmp"]
    pc_ext_f_code = m["ext_full_code"]
    pc_ext_w7 = m["ext_w7_disp"]
    pc_ext_w7_min_l = m["ext_w7_min_l"]
    pc_ext_w7_max = m["ext_w7_max"]
    pc_ext_w7_max_l = m["ext_w7_max_l"]
    pc_ext_w7_chk = m["ext_w7_chk"]
    pc_ext_w60_chk = m["ext_w60_chk"]
    pc_ext_f_setup = m["ext_full_setup"]
    pc_ext_f_jmp = m["ext_full_jmp"]
    w7_sp = {k: lib.split_u32_lui_addi(v) for k, v in lib.TARGET_EXT_W7.items()}
    w7_lo12 = w7_sp[(False, False)][1]
    ext_f6 = lib.TARGET_EXT_FIXED[6]

    parts.append(f"""
private theorem exec_ext_prefix (payload : List Word) (hlen : 61 ≤ payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_ext_spec']})
    (P_acc P_exact : Prop) (remCost totCost : CostVec)
    (hex : P_exact → (payload[30]'(by omega)).toNat < 3)
    (hcont : ∀ (s' : MachineState) (isMax : Bool),
      K1At payload s' (if payload.length = 61 then {pc_ext_s_code} else {pc_ext_f_code}) →
      (payload[30]'(by omega)).toNat ≤ 2 →
      s'.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * 36) →
      s'.getReg .x13 = (if isMax then 2#64 else 1#64) →
      s'.getReg .x20 = payload[30]'(by omega) →
      s'.getReg .x14 = (((if isMax then 2#64 else 1#64) <<< 32) ||| (payload[30]'(by omega) <<< 16)) →
      (s'.getReg .x28 = 0#64 ↔
        s0.getReg .x28 = 0#64 ∧ blk_ext_spec_OK payload hlen ∧
        payload[24]'(by omega) = (if isMax then 7#64 else 4#64) ∧
        payload[28]'(by omega) = (if isMax then 4#64 else 7#64)) →
      K1Halts s' remCost P_acc P_exact)
    (hco_ok : ({{ alu := 120, mem := 30, branch := 30, mulDiv := 0 }} + remCost).le totCost)
    (hrej_ok : ({{ alu := 120, mem := 30, branch := 30, mulDiv := 0 }} : CostVec).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_ext_spec payload hlen hmax s0 ha0
  refine k1Halts_pre (c1 := {{ alu := 20, mem := 6, branch := 10, mulDiv := 0 }} + remCost) hst1 hco1 ?_
    (CostVec.le_trans (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) hco_ok)
  apply exec_ld_lt_rej payload {pc_ext_dir} 30 3 .x20 {br13(pc_ext_dir + 2, pc_rej)} s1 ha1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_ext_dir} hc{pc_ext_dir + 1} hc{pc_ext_dir + 2} (by decide) rfl
    P_acc P_exact ({{ alu := 18, mem := 4, branch := 8, mulDiv := 0 }} + remCost) ({{ alu := 20, mem := 6, branch := 10, mulDiv := 0 }} + remCost)
    hex ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩) (costVec_le_add_right ⟨by decide, by decide, by decide, by decide⟩)
  intro s2 ha2 hx20_2 htie3 hr2
  obtain ⟨s3, hst3, ha3, hco3, hx21_3, hr3⟩ := exec_ld_in payload {pc_ext_dir + 3} 24 .x21 s2 ha2 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_ext_dir + 3}
  obtain ⟨s4, hst4, ha4, hco4, hx22_4, hr4⟩ := exec_ld_in payload {pc_ext_dir + 4} 28 .x22 s3 ha3 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_ext_dir + 4}
  obtain ⟨hp4, hcd4, hm4, hx1_4, hx10_4, hx11_4⟩ := ha4
  obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI s4 .x5 .x0 4#12 (by rw [hcd4, hp4]; exact hc{pc_ext_dir + 5}))
  rw [hp4, code_pc_add4 {pc_ext_dir + 5} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
  have h5_5 : s5.getReg .x5 = 4#64 := by rw [reg_eq hr5, MachineState.getReg_x0]; rfl
  have h5_21 : s5.getReg .x21 = payload[24]'(by omega) := (reg_ne hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans hx21_3)
  have h5_22 : s5.getReg .x22 = payload[28]'(by omega) := (reg_ne hr5 .x22 (by decide)).trans hx22_4
  have h5_20 : s5.getReg .x20 = payload[30]'(by omega) := (reg_ne hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans hx20_2))
  have h5_28 : s5.getReg .x28 = s1.getReg .x28 := (reg_ne hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans (hr2 .x28 (by decide))))
  have hbr_max : s5.pc + BitVec.signExtend 64 {br13(pc_ext_dir + 6, pc_ext_max)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ext_max}) := by rw [hp5]; rfl
  obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_pc (step_BNE s5 .x21 .x5 {br13(pc_ext_dir + 6, pc_ext_max)} (by rw [hcd5, hp5]; exact hc{pc_ext_dir + 6}) (by decide) (fun _ => by rw [hbr_max]; exact isAlignedPC_code {pc_ext_max} (by decide)))
  rw [hcd5] at hcd6; rw [hm5] at hm6
  -- Shared finish at ext_dir_done (pc={pc_ext_dd})
  have hfinish : ∀ (sd : MachineState) (isMax : Bool),
      K1At payload sd {pc_ext_dd} →
      sd.getReg .x13 = (if isMax then 2#64 else 1#64) →
      sd.getReg .x20 = payload[30]'(by omega) →
      (sd.getReg .x28 = 0#64 ↔ s0.getReg .x28 = 0#64 ∧ blk_ext_spec_OK payload hlen ∧
        payload[24]'(by omega) = (if isMax then 7#64 else 4#64) ∧ payload[28]'(by omega) = (if isMax then 4#64 else 7#64)) →
      K1Halts sd ({{ alu := 6, mem := 0, branch := 2, mulDiv := 0 }} + remCost) P_acc P_exact := by
    intro sd isMax had h13d h20d h28d
    obtain ⟨sd1, hsd1, had1, hcod1, hx12d1, hrd1⟩ := exec_set_x12_ptr payload {pc_ext_dd} 36 sd had (by decide) (by decide) (by decide) hc{pc_ext_dd}
    obtain ⟨hpd1, hcdd1, hmd1, hx1d1, hx10d1, hx11d1⟩ := had1
    obtain ⟨sd2, hsd2, hpd2, hcdd2, hmd2, hcod2, hrd2⟩ := mk_step_reg (by decide) (step_SLLI sd1 .x14 .x13 32#6 (by rw [hcdd1, hpd1]; exact hc{pc_ext_dd + 1}))
    rw [hpd1, code_pc_add4 {pc_ext_dd + 1} (by decide)] at hpd2; rw [hcdd1] at hcdd2; rw [hmd1] at hmd2
    obtain ⟨sd3, hsd3, hpd3, hcdd3, hmd3, hcod3, hrd3⟩ := mk_step_reg (by decide) (step_SLLI sd2 .x5 .x20 16#6 (by rw [hcdd2, hpd2]; exact hc{pc_ext_dd + 2}))
    rw [hpd2, code_pc_add4 {pc_ext_dd + 2} (by decide)] at hpd3; rw [hcdd2] at hcdd3; rw [hmd2] at hmd3
    obtain ⟨sd4, hsd4, hpd4, hcdd4, hmd4, hcod4, hrd4⟩ := mk_step_reg (by decide) (step_OR sd3 .x14 .x14 .x5 (by rw [hcdd3, hpd3]; exact hc{pc_ext_dd + 3}))
    rw [hpd3, code_pc_add4 {pc_ext_dd + 3} (by decide)] at hpd4; rw [hcdd3] at hcdd4; rw [hmd3] at hmd4
    obtain ⟨sd5, hsd5, hpd5, hcdd5, hmd5, hcod5, hrd5⟩ := mk_step_reg (by decide) (step_ADDI sd4 .x5 .x0 61#12 (by rw [hcdd4, hpd4]; exact hc{pc_ext_dd + 4}))
    rw [hpd4, code_pc_add4 {pc_ext_dd + 4} (by decide)] at hpd5; rw [hcdd4] at hcdd5; rw [hmd4] at hmd5
    have hbr_f : sd5.pc + BitVec.signExtend 64 {br13(pc_ext_dd + 5, pc_ext_f_code)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ext_f_code}) := by rw [hpd5]; rfl
    obtain ⟨sd6, hsd6, hpd6, hcdd6, hmd6, hcod6, hrd6⟩ := mk_step_pc (step_BNE sd5 .x11 .x5 {br13(pc_ext_dd + 5, pc_ext_f_code)} (by rw [hcdd5, hpd5]; exact hc{pc_ext_dd + 5}) (by decide) (fun _ => by rw [hbr_f]; exact isAlignedPC_code {pc_ext_f_code} (by decide)))
    rw [hcdd5] at hcdd6; rw [hmd5] at hmd6
    have hpr_d5 : ∀ r, r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x14 → sd5.getReg r = sd.getReg r := fun r ⟨h5, h12, h14⟩ =>
      (reg_ne hrd5 r h5).trans ((reg_ne hrd4 r h14).trans ((reg_ne hrd3 r h5).trans ((reg_ne hrd2 r h14).trans (hrd1 r h12))))
    have hd5_11 : sd5.getReg .x11 = BitVec.ofNat 64 payload.length := (hpr_d5 .x11 (by decide)).trans had.2.2.2.2.2
    have hd5_5 : sd5.getReg .x5 = BitVec.ofNat 64 61 := by rw [reg_eq hrd5, MachineState.getReg_x0]; rfl
    have hpc6' : sd6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (if payload.length = 61 then {pc_ext_s_code} else {pc_ext_f_code})) := by
      rw [hd5_11, hd5_5] at hpd6
      by_cases h61 : payload.length = 61
      · simp only [h61, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpd6 ⊢; rw [hpd6, hpd5]; rfl
      · have hne : (BitVec.ofNat 64 payload.length != BitVec.ofNat 64 61) = true := by
          simp only [bne]; rw [beq_false_of_ne]; rfl
          intro heq
          have hma : MAX_ARRAY_LEN = 1024 := rfl
          have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : payload.length < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 61 < 2 ^ 64)] at ht; exact h61 ht
        simp only [h61, ↓reduceIte, hne, hbr_f] at hpd6 ⊢; exact hpd6
    have had6 : K1At payload sd6 (if payload.length = 61 then {pc_ext_s_code} else {pc_ext_f_code}) :=
      ⟨hpc6', hcdd6, hmd6, (hrd6 .x1).trans ((hpr_d5 .x1 (by decide)).trans had.2.2.2.1),
       (hrd6 .x10).trans ((hpr_d5 .x10 (by decide)).trans had.2.2.2.2.1), (hrd6 .x11).trans hd5_11⟩
    have hd6_14 : sd6.getReg .x14 = (((if isMax then 2#64 else 1#64) <<< 32) ||| (payload[30]'(by omega) <<< 16)) := by
      rw [hrd6 .x14, reg_ne hrd5 .x14 (by decide), reg_eq hrd4, reg_ne hrd3 .x14 (by decide), reg_eq hrd2,
          hrd1 .x13 (by decide), h13d, reg_eq hrd3, reg_ne hrd2 .x20 (by decide), hrd1 .x20 (by decide), h20d]; rfl
    have hst_d : K1Steps sd sd6 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hsd1 (k1Steps_one hsd2)) (k1Steps_one hsd3)) (k1Steps_one hsd4)) (k1Steps_one hsd5)) (k1Steps_one hsd6)
    have hco_d : sd6.cost = sd.cost + {{ alu := 5, mem := 0, branch := 1, mulDiv := 0 }} := by
      rw [hcod6, hcod5, hcod4, hcod3, hcod2, hcod1]; simp [CostVec.add_assoc]; rfl
    refine k1Halts_pre (c1 := remCost) hst_d hco_d ?_ (CostVec.add_le_add ⟨by decide, by decide, by decide, by decide⟩ (CostVec.le_refl _))
    exact hcont sd6 isMax had6 (by omega)
      ((hrd6 .x12).trans ((reg_ne hrd5 .x12 (by decide)).trans ((reg_ne hrd4 .x12 (by decide)).trans ((reg_ne hrd3 .x12 (by decide)).trans ((reg_ne hrd2 .x12 (by decide)).trans hx12d1)))))
      ((hrd6 .x13).trans ((hpr_d5 .x13 (by decide)).trans h13d))
      ((hrd6 .x20).trans ((hpr_d5 .x20 (by decide)).trans h20d))
      hd6_14 (by rw [hrd6 .x28, hpr_d5 .x28 (by decide)]; exact h28d)
  by_cases h24 : payload[24]'(by omega) = 4#64
  · -- Min path (isMax = false)
    rw [h5_21, h5_5, h24, bne_self_eq_false] at hp6; simp only [Bool.false_eq_true, ↓reduceIte] at hp6
    rw [hp5, code_pc_add4 {pc_ext_dir + 6} (by decide)] at hp6
    have ha6 : K1At payload s6 {pc_ext_dir + 7} :=
      ⟨hp6, hcd6, hm6, (hr6 .x1).trans ((reg_ne hr5 .x1 (by decide)).trans hx1_4),
       (hr6 .x10).trans ((reg_ne hr5 .x10 (by decide)).trans hx10_4), (hr6 .x11).trans ((reg_ne hr5 .x11 (by decide)).trans hx11_4)⟩
    obtain ⟨s7, hst7, ha7, hco7, hr7, hacc7⟩ := exec_xori_or28 payload {pc_ext_dir + 7} .x22 7#12 s6 ha6 (by decide) hc{pc_ext_dir + 7} hc{pc_ext_dir + 8}
    obtain ⟨hp7, hcd7, hm7, hx1_7, hx10_7, hx11_7⟩ := ha7
    obtain ⟨s8, hs8, hp8, hcd8, hm8, hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x13 .x0 1#12 (by rw [hcd7, hp7]; exact hc{pc_ext_dir + 9}))
    rw [hp7, code_pc_add4 {pc_ext_dir + 9} (by decide)] at hp8; rw [hcd7] at hcd8; rw [hm7] at hm8
    have ha8 : K1At payload s8 {pc_ext_dir + 10} :=
      ⟨hp8, hcd8, hm8, (reg_ne hr8 .x1 (by decide)).trans hx1_7, (reg_ne hr8 .x10 (by decide)).trans hx10_7, (reg_ne hr8 .x11 (by decide)).trans hx11_7⟩
    obtain ⟨s9, hst9, ha9, hco9, hr9⟩ := exec_jal payload {pc_ext_dir + 10} {pc_ext_dd} {j21(pc_ext_dir + 10, pc_ext_dd)} s8 ha8 (by decide) hc{pc_ext_dir + 10} (by decide) rfl
    have hst_m : K1Steps s2 s9 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst3 hst4) (k1Steps_one hs5)) (k1Steps_one hs6)) hst7) (k1Steps_one hs8)) hst9
    have hco_m : s9.cost = s2.cost + {{ alu := 4, mem := 2, branch := 2, mulDiv := 0 }} := by rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3]; simp [CostVec.add_assoc]; rfl
    refine k1Halts_pre (c1 := {{ alu := 6, mem := 0, branch := 2, mulDiv := 0 }} + remCost) hst_m hco_m ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    apply hfinish s9 false ha9
      (by rw [hr9 .x13, reg_eq hr8, MachineState.getReg_x0]; rfl)
      ((hr9 .x20).trans ((reg_ne hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20).trans h5_20))))
    rw [hr9 .x28, reg_ne hr8 .x28 (by decide), hacc7, hr6 .x28, h5_28, hacc1, hr6 .x22, h5_22]
    simp only [Bool.false_eq_true, ↓reduceIte, h24, true_and, and_assoc]; rfl
  · -- Max path (isMax = true)
    have hne : (payload[24]'(by omega) != 4#64) = true := by simp [bne, beq_false_of_ne h24]
    rw [h5_21, h5_5, hne] at hp6; simp only [↓reduceIte, hbr_max] at hp6
    have ha6 : K1At payload s6 {pc_ext_max} :=
      ⟨hp6, hcd6, hm6, (hr6 .x1).trans ((reg_ne hr5 .x1 (by decide)).trans hx1_4),
       (hr6 .x10).trans ((reg_ne hr5 .x10 (by decide)).trans hx10_4), (hr6 .x11).trans ((reg_ne hr5 .x11 (by decide)).trans hx11_4)⟩
    obtain ⟨s7, hst7, ha7, hco7, hr7, hacc7⟩ := exec_xori_or28 payload {pc_ext_max} .x21 7#12 s6 ha6 (by decide) hc{pc_ext_max} hc{pc_ext_max + 1}
    obtain ⟨s8, hst8, ha8, hco8, hr8, hacc8⟩ := exec_xori_or28 payload {pc_ext_max + 2} .x22 4#12 s7 ha7 (by decide) hc{pc_ext_max + 2} hc{pc_ext_max + 3}
    obtain ⟨hp8, hcd8, hm8, hx1_8, hx10_8, hx11_8⟩ := ha8
    obtain ⟨s9, hs9, hp9, hcd9, hm9, hco9, hr9⟩ := mk_step_reg (by decide) (step_ADDI s8 .x13 .x0 2#12 (by rw [hcd8, hp8]; exact hc{pc_ext_max + 4}))
    rw [hp8, code_pc_add4 {pc_ext_max + 4} (by decide)] at hp9; rw [hcd8] at hcd9; rw [hm8] at hm9
    have ha9 : K1At payload s9 {pc_ext_dd} :=
      ⟨hp9, hcd9, hm9, (reg_ne hr9 .x1 (by decide)).trans hx1_8, (reg_ne hr9 .x10 (by decide)).trans hx10_8, (reg_ne hr9 .x11 (by decide)).trans hx11_8⟩
    have hst_m : K1Steps s2 s9 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs5 |> k1Steps_trans (k1Steps_trans hst3 hst4)) (k1Steps_one hs6)) hst7) hst8) (k1Steps_one hs9)) (k1Steps_refl s9)
    have hco_m : s9.cost = s2.cost + {{ alu := 6, mem := 2, branch := 1, mulDiv := 0 }} := by rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3]; simp [CostVec.add_assoc]; rfl
    refine k1Halts_pre (c1 := {{ alu := 6, mem := 0, branch := 2, mulDiv := 0 }} + remCost) hst_m hco_m ?_ (costVec_add_le_add_left_const ⟨by decide, by decide, by decide, by decide⟩)
    apply hfinish s9 true ha9
      (by rw [reg_eq hr9, MachineState.getReg_x0]; rfl)
      ((reg_ne hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20).trans h5_20))))
    rw [reg_ne hr9 .x28 (by decide), hacc8, hacc7, hr7 .x22 (by decide), hr6 .x28, h5_28, hacc1, hr6 .x21, h5_21, hr6 .x22, h5_22]
    simp only [↓reduceIte, and_assoc]; rfl

private theorem exec_fam_ext_single (payload : List Word) (hlen : payload.length = 61)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_ext_single_pre']})
    (hx18 : s0.getReg .x18 = payload[2]'(by omega)) (hx19 : s0.getReg .x19 = payload[3]'(by omega))
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega))
    (hw4 : payload[4]'(by omega) = 0#64) :
    K1Halts s0 {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) (payload = posPayload2) := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, hr1, hacc1⟩ := exec_xori_or28 payload {m['fam_ext_single_pre']} .x18 1#12 s0 ha0 (by decide) hc{m['fam_ext_single_pre']} hc{m['fam_ext_single_pre'] + 1}
  obtain ⟨s2, hst2, ha2, hco2, hr2, hacc2⟩ := exec_xori_or28 payload {m['fam_ext_single_pre'] + 2} .x19 1#12 s1 ha1 (by decide) hc{m['fam_ext_single_pre'] + 2} hc{m['fam_ext_single_pre'] + 3}
  obtain ⟨s3, hst3, ha3, hco3, hr3⟩ := exec_jal payload {m['fam_ext_single_pre'] + 4} {m['fam_ext_spec']} {j21(m['fam_ext_single_pre'] + 4, m['fam_ext_spec'])} s2 ha2 (by decide) hc{m['fam_ext_single_pre'] + 4} (by decide) rfl
  have hst_pre : K1Steps s0 s3 := k1Steps_trans (k1Steps_trans hst1 hst2) hst3
  have hco_pre : s3.cost = s0.cost + {{ alu := 4, mem := 0, branch := 1, mulDiv := 0 }} := by rw [hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
  have h28_3 : s3.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega) ∧ payload[2]'(by omega) = 1#64 ∧ payload[3]'(by omega) = 1#64 := by
    rw [hr3 .x28, hacc2, hacc1, hr1 .x19 (by decide), hx18, hx19, h28_0, and_assoc]; rfl
  refine k1Halts_pre (c1 := {{ alu := 880, mem := 200, branch := 245, mulDiv := 120 }}) hst_pre hco_pre ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ext_prefix payload (by omega) hmax s3 ha3 (SoundPayloadWithCert payload) (payload = posPayload2)
    {{ alu := 740, mem := 165, branch := 210, mulDiv := 120 }} {{ alu := 880, mem := 200, branch := 245, mulDiv := 120 }}
    (fun h => by subst h; change (posPayload2[30]'(by decide)).toNat < 3; decide) ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s4 isMax ha4 htie hx12_4 _ _ hx14_4 h28_4
  simp only [hlen, ↓reduceIte] at ha4
  obtain ⟨s5, hst5, ha5, hco5, hr5, hacc5⟩ := blk_ext_single_code payload (by omega) hmax s4 ha4
  obtain ⟨hp5, hcd5, hm5, hx1_5, hx10_5, hx11_5⟩ := ha5
  obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_reg (by decide) (step_ADDI s5 .x14 .x14 2#12 (by rw [hcd5, hp5]; exact hc{pc_ext_s_setup}))
  rw [hp5, code_pc_add4 {pc_ext_s_setup} (by decide)] at hp6; rw [hcd5] at hcd6; rw [hm5] at hm6
  have ha6 : K1At payload s6 {pc_ext_s_setup + 1} := ⟨hp6, hcd6, hm6, (reg_ne hr6 .x1 (by decide)).trans hx1_5, (reg_ne hr6 .x10 (by decide)).trans hx10_5, (reg_ne hr6 .x11 (by decide)).trans hx11_5⟩
  obtain ⟨s7, hst7, ha7, hco7, hx15_7, hr7⟩ := {lift_for('ld_ext_single_act')} payload s6 ha6 (by decide) (by decide) (by decide) (ld_ext_single_act s6 ha6.1 ha6.2.1)
  obtain ⟨s8, hst8, ha8, hco8, hr8⟩ := exec_jal payload {pc_ext_s_jmp} {pc_tail} {j21(pc_ext_s_jmp, pc_tail)} s7 ha7 (by decide) hc{pc_ext_s_jmp} (by decide) rfl
  have hst_s : K1Steps s4 s8 := k1Steps_trans (k1Steps_trans (k1Steps_trans hst5 (k1Steps_one hs6)) hst7) hst8
  have hco_s : s8.cost = s4.cost + {{ alu := {block_costs['blk_ext_single_code'][0] + 1 + const_meta['ld_ext_single_act'][0]}, mem := {block_costs['blk_ext_single_code'][1]}, branch := 1, mulDiv := 0 }} := by
    rw [hco8, hco7, hco6, hco5]; simp [CostVec.add_assoc]; rfl
  have h8_14 : s8.getReg .x14 = (((if isMax then 2#64 else 1#64) <<< 32) ||| (payload[30]'(by omega) <<< 16)) + 2#64 := by
    rw [hr8 .x14, hr7 .x14 (by decide), reg_eq hr6, hr5 .x14 (by decide), hx14_4]; rfl
  have h28_8 : s8.getReg .x28 = 0#64 ↔ (blk_single_hdr_OK payload (by omega) ∧ payload[2]'(by omega) = 1#64 ∧ payload[3]'(by omega) = 1#64) ∧ blk_ext_spec_OK payload (by omega) ∧ payload[24]'(by omega) = (if isMax then 7#64 else 4#64) ∧ payload[28]'(by omega) = (if isMax then 4#64 else 7#64) ∧ blk_ext_single_code_OK payload (by omega) := by
    rw [hr8 .x28, hr7 .x28 (by decide), reg_ne hr6 .x28 (by decide), hacc5, h28_4, h28_3]
    constructor
    · rintro ⟨⟨⟨hsh, hw2, hw3⟩, hes, h24, h28⟩, hec⟩; exact ⟨⟨hsh, hw2, hw3⟩, hes, h24, h28, hec⟩
    · rintro ⟨⟨hsh, hw2, hw3⟩, hes, h24, h28, hec⟩; exact ⟨⟨⟨hsh, hw2, hw3⟩, hes, h24, h28⟩, hec⟩
  refine k1Halts_pre (c1 := {{ alu := 74 + {cert_magic_alu} + 3 * 58, mem := 28 + 58, branch := 51 + 58, mulDiv := 9 + 58 }}) hst_s hco_s ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_common_tail payload 36 58 0 0 1 0 0 0 0 0 1 0 0 0 {fmt_bv64(ACT_EXT_SINGLE)} (s8.getReg .x14)
    (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s8 ha8 ((hr8 .x12).trans ((hr7 .x12 (by decide)).trans ((reg_ne hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4)))) rfl ((hr8 .x15).trans hx15_7)
    (SoundPayloadWithCert payload) (payload = posPayload2)
  · intro h28 hct
    obtain ⟨⟨hsh, hw2_1, hw3_1⟩, hes, hw_24, hw_28, hec⟩ := h28_8.mp h28
    have hw_4 := hw4
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='    ')}
{emit_unpack_blk_ok('hes', block_checks['blk_ext_spec'], indent='    ')}
{emit_unpack_blk_ok('hec', block_checks['blk_ext_single_code'], indent='    ')}
    obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 36 58 0 0 1 0 0 0 0 0 1 0 0 0 _ (by omega) (by decide) (by decide) hct
    have hsp_drop := {build_drop_chain_expr(0, 36, {**ext_spec_pmap, 2: 'hw2_1', 3: 'hw3_1'})}
    rw [List.drop_zero] at hsp_drop
    have hsp_dec : decodeSpecWirePrefix payload = some (extremumSpec isMax 1 1 (tieOfWord (payload[30]'(by omega))) (BudgetFromWords (payload[31]'(by omega)) (payload[32]'(by omega)) (payload[33]'(by omega)) (payload[34]'(by omega)) (payload[35]'(by omega))), payload.drop 36) :=
      (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_extremum isMax 1#64 1#64 (payload[30]'(by omega)) (payload[31]'(by omega)) (payload[32]'(by omega)) (payload[33]'(by omega)) (payload[34]'(by omega)) (payload[35]'(by omega)) (payload.drop 36) htie hct.2.2.2.2.1)
    have hcd_drop := {build_drop_chain_expr(57, 58, ext_single_code_pmap)}
    have hunp : unpackInstWords (payload[56]'(by omega)).toNat (payload.drop 57) = some (extremumSingleWords, payload.drop 58) := by
      rw [hw_56, hcd_drop]; exact unpack_ext_single _
    exact soundPayloadWithCert_of_parts payload 36 58 _ extremumSingleWords _ hsp_dec hcb_dec (by omega) (by rw [hw_56]; decide) hunp
      (totalCorrect_pure_cost_mono (extremumSingle_totalCorrect isMax _ _) hcb_val hdom)
      ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
      (extremum_nonVacuous isMax 1 1 (by decide) (by decide) (by decide) _ _) (by omega) hmag
  · intro hpos; subst hpos
    have hf : isMax = false := hism.mpr rfl
    subst hf; rw [h8_14]
    have hsh_p : blk_single_hdr_OK posPayload2 (by decide) := by dsimp only [blk_single_hdr_OK]; decide
    have hes_p : blk_ext_spec_OK posPayload2 (by decide) := by dsimp only [blk_ext_spec_OK]; decide
    have hec_p : blk_ext_single_code_OK posPayload2 (by decide) := by dsimp only [blk_ext_single_code_OK]; decide
    refine ⟨h28_8.mpr ⟨⟨hsh_p, rfl, rfl⟩, hes_p, rfl, rfl, hec_p⟩, ?_⟩
    change CommonTailCond posPayload2 36 58 0 0 1 0 0 0 0 0 1 0 0 0 _ rfl (by decide) (by decide)
    exact ⟨by dsimp only [AxisCheckOK, AxisFromWords]; decide, by dsimp only [AxisCheckOK, AxisFromWords]; decide, by dsimp only [AxisCheckOK, AxisFromWords]; decide, by dsimp only [AxisCheckOK, AxisFromWords]; decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, by change posPayload2[58 + 1]'(by decide) = (((if false = true then 2#64 else 1#64) <<< 32) ||| (posPayload2[30]'(by decide) <<< 16)) + 2#64; decide, rfl⟩
""")

    # Thread `(isMax = false ↔ payload[24] = 4#64)` through `exec_ext_prefix`:
    parts[-1] = parts[-1].replace(
        "      s'.getReg .x20 = payload[30]'(by omega) →",
        "      s'.getReg .x20 = payload[30]'(by omega) →\n      (isMax = false ↔ payload[24]'(by omega) = 4#64) →",
    ).replace(
        "      ((hrd6 .x20).trans ((hpr_d5 .x20 (by decide)).trans h20d))",
        "      ((hrd6 .x20).trans ((hpr_d5 .x20 (by decide)).trans h20d))\n      hismd",
    ).replace(
        "      sd.getReg .x20 = payload[30]'(by omega) →",
        "      sd.getReg .x20 = payload[30]'(by omega) →\n      (isMax = false ↔ payload[24]'(by omega) = 4#64) →",
    ).replace(
        "    intro sd isMax had h13d h20d h28d",
        "    intro sd isMax had h13d h20d hismd h28d",
    ).replace(
        "      ((hr9 .x20).trans ((reg_ne hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20).trans h5_20))))\n    rw [hr9 .x28",
        "      ((hr9 .x20).trans ((reg_ne hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20).trans h5_20))))\n      ⟨fun _ => h24, fun _ => rfl⟩\n    rw [hr9 .x28",
    ).replace(
        "      ((reg_ne hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20).trans h5_20))))\n    rw [reg_ne hr9 .x28",
        "      ((reg_ne hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20).trans h5_20))))\n      ⟨fun h => absurd h (by decide), fun h => absurd h h24⟩\n    rw [reg_ne hr9 .x28",
    ).replace(
        "  intro s4 isMax ha4 htie hx12_4 _ _ hx14_4 h28_4",
        "  intro s4 isMax ha4 htie hx12_4 _ _ hism hx14_4 h28_4",
    )

    # Extremum w7 dispatch helper + exec_fam_ext_full (len=68, specLen=36, prefixLen=65)
    parts.append(f"""
private theorem exec_ext_w7_disp (payload : List Word) (isMax : Bool) (tieW : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 {pc_ext_w7}) (h13 : s0.getReg .x13 = (if isMax then 2#64 else 1#64))
    (h20 : s0.getReg .x20 = tieW) (htie : tieW.toNat ≤ 2) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' {pc_ext_w7_chk + 2} ∧
      s'.cost.le (s0.cost + {{ alu := 6, mem := 0, branch := 3, mulDiv := 0 }}) ∧
      s'.getReg .x6 = (BitVec.zeroExtend 64 (encode (extremumW7Instr isMax (tieOfWord tieW == .largest))) <<< 32) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x23 → s'.getReg r = s0.getReg r) := by
  have htail : ∀ (sd : MachineState) (hi20 : BitVec 20),
      K1At payload sd {pc_ext_w7_chk} →
      sd.getReg .x23 = immU64 hi20 →
      ((immU64 hi20 + BitVec.signExtend 64 {lib.fmt_bv(12, w7_lo12)}) <<< 32) =
        (BitVec.zeroExtend 64 (encode (extremumW7Instr isMax (tieOfWord tieW == .largest))) <<< 32) →
      ∃ sf, K1Steps sd sf ∧ K1At payload sf {pc_ext_w7_chk + 2} ∧
        sf.cost = sd.cost + {{ alu := 2, mem := 0, branch := 0, mulDiv := 0 }} ∧
        sf.getReg .x6 = (BitVec.zeroExtend 64 (encode (extremumW7Instr isMax (tieOfWord tieW == .largest))) <<< 32) ∧
        (∀ r, r ≠ .x6 ∧ r ≠ .x23 → sf.getReg r = sd.getReg r) := by
    intro sd hi20 had h23d hveq
    obtain ⟨hpd, hcdd, hmd, hx1d, hx10d, hx11d⟩ := had
    obtain ⟨st1, hst1, hpt1, hcdt1, hmt1, hcot1, hrt1⟩ := mk_step_reg (by decide) (step_ADDI sd .x23 .x23 {lib.fmt_bv(12, w7_lo12)} (by rw [hcdd, hpd]; exact hc{pc_ext_w7_chk}))
    rw [hpd, code_pc_add4 {pc_ext_w7_chk} (by decide)] at hpt1; rw [hcdd] at hcdt1; rw [hmd] at hmt1
    obtain ⟨st2, hst2, hpt2, hcdt2, hmt2, hcot2, hrt2⟩ := mk_step_reg (by decide) (step_SLLI st1 .x6 .x23 32#6 (by rw [hcdt1, hpt1]; exact hc{pc_ext_w7_chk + 1}))
    rw [hpt1, code_pc_add4 {pc_ext_w7_chk + 1} (by decide)] at hpt2; rw [hcdt1] at hcdt2; rw [hmt1] at hmt2
    exact ⟨st2, k1Steps_trans (k1Steps_one hst1) (k1Steps_one hst2),
      ⟨hpt2, hcdt2, hmt2, ((reg_ne hrt2 .x1 (by decide)).trans (reg_ne hrt1 .x1 (by decide))).trans hx1d,
       ((reg_ne hrt2 .x10 (by decide)).trans (reg_ne hrt1 .x10 (by decide))).trans hx10d,
       ((reg_ne hrt2 .x11 (by decide)).trans (reg_ne hrt1 .x11 (by decide))).trans hx11d⟩,
      by rw [hcot2, hcot1, CostVec.add_assoc]; rfl,
      by rw [reg_eq hrt2, reg_eq hrt1, h23d]; exact hveq,
      fun r ⟨h6, h23⟩ => (reg_ne hrt2 r h6).trans (reg_ne hrt1 r h23)⟩
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 2#12 (by rw [hcd0, hp0]; exact hc{pc_ext_w7}))
  rw [hp0, code_pc_add4 {pc_ext_w7} (by decide)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have h1_5 : s1.getReg .x5 = 2#64 := by rw [reg_eq hr1, MachineState.getReg_x0]; rfl
  have h1_13 : s1.getReg .x13 = (if isMax then 2#64 else 1#64) := (reg_ne hr1 .x13 (by decide)).trans h13
  have h1_20 : s1.getReg .x20 = tieW := (reg_ne hr1 .x20 (by decide)).trans h20
  have hbr_max : s1.pc + BitVec.signExtend 64 {br13(pc_ext_w7 + 1, pc_ext_w7_max)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ext_w7_max}) := by rw [hp1]; rfl
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_pc (step_BEQ s1 .x13 .x5 {br13(pc_ext_w7 + 1, pc_ext_w7_max)} (by rw [hcd1, hp1]; exact hc{pc_ext_w7 + 1}) (by decide) (fun _ => by rw [hbr_max]; exact isAlignedPC_code {pc_ext_w7_max} (by decide)))
  rw [hcd1] at hcd2; rw [hm1] at hm2
  cases isMax
  · -- isMax = false -> fall through to {pc_ext_w7 + 2}
    rw [h1_13, h1_5] at hp2; simp only [Bool.false_eq_true, ↓reduceIte, show (1#64 == 2#64) = false from rfl] at hp2
    rw [hp1, code_pc_add4 {pc_ext_w7 + 1} (by decide)] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x5 .x0 2#12 (by rw [hcd2, hp2]; exact hc{pc_ext_w7 + 2}))
    rw [hp2, code_pc_add4 {pc_ext_w7 + 2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hbr_l : s3.pc + BitVec.signExtend 64 {br13(pc_ext_w7 + 3, pc_ext_w7_min_l)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ext_w7_min_l}) := by rw [hp3]; rfl
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc (step_BEQ s3 .x20 .x5 {br13(pc_ext_w7 + 3, pc_ext_w7_min_l)} (by rw [hcd3, hp3]; exact hc{pc_ext_w7 + 3}) (by decide) (fun _ => by rw [hbr_l]; exact isAlignedPC_code {pc_ext_w7_min_l} (by decide)))
    rw [hcd3] at hcd4; rw [hm3] at hm4
    have h3_5 : s3.getReg .x5 = 2#64 := by rw [reg_eq hr3, MachineState.getReg_x0]; rfl
    have h3_20 : s3.getReg .x20 = tieW := (reg_ne hr3 .x20 (by decide)).trans ((hr2 .x20).trans h1_20)
    rcases tie_of_le2 htie with rfl | rfl | rfl
    · rw [h3_20, h3_5] at hp4; simp only [show (0#64 == 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp4
      rw [hp3, code_pc_add4 {pc_ext_w7 + 3} (by decide)] at hp4
      obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x23 {lib.fmt_bv(20, w7_sp[(False, False)][0])} (by rw [hcd4, hp4]; exact hc{pc_ext_w7 + 4}))
      rw [hp4, code_pc_add4 {pc_ext_w7 + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
      have ha5 : K1At payload s5 {pc_ext_w7 + 5} := ⟨hp5, hcd5, hm5, (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)))), (reg_ne hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)))), (reg_ne hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))))⟩
      obtain ⟨s6, hst6, ha6, hco6, hr6⟩ := exec_jal payload {pc_ext_w7 + 5} {pc_ext_w7_chk} {j21(pc_ext_w7 + 5, pc_ext_w7_chk)} s5 ha5 (by decide) hc{pc_ext_w7 + 5} (by decide) rfl
      obtain ⟨sf, hstf, haf, hcof, hx6f, hprf⟩ := htail s6 {lib.fmt_bv(20, w7_sp[(False, False)][0])} ha6 ((hr6 .x23).trans (reg_eq hr5)) (by decide)
      exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hst6) hstf,
        haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
        hx6f, fun r ⟨h5, h6, h23⟩ => (hprf r ⟨h6, h23⟩).trans ((hr6 r).trans ((reg_ne hr5 r h23).trans ((hr4 r).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5))))))⟩
    · rw [h3_20, h3_5] at hp4; simp only [show (1#64 == 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp4
      rw [hp3, code_pc_add4 {pc_ext_w7 + 3} (by decide)] at hp4
      obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x23 {lib.fmt_bv(20, w7_sp[(False, False)][0])} (by rw [hcd4, hp4]; exact hc{pc_ext_w7 + 4}))
      rw [hp4, code_pc_add4 {pc_ext_w7 + 4} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
      have ha5 : K1At payload s5 {pc_ext_w7 + 5} := ⟨hp5, hcd5, hm5, (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)))), (reg_ne hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)))), (reg_ne hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))))⟩
      obtain ⟨s6, hst6, ha6, hco6, hr6⟩ := exec_jal payload {pc_ext_w7 + 5} {pc_ext_w7_chk} {j21(pc_ext_w7 + 5, pc_ext_w7_chk)} s5 ha5 (by decide) hc{pc_ext_w7 + 5} (by decide) rfl
      obtain ⟨sf, hstf, haf, hcof, hx6f, hprf⟩ := htail s6 {lib.fmt_bv(20, w7_sp[(False, False)][0])} ha6 ((hr6 .x23).trans (reg_eq hr5)) (by decide)
      exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hst6) hstf,
        haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
        hx6f, fun r ⟨h5, h6, h23⟩ => (hprf r ⟨h6, h23⟩).trans ((hr6 r).trans ((reg_ne hr5 r h23).trans ((hr4 r).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5))))))⟩
    · rw [h3_20, h3_5] at hp4; simp only [beq_self_eq_true, ↓reduceIte, hbr_l] at hp4
      obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x23 {lib.fmt_bv(20, w7_sp[(False, True)][0])} (by rw [hcd4, hp4]; exact hc{pc_ext_w7_min_l}))
      rw [hp4, code_pc_add4 {pc_ext_w7_min_l} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
      have ha5 : K1At payload s5 {pc_ext_w7_min_l + 1} := ⟨hp5, hcd5, hm5, (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)))), (reg_ne hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)))), (reg_ne hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))))⟩
      obtain ⟨s6, hst6, ha6, hco6, hr6⟩ := exec_jal payload {pc_ext_w7_min_l + 1} {pc_ext_w7_chk} {j21(pc_ext_w7_min_l + 1, pc_ext_w7_chk)} s5 ha5 (by decide) hc{pc_ext_w7_min_l + 1} (by decide) rfl
      obtain ⟨sf, hstf, haf, hcof, hx6f, hprf⟩ := htail s6 {lib.fmt_bv(20, w7_sp[(False, True)][0])} ha6 ((hr6 .x23).trans (reg_eq hr5)) (by decide)
      exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hst6) hstf,
        haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
        hx6f, fun r ⟨h5, h6, h23⟩ => (hprf r ⟨h6, h23⟩).trans ((hr6 r).trans ((reg_ne hr5 r h23).trans ((hr4 r).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5))))))⟩
  · -- isMax = true -> branch to {pc_ext_w7_max}
    rw [h1_13, h1_5] at hp2; simp only [↓reduceIte, beq_self_eq_true, hbr_max] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x5 .x0 2#12 (by rw [hcd2, hp2]; exact hc{pc_ext_w7_max}))
    rw [hp2, code_pc_add4 {pc_ext_w7_max} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    have hbr_l : s3.pc + BitVec.signExtend 64 {br13(pc_ext_w7_max + 1, pc_ext_w7_max_l)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ext_w7_max_l}) := by rw [hp3]; rfl
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_pc (step_BEQ s3 .x20 .x5 {br13(pc_ext_w7_max + 1, pc_ext_w7_max_l)} (by rw [hcd3, hp3]; exact hc{pc_ext_w7_max + 1}) (by decide) (fun _ => by rw [hbr_l]; exact isAlignedPC_code {pc_ext_w7_max_l} (by decide)))
    rw [hcd3] at hcd4; rw [hm3] at hm4
    have h3_5 : s3.getReg .x5 = 2#64 := by rw [reg_eq hr3, MachineState.getReg_x0]; rfl
    have h3_20 : s3.getReg .x20 = tieW := (reg_ne hr3 .x20 (by decide)).trans ((hr2 .x20).trans h1_20)
    rcases tie_of_le2 htie with rfl | rfl | rfl
    · rw [h3_20, h3_5] at hp4; simp only [show (0#64 == 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp4
      rw [hp3, code_pc_add4 {pc_ext_w7_max + 1} (by decide)] at hp4
      obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x23 {lib.fmt_bv(20, w7_sp[(True, False)][0])} (by rw [hcd4, hp4]; exact hc{pc_ext_w7_max + 2}))
      rw [hp4, code_pc_add4 {pc_ext_w7_max + 2} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
      have ha5 : K1At payload s5 {pc_ext_w7_max + 3} := ⟨hp5, hcd5, hm5, (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)))), (reg_ne hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)))), (reg_ne hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))))⟩
      obtain ⟨s6, hst6, ha6, hco6, hr6⟩ := exec_jal payload {pc_ext_w7_max + 3} {pc_ext_w7_chk} {j21(pc_ext_w7_max + 3, pc_ext_w7_chk)} s5 ha5 (by decide) hc{pc_ext_w7_max + 3} (by decide) rfl
      obtain ⟨sf, hstf, haf, hcof, hx6f, hprf⟩ := htail s6 {lib.fmt_bv(20, w7_sp[(True, False)][0])} ha6 ((hr6 .x23).trans (reg_eq hr5)) (by decide)
      exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hst6) hstf,
        haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
        hx6f, fun r ⟨h5, h6, h23⟩ => (hprf r ⟨h6, h23⟩).trans ((hr6 r).trans ((reg_ne hr5 r h23).trans ((hr4 r).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5))))))⟩
    · rw [h3_20, h3_5] at hp4; simp only [show (1#64 == 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp4
      rw [hp3, code_pc_add4 {pc_ext_w7_max + 1} (by decide)] at hp4
      obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x23 {lib.fmt_bv(20, w7_sp[(True, False)][0])} (by rw [hcd4, hp4]; exact hc{pc_ext_w7_max + 2}))
      rw [hp4, code_pc_add4 {pc_ext_w7_max + 2} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
      have ha5 : K1At payload s5 {pc_ext_w7_max + 3} := ⟨hp5, hcd5, hm5, (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)))), (reg_ne hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)))), (reg_ne hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))))⟩
      obtain ⟨s6, hst6, ha6, hco6, hr6⟩ := exec_jal payload {pc_ext_w7_max + 3} {pc_ext_w7_chk} {j21(pc_ext_w7_max + 3, pc_ext_w7_chk)} s5 ha5 (by decide) hc{pc_ext_w7_max + 3} (by decide) rfl
      obtain ⟨sf, hstf, haf, hcof, hx6f, hprf⟩ := htail s6 {lib.fmt_bv(20, w7_sp[(True, False)][0])} ha6 ((hr6 .x23).trans (reg_eq hr5)) (by decide)
      exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hst6) hstf,
        haf, by rw [hcof, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
        hx6f, fun r ⟨h5, h6, h23⟩ => (hprf r ⟨h6, h23⟩).trans ((hr6 r).trans ((reg_ne hr5 r h23).trans ((hr4 r).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5))))))⟩
    · rw [h3_20, h3_5] at hp4; simp only [beq_self_eq_true, ↓reduceIte, hbr_l] at hp4
      obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_LUI s4 .x23 {lib.fmt_bv(20, w7_sp[(True, True)][0])} (by rw [hcd4, hp4]; exact hc{pc_ext_w7_max_l}))
      rw [hp4, code_pc_add4 {pc_ext_w7_max_l} (by decide)] at hp5; rw [hcd4] at hcd5; rw [hm4] at hm5
      have ha5 : K1At payload s5 {pc_ext_w7_chk} := ⟨hp5, hcd5, hm5, (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)))), (reg_ne hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)))), (reg_ne hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))))⟩
      obtain ⟨sf, hstf, haf, hcof, hx6f, hprf⟩ := htail s5 {lib.fmt_bv(20, w7_sp[(True, True)][0])} ha5 (reg_eq hr5) (by decide)
      exact ⟨sf, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) (k1Steps_one hs5)) hstf,
        haf, by rw [hcof, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
        hx6f, fun r ⟨h5, h6, h23⟩ => (hprf r ⟨h6, h23⟩).trans ((reg_ne hr5 r h23).trans ((hr4 r).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5)))))⟩

private theorem exec_fam_ext_full (payload : List Word) (hlen : payload.length = 68)
    (hmin1 : 1 ≤ (payload[2]'(by omega)).toNat)
    (hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_ext']})
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega)) :
    K1Halts s0 {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) False := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_ext_w4 payload (by omega) hmax s0 ha0
  refine k1Halts_pre (c1 := {{ alu := 880, mem := 195, branch := 245, mulDiv := 120 }}) hst1 hco1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ext_prefix payload (by omega) hmax s1 ha1 (SoundPayloadWithCert payload) False
    {{ alu := 740, mem := 160, branch := 210, mulDiv := 120 }} {{ alu := 880, mem := 195, branch := 245, mulDiv := 120 }}
    False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s2 isMax ha2 htie hx12_2 hx13_2 hx20_2 _ _ h28_2
  simp only [hlen, show ¬ (68 = 61) by decide, ↓reduceIte] at ha2
  obtain ⟨s3, hst3, ha3, hco3, hr3, hacc3⟩ := blk_ext_full_code1 payload (by omega) hmax s2 ha2
  obtain ⟨s4, hst4, ha4, hco4, hx6_4, hr4⟩ := exec_ext_w7_disp payload isMax (payload[30]'(by omega)) s3 ha3 ((hr3 .x13 (by decide)).trans hx13_2) ((hr3 .x20 (by decide)).trans hx20_2) htie
  obtain ⟨s5, hst5, ha5, hco5, hx7_5, hr5⟩ := {lift_for('ld_ext_w60_lo')} payload s4 ha4 (by decide) (by decide) (by decide) (ld_ext_w60_lo s4 ha4.1 ha4.2.1)
  obtain ⟨s6, hst6, ha6, hco6, hr6, hacc6⟩ := exec_or67_acc payload {pc_ext_w60_chk} 60 _ {fmt_bv64(ext_f6)} s5 ha5 ((hr5 .x6 (by decide)).trans hx6_4) hx7_5 (by omega) hmax (by decide) (by decide) hc{pc_ext_w60_chk} hc{pc_ext_w60_chk + 1} hc{pc_ext_w60_chk + 2} hc{pc_ext_w60_chk + 3}
  obtain ⟨s7, hst7, ha7, hco7, hr7, hacc7⟩ := blk_ext_full_code2 payload (by omega) hmax s6 ha6
  obtain ⟨hp7, hcd7, hm7, hx1_7, hx10_7, hx11_7⟩ := ha7
  obtain ⟨s8, hs8, hp8, hcd8, hm8, hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x14 .x14 15#12 (by rw [hcd7, hp7]; exact hc{pc_ext_f_setup}))
  rw [hp7, code_pc_add4 {pc_ext_f_setup} (by decide)] at hp8; rw [hcd7] at hcd8; rw [hm7] at hm8
  have ha8 : K1At payload s8 {pc_ext_f_setup + 1} := ⟨hp8, hcd8, hm8, (reg_ne hr8 .x1 (by decide)).trans hx1_7, (reg_ne hr8 .x10 (by decide)).trans hx10_7, (reg_ne hr8 .x11 (by decide)).trans hx11_7⟩
  obtain ⟨s9, hst9, ha9, hco9, hx15_9, hr9⟩ := {lift_for('ld_ext_full_act')} payload s8 ha8 (by decide) (by decide) (by decide) (ld_ext_full_act s8 ha8.1 ha8.2.1)
  obtain ⟨s10, hst10, ha10, hco10, hr10⟩ := exec_jal payload {pc_ext_f_jmp} {pc_tail} {j21(pc_ext_f_jmp, pc_tail)} s9 ha9 (by decide) hc{pc_ext_f_jmp} (by decide) rfl
  have hst_all : K1Steps s2 s10 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst3 hst4) hst5) hst6) hst7) (k1Steps_one hs8)) hst9) hst10
  have hco_le : s10.cost.le (s2.cost + {{ alu := 80, mem := 15, branch := 10, mulDiv := 0 }}) := by
    rw [hco10, hco9, hco8, hco7, hco6, hco5]
    have h1 := CostVec.add_le_add hco4 (CostVec.le_refl ({{ alu := {const_meta['ld_ext_w60_lo'][0] + 3 + block_costs['blk_ext_full_code2'][0] + 1 + const_meta['ld_ext_full_act'][0]}, mem := {1 + block_costs['blk_ext_full_code2'][1]}, branch := 1, mulDiv := 0 }} : CostVec))
    rw [hco3] at h1; simp only [CostVec.add_assoc] at h1 ⊢
    exact CostVec.le_trans h1 (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
  have htail : K1Halts s10 {{ alu := 74 + {cert_magic_alu} + 3 * 65, mem := 28 + 65, branch := 51 + 65, mulDiv := 9 + 65 }} (SoundPayloadWithCert payload) False := by
    apply exec_common_tail payload 36 65 3 0 3 1 0 0 2 0 0 0 0 0 {fmt_bv64(ACT_EXT)} (s10.getReg .x14)
      (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s10 ha10 ((hr10 .x12).trans ((hr9 .x12 (by decide)).trans ((reg_ne hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_2))))))))
      rfl ((hr10 .x15).trans hx15_9) (SoundPayloadWithCert payload) False
    · intro h28 hct
      rw [hr10 .x28, hr9 .x28 (by decide), reg_ne hr8 .x28 (by decide), hacc7, hacc6, hr5 .x28 (by decide), hr4 .x28 (by decide), hacc3, h28_2, hacc1, h28_0] at h28
      obtain ⟨⟨⟨⟨⟨hsh, hw_4⟩, hes, hw_24, hw_28⟩, hfc1⟩, hw_60⟩, hfc2⟩ := h28
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='      ')}
{emit_unpack_blk_ok('hes', block_checks['blk_ext_spec'], indent='      ')}
{emit_unpack_blk_ok('hfc1', block_checks['blk_ext_full_code1'], indent='      ')}
{emit_unpack_blk_ok('hfc2', block_checks['blk_ext_full_code2'], indent='      ')}
      obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 36 65 3 0 3 1 0 0 2 0 0 0 0 0 _ (by omega) (by decide) (by decide) hct
      have hsp_drop := {build_drop_chain_expr(0, 36, ext_spec_pmap)}
      rw [List.drop_zero] at hsp_drop
      have hsp_dec : decodeSpecWirePrefix payload = some (extremumSpec isMax (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (tieOfWord (payload[30]'(by omega))) (BudgetFromWords (payload[31]'(by omega)) (payload[32]'(by omega)) (payload[33]'(by omega)) (payload[34]'(by omega)) (payload[35]'(by omega))), payload.drop 36) :=
        (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_extremum isMax _ _ _ _ _ _ _ _ (payload.drop 36) htie hct.2.2.2.2.1)
      have hcd_drop := {build_drop_chain_expr(57, 65, ext_full_code_pmap)}
      have hunp : unpackInstWords (payload[56]'(by omega)).toNat (payload.drop 57) = some (extremumWords isMax (tieOfWord (payload[30]'(by omega)) == .largest), payload.drop 65) := by
        rw [hw_56, hcd_drop]; exact unpack_ext_full isMax _ _
      exact soundPayloadWithCert_of_parts payload 36 65 _ (extremumWords isMax _) _ hsp_dec hcb_dec (by omega) (by rw [hw_56]; decide) hunp
        (totalCorrect_pure_cost_mono (extremum_totalCorrect isMax _ _ _ _) hcb_val hdom)
        ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
        (extremum_nonVacuous isMax _ _ hmin1 hminmax hmax1024 _ _) (by omega) hmag
    · exact False.elim
  rcases hst_all with ⟨n0, hn0⟩; rcases htail with ⟨n1, sf, hn1, hpc, hcost, hacc, _⟩
  refine ⟨n0 + n1, sf, by rw [stepN_add, hn0]; exact hn1, hpc, ?_, hacc, False.elim⟩
  exact CostVec.le_trans hcost (CostVec.le_trans (CostVec.add_le_add hco_le (CostVec.le_refl _))
    (by simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
""")

    # ------------------------------------------------------------------
    # Family 4: Contains(op) (`fam_contains` @ pc=373, len=70, specLen=41, prefixLen=67)
    # ------------------------------------------------------------------
    con_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_single_hdr"] + block_checks["blk_contains_spec"]}
    con_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_contains_code1"] + block_checks["blk_contains_code2"] if idx >= 62}
    con_code_pmap[63] = "hw_63"
    pc_con_ot = m["contains_op_tie"]
    pc_con_w63 = m["contains_w63"]
    pc_con_w63_chk = m["contains_w63_chk"]
    pc_con_setup = m["contains_setup"]
    pc_con_jmp = m["contains_jmp"]
    con0_w2 = lib.target_contains_words(0)[2]
    parts.append(f"""
private theorem exec_fam_contains (payload : List Word) (hlen : payload.length = 70)
    (hmin1 : 1 ≤ (payload[2]'(by omega)).toNat)
    (hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_contains']})
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega)) :
    K1Halts s0 {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) False := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_contains_spec payload (by omega) hmax s0 ha0
  refine k1Halts_pre (c1 := {{ alu := 730, mem := 170, branch := 220, mulDiv := 120 }}) hst1 hco1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ld_lt_rej payload {pc_con_ot} 28 6 .x21 {br13(pc_con_ot + 2, pc_rej)} s1 ha1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_con_ot} hc{pc_con_ot + 1} hc{pc_con_ot + 2} (by decide) rfl
    (SoundPayloadWithCert payload) False
    {{ alu := 720, mem := 165, branch := 215, mulDiv := 120 }} {{ alu := 730, mem := 170, branch := 220, mulDiv := 120 }}
    False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s2 ha2 hx21_2 hop6 hr2
  apply exec_ld_lt_rej payload {pc_con_ot + 3} 35 3 .x20 {br13(pc_con_ot + 5, pc_rej)} s2 ha2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_con_ot + 3} hc{pc_con_ot + 4} hc{pc_con_ot + 5} (by decide) rfl
    (SoundPayloadWithCert payload) False
    {{ alu := 710, mem := 160, branch := 210, mulDiv := 120 }} {{ alu := 720, mem := 165, branch := 215, mulDiv := 120 }}
    False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s3 ha3 _ htie3 hr3
  obtain ⟨s4, hst4, ha4, hco4, hr4, hacc4⟩ := blk_contains_code1 payload (by omega) hmax s3 ha3
  have hx21_4 : s4.getReg .x21 = payload[28]'(by omega) := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans hx21_2)
  obtain ⟨s5, hst5, ha5, hco5, hx23_5, hr5⟩ := exec_cmp_branch_contains payload (payload[28]'(by omega)) s4 ha4 hx21_4 (by omega)
  obtain ⟨hp5, hcd5, hm5, hx1_5, hx10_5, hx11_5⟩ := ha5
  obtain ⟨s5b, hs5b, hp5b, hcd5b, hm5b, hco5b, hr5b⟩ := mk_step_reg (by decide) (step_SLLI s5 .x6 .x23 32#6 (by rw [hcd5, hp5]; exact hc{pc_con_w63}))
  rw [hp5, code_pc_add4 {pc_con_w63} (by decide)] at hp5b; rw [hcd5] at hcd5b; rw [hm5] at hm5b
  have ha5b : K1At payload s5b {pc_con_w63 + 1} := ⟨hp5b, hcd5b, hm5b, (reg_ne hr5b .x1 (by decide)).trans hx1_5, (reg_ne hr5b .x10 (by decide)).trans hx10_5, (reg_ne hr5b .x11 (by decide)).trans hx11_5⟩
  have hx6_5b : s5b.getReg .x6 = (BitVec.zeroExtend 64 (encode (cmpBranchInstr (cmpOfWord (payload[28]'(by omega))) 20#13 false)) <<< 32) := by rw [reg_eq hr5b, hx23_5]; rfl
  obtain ⟨s6, hst6, ha6, hco6, hx7_6, hr6⟩ := {lift_for('ld_contains_w63_lo')} payload s5b ha5b (by decide) (by decide) (by decide) (ld_contains_w63_lo s5b ha5b.1 ha5b.2.1)
  obtain ⟨s7, hst7, ha7, hco7, hr7, hacc7⟩ := exec_or67_acc payload {pc_con_w63_chk} 63 _ {fmt_bv64(con0_w2)} s6 ha6 ((hr6 .x6 (by decide)).trans hx6_5b) hx7_6 (by omega) hmax (by decide) (by decide) hc{pc_con_w63_chk} hc{pc_con_w63_chk + 1} hc{pc_con_w63_chk + 2} hc{pc_con_w63_chk + 3}
  obtain ⟨s8, hst8, ha8, hco8, hr8, hacc8⟩ := blk_contains_code2 payload (by omega) hmax s7 ha7
  obtain ⟨s9, hst9, ha9, hco9, hx12_9, hr9⟩ := exec_build_tag_setup payload {pc_con_setup} 41 5#12 10#12 s8 ha8 (by decide) (by decide) (by decide) hc{pc_con_setup} hc{pc_con_setup + 1} hc{pc_con_setup + 2} hc{pc_con_setup + 3} hc{pc_con_setup + 4} hc{pc_con_setup + 5}
  obtain ⟨s10, hst10, ha10, hco10, hx15_10, hr10⟩ := {lift_for('ld_contains_act')} payload s9 ha9 (by decide) (by decide) (by decide) (ld_contains_act s9 ha9.1 ha9.2.1)
  obtain ⟨s11, hst11, ha11, hco11, hr11⟩ := exec_jal payload {pc_con_jmp} {pc_tail} {j21(pc_con_jmp, pc_tail)} s10 ha10 (by decide) hc{pc_con_jmp} (by decide) rfl
  have hst_all : K1Steps s3 s11 :=
    k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst4 hst5) (k1Steps_one hs5b)) hst6) hst7) hst8) hst9) hst10) hst11
  have hco_le : s11.cost.le (s3.cost + {{ alu := 80, mem := 10, branch := 10, mulDiv := 0 }}) := by
    rw [hco11, hco10, hco9, hco8, hco7, hco6, hco5b]
    have h1 := CostVec.add_le_add hco5 (CostVec.le_refl ({{ alu := {1 + const_meta['ld_contains_w63_lo'][0] + 3 + block_costs['blk_contains_code2'][0] + 6 + const_meta['ld_contains_act'][0]}, mem := {1 + block_costs['blk_contains_code2'][1]}, branch := 1, mulDiv := 0 }} : CostVec))
    rw [hco4] at h1; simp only [CostVec.add_assoc] at h1 ⊢
    exact CostVec.le_trans h1 (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
  have htail : K1Halts s11 {{ alu := 74 + {cert_magic_alu} + 3 * 67, mem := 28 + 67, branch := 51 + 67, mulDiv := 9 + 67 }} (SoundPayloadWithCert payload) False := by
    apply exec_common_tail payload 41 67 1 0 3 1 0 0 2 0 1 0 0 0 {fmt_bv64(ACT_CONTAINS)} (s11.getReg .x14)
      (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s11 ha11 ((hr11 .x12).trans ((hr10 .x12 (by decide)).trans hx12_9)) rfl ((hr11 .x15).trans hx15_10)
      (SoundPayloadWithCert payload) False
    · intro h28 hct
      rw [hr11 .x28, hr10 .x28 (by decide), hr9 .x28 (by decide), hacc8, hacc7, hr6 .x28 (by decide), reg_ne hr5b .x28 (by decide), hr5 .x28 (by decide), hacc4, hr3 .x28 (by decide), hr2 .x28 (by decide), hacc1, h28_0] at h28
      obtain ⟨⟨⟨⟨hsh, hcs⟩, hcc1⟩, hw_63⟩, hcc2⟩ := h28
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='      ')}
{emit_unpack_blk_ok('hcs', block_checks['blk_contains_spec'], indent='      ')}
{emit_unpack_blk_ok('hcc1', block_checks['blk_contains_code1'], indent='      ')}
{emit_unpack_blk_ok('hcc2', block_checks['blk_contains_code2'], indent='      ')}
      obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 41 67 1 0 3 1 0 0 2 0 1 0 0 0 _ (by omega) (by decide) (by decide) hct
      have hsp_drop := {build_drop_chain_expr(0, 41, con_spec_pmap)}
      rw [List.drop_zero] at hsp_drop
      have hsp_dec : decodeSpecWirePrefix payload = some (containsSpec (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (cmpOfWord (payload[28]'(by omega))) (tieOfWord (payload[35]'(by omega))) (BudgetFromWords (payload[36]'(by omega)) (payload[37]'(by omega)) (payload[38]'(by omega)) (payload[39]'(by omega)) (payload[40]'(by omega))), payload.drop 41) :=
        (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_contains _ _ _ _ _ _ _ _ _ (payload.drop 41) (by omega) (by omega) hct.2.2.2.2.1)
      have hcd_drop := {build_drop_chain_expr(62, 67, con_code_pmap)}
      have hunp : unpackInstWords (payload[61]'(by omega)).toNat (payload.drop 62) = some (containsWords (cmpOfWord (payload[28]'(by omega))), payload.drop 67) := by
        rw [hw_61, hcd_drop]; exact unpack_contains _ _
      exact soundPayloadWithCert_of_parts payload 41 67 _ (containsWords _) _ hsp_dec hcb_dec (by omega) (by rw [hw_61]; decide) hunp
        (totalCorrect_pure_cost_mono (contains_totalCorrect _ _ _ _ _) hcb_val hdom)
        ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
        (contains_nonVacuous _ _ hmin1 hminmax hmax1024 _ _ _) (by omega) hmag
    · exact False.elim
  rcases hst_all with ⟨n0, hn0⟩; rcases htail with ⟨n1, sf, hn1, hpc, hcost, hacc, _⟩
  refine ⟨n0 + n1, sf, by rw [stepN_add, hn0]; exact hn1, hpc, ?_, hacc, False.elim⟩
  exact CostVec.le_trans hcost (CostVec.le_trans (CostVec.add_le_add hco_le (CostVec.le_refl _))
    (by simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
""")

    # ------------------------------------------------------------------
    # Family 5: DotProduct (`fam_dot` @ pc=488, len=73, specLen=42, prefixLen=70)
    # ------------------------------------------------------------------
    dot_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_dot_hdr"] + block_checks["blk_dot_spec"]}
    dot_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_dot_code"] if idx >= 63}
    pc_dot_b = m["dot_bounds"]
    pc_dot_tie = m["dot_tie"]
    pc_dot_setup = m["dot_setup"]
    pc_dot_jmp = m["dot_jmp"]
    dot_tag = lib.make_family_tag(lib.FAM_DOT, 0, 13)
    parts.append(f"""
private theorem exec_fam_dot (payload : List Word) (hlen : payload.length = 73)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_dot']}) (h28_0 : s0.getReg .x28 = 0#64) :
    K1Halts s0 {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) False := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_dot_hdr payload (by omega) hmax s0 ha0
  obtain ⟨s2, hst2, ha2, hco2, h18, hr2⟩ := exec_ld_in payload {pc_dot_b} 2 .x18 s1 ha1 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_dot_b}
  obtain ⟨s3, hst3, ha3, hco3, h19, hr3⟩ := exec_ld_in payload {pc_dot_b + 1} 3 .x19 s2 ha2 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_dot_b + 1}
  obtain ⟨s4, hst4, ha4, hco4, h20, hr4⟩ := exec_ld_in payload {pc_dot_b + 2} 4 .x20 s3 ha3 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_dot_b + 2}
  obtain ⟨s5, hst5, ha5, hco5, h21, hr5⟩ := exec_ld_in payload {pc_dot_b + 3} 5 .x21 s4 ha4 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_dot_b + 3}
  have hst_ld : K1Steps s0 s5 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst1 hst2) hst3) hst4) hst5
  have hco_ld : s5.cost = s0.cost + {{ alu := {block_costs['blk_dot_hdr'][0]}, mem := {block_costs['blk_dot_hdr'][1] + 4}, branch := 0, mulDiv := 0 }} := by rw [hco5, hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
  have hv18 : s5.getReg .x18 = payload[2]'(by omega) := (hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans h18))
  have hv19 : s5.getReg .x19 = payload[3]'(by omega) := (hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans h19)
  have hv20 : s5.getReg .x20 = payload[4]'(by omega) := (hr5 .x20 (by decide)).trans h20
  have hv28 : s5.getReg .x28 = s1.getReg .x28 := (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans (hr2 .x28 (by decide))))
  refine k1Halts_pre (c1 := {{ alu := 880, mem := 190, branch := 245, mulDiv := 120 }}) hst_ld hco_ld ?_ ⟨by decide, by decide, by decide, by decide⟩
  -- 9 domain guards at dot_bounds+4..dot_bounds+14
  apply exec_guard_beq_rej payload {pc_dot_b + 4} .x18 .x0 {br13(pc_dot_b + 4, pc_rej)} s5 ha5 (by decide) hc{pc_dot_b + 4} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 880, mem := 190, branch := 244, mulDiv := 120 }} {{ alu := 880, mem := 190, branch := 245, mulDiv := 120 }} False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g1 hag1 hrg1 h18ne
  have h10 : 1 ≤ (payload[2]'(by omega)).toNat := pos_of_ne_zero (by rw [hv18, MachineState.getReg_x0] at h18ne; exact h18ne)
  apply exec_guard_bltu_rej payload {pc_dot_b + 5} .x19 .x18 {br13(pc_dot_b + 5, pc_rej)} g1 hag1 (by decide) hc{pc_dot_b + 5} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 880, mem := 190, branch := 243, mulDiv := 120 }} _ False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g2 hag2 hrg2 hle0W
  have hle0 : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by rw [(hrg1 .x18).trans hv18, (hrg1 .x19).trans hv19] at hle0W; exact hle0W
  apply exec_guard_beq_rej payload {pc_dot_b + 6} .x20 .x0 {br13(pc_dot_b + 6, pc_rej)} g2 hag2 (by decide) hc{pc_dot_b + 6} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 880, mem := 190, branch := 242, mulDiv := 120 }} _ False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g3 hag3 hrg3 h20ne
  have h11 : 1 ≤ (payload[4]'(by omega)).toNat := pos_of_ne_zero (by rw [(hrg2 .x20).trans ((hrg1 .x20).trans hv20), MachineState.getReg_x0] at h20ne; exact h20ne)
  apply exec_guard_bltu_rej payload {pc_dot_b + 7} .x21 .x20 {br13(pc_dot_b + 7, pc_rej)} g3 hag3 (by decide) hc{pc_dot_b + 7} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 880, mem := 190, branch := 241, mulDiv := 120 }} _ False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g4 hag4 hrg4 hle1W
  have hle1 : (payload[4]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat := by
    rw [(hrg3 .x20).trans ((hrg2 .x20).trans ((hrg1 .x20).trans hv20)), (hrg3 .x21).trans ((hrg2 .x21).trans ((hrg1 .x21).trans h21))] at hle1W; exact hle1W
  have hprg4 : ∀ r, g4.getReg r = s5.getReg r := fun r => (hrg4 r).trans ((hrg3 r).trans ((hrg2 r).trans (hrg1 r)))
  obtain ⟨hpg4, hcdg4, hmg4, hx1g4, hx10g4, hx11g4⟩ := hag4
  obtain ⟨g5, hsg5, hpg5, hcdg5, hmg5, hcog5, hrg5⟩ := mk_step_reg (by decide) (step_ADDI g4 .x5 .x0 1025#12 (by rw [hcdg4, hpg4]; exact hc{pc_dot_b + 8}))
  rw [hpg4, code_pc_add4 {pc_dot_b + 8} (by decide)] at hpg5; rw [hcdg4] at hcdg5; rw [hmg4] at hmg5
  have hag5 : K1At payload g5 {pc_dot_b + 9} := ⟨hpg5, hcdg5, hmg5, (reg_ne hrg5 .x1 (by decide)).trans hx1g4, (reg_ne hrg5 .x10 (by decide)).trans hx10g4, (reg_ne hrg5 .x11 (by decide)).trans hx11g4⟩
  have hg5_5 : (g5.getReg .x5).toNat = 1025 := by rw [reg_eq hrg5, MachineState.getReg_x0]; rfl
  refine k1Halts_pre (c1 := {{ alu := 870, mem := 190, branch := 240, mulDiv := 120 }}) (k1Steps_one hsg5) hcog5 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_guard_bgeu_rej payload {pc_dot_b + 9} .x19 .x5 {br13(pc_dot_b + 9, pc_rej)} g5 hag5 (by decide) hc{pc_dot_b + 9} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 870, mem := 190, branch := 239, mulDiv := 120 }} {{ alu := 870, mem := 190, branch := 240, mulDiv := 120 }} False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g6 hag6 hrg6 hm0W
  have hm0 : (payload[3]'(by omega)).toNat < 1025 := by rw [(reg_ne hrg5 .x19 (by decide)).trans ((hprg4 .x19).trans hv19), hg5_5] at hm0W; exact hm0W
  apply exec_guard_bgeu_rej payload {pc_dot_b + 10} .x21 .x5 {br13(pc_dot_b + 10, pc_rej)} g6 hag6 (by decide) hc{pc_dot_b + 10} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 870, mem := 190, branch := 238, mulDiv := 120 }} _ False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g7 hag7 hrg7 hm1W
  have hm1 : (payload[5]'(by omega)).toNat < 1025 := by rw [(hrg6 .x21).trans ((reg_ne hrg5 .x21 (by decide)).trans ((hprg4 .x21).trans h21)), (hrg6 .x5), hg5_5] at hm1W; exact hm1W
  obtain ⟨hpg7, hcdg7, hmg7, hx1g7, hx10g7, hx11g7⟩ := hag7
  obtain ⟨g8, hsg8, hpg8, hcdg8, hmg8, hcog8, hrg8⟩ := mk_step_reg (by decide) (step_ADD g7 .x6 .x19 .x21 (by rw [hcdg7, hpg7]; exact hc{pc_dot_b + 11}))
  rw [hpg7, code_pc_add4 {pc_dot_b + 11} (by decide)] at hpg8; rw [hcdg7] at hcdg8; rw [hmg7] at hmg8
  have hg8_6 : (g8.getReg .x6).toNat = (payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat := by
    rw [reg_eq hrg8, (hrg7 .x19).trans ((hrg6 .x19).trans ((reg_ne hrg5 .x19 (by decide)).trans ((hprg4 .x19).trans hv19))),
        (hrg7 .x21).trans ((hrg6 .x21).trans ((reg_ne hrg5 .x21 (by decide)).trans ((hprg4 .x21).trans h21))),
        BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hag8 : K1At payload g8 {pc_dot_b + 12} := ⟨hpg8, hcdg8, hmg8, (reg_ne hrg8 .x1 (by decide)).trans hx1g7, (reg_ne hrg8 .x10 (by decide)).trans hx10g7, (reg_ne hrg8 .x11 (by decide)).trans hx11g7⟩
  refine k1Halts_pre (c1 := {{ alu := 860, mem := 190, branch := 237, mulDiv := 120 }}) (k1Steps_one hsg8) hcog8 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_guard_bgeu_rej payload {pc_dot_b + 12} .x6 .x5 {br13(pc_dot_b + 12, pc_rej)} g8 hag8 (by decide) hc{pc_dot_b + 12} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 860, mem := 190, branch := 236, mulDiv := 120 }} {{ alu := 860, mem := 190, branch := 237, mulDiv := 120 }} False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g9 hag9 hrg9 hsumW
  have hsum : (payload[3]'(by omega)).toNat + (payload[5]'(by omega)).toNat ≤ MAX_ARRAY_LEN := by
    rw [hg8_6, (reg_ne hrg8 .x5 (by decide)).trans ((hrg7 .x5).trans (hrg6 .x5)), hg5_5] at hsumW; exact Nat.le_of_lt_succ hsumW
  have hprg9 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 → g9.getReg r = s5.getReg r := fun r ⟨h5, h6⟩ =>
    (hrg9 r).trans ((reg_ne hrg8 r h6).trans ((hrg7 r).trans ((hrg6 r).trans ((reg_ne hrg5 r h5).trans (hprg4 r)))))
  apply exec_guard_bltu_rej payload {pc_dot_b + 13} .x21 .x18 {br13(pc_dot_b + 13, pc_rej)} g9 hag9 (by decide) hc{pc_dot_b + 13} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 860, mem := 190, branch := 235, mulDiv := 120 }} _ False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro g10 hag10 hrg10 hov0W
  have hov0 : (payload[2]'(by omega)).toNat ≤ (payload[5]'(by omega)).toNat := by
    rw [(hprg9 .x18 (by decide)).trans hv18, (hprg9 .x21 (by decide)).trans h21] at hov0W; exact hov0W
  apply exec_guard_bltu_rej payload {pc_dot_b + 14} .x19 .x20 {br13(pc_dot_b + 14, pc_rej)} g10 hag10 (by decide) hc{pc_dot_b + 14} (by decide) rfl (SoundPayloadWithCert payload) False {{ alu := 860, mem := 190, branch := 234, mulDiv := 120 }} _ False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro d0 had0 hrd0 hov1W
  have hov1 : (payload[4]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by
    rw [(hrg10 .x19).trans ((hprg9 .x19 (by decide)).trans hv19), (hrg10 .x20).trans ((hprg9 .x20 (by decide)).trans hv20)] at hov1W; exact hov1W
  obtain ⟨d1, hstd1, had1, hcod1, _, haccd1⟩ := blk_dot_spec payload (by omega) hmax d0 had0
  refine k1Halts_pre (c1 := {{ alu := 680, mem := 155, branch := 200, mulDiv := 120 }}) hstd1 hcod1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ld_lt_rej payload {pc_dot_tie} 36 3 .x22 {br13(pc_dot_tie + 2, pc_rej)} d1 had1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_dot_tie} hc{pc_dot_tie + 1} hc{pc_dot_tie + 2} (by decide) rfl (SoundPayloadWithCert payload) False
    {{ alu := 670, mem := 150, branch := 195, mulDiv := 120 }} {{ alu := 680, mem := 155, branch := 200, mulDiv := 120 }} False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro d2 had2 _ htie3 hrd2
  obtain ⟨d3, hstd3, had3, hcod3, _, haccd3⟩ := blk_dot_code payload (by omega) hmax d2 had2
  obtain ⟨d4, hstd4, had4, hcod4, hx12_4, hrd4⟩ := exec_set_x12_ptr payload {pc_dot_setup} 42 d3 had3 (by decide) (by decide) (by decide) hc{pc_dot_setup}
  obtain ⟨d5, hstd5, had5, hcod5, hx14_5, hrd5⟩ := {lift_for('ld_dot_tag')} payload d4 had4 (by decide) (by decide) (by decide) (ld_dot_tag d4 had4.1 had4.2.1)
  obtain ⟨d6, hstd6, had6, hcod6, hx15_6, hrd6⟩ := {lift_for('ld_dot_act')} payload d5 had5 (by decide) (by decide) (by decide) (ld_dot_act d5 had5.1 had5.2.1)
  obtain ⟨d7, hstd7, had7, hcod7, hrd7⟩ := exec_jal payload {pc_dot_jmp} {pc_tail} {j21(pc_dot_jmp, pc_tail)} d6 had6 (by decide) hc{pc_dot_jmp} (by decide) rfl
  have hst_all : K1Steps d2 d7 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hstd3 hstd4) hstd5) hstd6) hstd7
  have hco_all : d7.cost = d2.cost + {{ alu := {block_costs['blk_dot_code'][0] + 1 + const_meta['ld_dot_tag'][0] + const_meta['ld_dot_act'][0]}, mem := {block_costs['blk_dot_code'][1]}, branch := 1, mulDiv := 0 }} := by
    rw [hcod7, hcod6, hcod5, hcod4, hcod3]; simp [CostVec.add_assoc]; rfl
  refine k1Halts_pre (c1 := {{ alu := 74 + {cert_magic_alu} + 3 * 70, mem := 28 + 70, branch := 51 + 70, mulDiv := 9 + 70 }}) hst_all hco_all ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_common_tail payload 42 70 3 0 5 2 0 0 1 0 1 1 0 0 {fmt_bv64(ACT_DOT)} {fmt_bv64(dot_tag)}
    (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d7 had7 ((hrd7 .x12).trans ((hrd6 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans hx12_4)))
    ((hrd7 .x14).trans ((hrd6 .x14 (by decide)).trans hx14_5)) ((hrd7 .x15).trans hx15_6)
    (SoundPayloadWithCert payload) False ?_ False.elim
  intro h28 hct
  rw [hrd7 .x28, hrd6 .x28 (by decide), hrd5 .x28 (by decide), hrd4 .x28 (by decide), haccd3, hrd2 .x28 (by decide), haccd1, hrd0 .x28, hrg10 .x28, hprg9 .x28 (by decide), hv28, hacc1, h28_0] at h28
  obtain ⟨⟨⟨_, hdh⟩, hds⟩, hdc⟩ := h28
{emit_unpack_blk_ok('hdh', block_checks['blk_dot_hdr'], indent='  ')}
{emit_unpack_blk_ok('hds', block_checks['blk_dot_spec'], indent='  ')}
{emit_unpack_blk_ok('hdc', block_checks['blk_dot_code'], indent='  ')}
  obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 42 70 3 0 5 2 0 0 1 0 1 1 0 0 {fmt_bv64(dot_tag)} (by omega) (by decide) (by decide) hct
  have hsp_drop := {build_drop_chain_expr(0, 42, dot_spec_pmap)}
  rw [List.drop_zero] at hsp_drop
  have hsp_dec : decodeSpecWirePrefix payload = some (dotSpec (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (payload[4]'(by omega)).toNat (payload[5]'(by omega)).toNat (tieOfWord (payload[36]'(by omega))) (BudgetFromWords (payload[37]'(by omega)) (payload[38]'(by omega)) (payload[39]'(by omega)) (payload[40]'(by omega)) (payload[41]'(by omega))), payload.drop 42) :=
    (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_dot _ _ _ _ _ _ _ _ _ _ (payload.drop 42) (by omega) hct.2.2.2.2.1)
  have hcd_drop := {build_drop_chain_expr(63, 70, dot_code_pmap)}
  have hunp : unpackInstWords (payload[62]'(by omega)).toNat (payload.drop 63) = some (dotWords, payload.drop 70) := by
    rw [hw_62, hcd_drop]; exact unpack_dot _
  exact soundPayloadWithCert_of_parts payload 42 70 _ dotWords _ hsp_dec hcb_dec (by omega) (by rw [hw_62]; decide) hunp
    (totalCorrect_pure_cost_mono (dot_totalCorrect _ _ _ _ _ _) hcb_val hdom)
    ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
    (dot_nonVacuous _ _ _ _ h10 hle0 h11 hle1 hsum hov0 hov1 _ _) (by omega) hmag
""")

    # ------------------------------------------------------------------
    # Family 6: FirstIndex(op) (`fam_first` @ pc=612, len=94, specLen=65, prefixLen=91)
    # ------------------------------------------------------------------
    fst_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_single_hdr"] + block_checks["blk_first_spec1"] + block_checks["blk_first_spec2"]}
    fst_spec_pmap[32] = "hw_32"
    fst_spec_pmap[52] = "hw_52"
    fst_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_first_code1"] + block_checks["blk_first_code2"] if idx >= 86}
    fst_code_pmap[88] = "hw_88"
    pc_fst_op = m["first_op"]
    pc_fst_lt2 = m["first_neg_lt2"]
    pc_fst_nd = m["first_neg_done"]
    pc_fst_tie = m["first_tie"]
    pc_fst_w88_chk = m["first_w88_chk"]
    pc_fst_setup = m["first_setup"]
    pc_fst_jmp = m["first_jmp"]
    fst0_w5 = lib.target_first_words(0)[5]
    parts.append(f"""
private theorem exec_first_neg_op (payload : List Word) (op : Word) (s0 : MachineState)
    (ha0 : K1At payload s0 {pc_fst_op + 3}) (hop : s0.getReg .x21 = op) (hop5 : op.toNat ≤ 5) :
    ∃ s', K1Steps s0 s' ∧ K1At payload s' {pc_fst_nd} ∧
      s'.cost.le (s0.cost + {{ alu := 4, mem := 0, branch := 2, mulDiv := 0 }}) ∧
      s'.getReg .x22 = cmpWord (cmpNeg (cmpOfWord op)) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x22 → s'.getReg r = s0.getReg r) := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 2#12 (by rw [hcd0, hp0]; exact hc{pc_fst_op + 3}))
  rw [hp0, code_pc_add4 {pc_fst_op + 3} (by decide)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have h1_5 : s1.getReg .x5 = 2#64 := by rw [reg_eq hr1, MachineState.getReg_x0]; rfl
  have h1_21 : s1.getReg .x21 = op := (reg_ne hr1 .x21 (by decide)).trans hop
  have hbr : s1.pc + BitVec.signExtend 64 {br13(pc_fst_op + 4, pc_fst_lt2)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_fst_lt2}) := by rw [hp1]; rfl
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_pc (step_BLTU s1 .x21 .x5 {br13(pc_fst_op + 4, pc_fst_lt2)} (by rw [hcd1, hp1]; exact hc{pc_fst_op + 4}) (by decide) (fun _ => by rw [hbr]; exact isAlignedPC_code {pc_fst_lt2} (by decide)))
  rw [hcd1] at hcd2; rw [hm1] at hm2
  have hlt2_branch : ∀ (hult : BitVec.ult op 2#64 = true) (hval : (op ^^^ BitVec.signExtend 64 1#12) = cmpWord (cmpNeg (cmpOfWord op))),
      ∃ s', K1Steps s0 s' ∧ K1At payload s' {pc_fst_nd} ∧
        s'.cost.le (s0.cost + {{ alu := 4, mem := 0, branch := 2, mulDiv := 0 }}) ∧
        s'.getReg .x22 = cmpWord (cmpNeg (cmpOfWord op)) ∧
        (∀ r, r ≠ .x5 ∧ r ≠ .x22 → s'.getReg r = s0.getReg r) := by
    intro hult hval
    rw [h1_21, h1_5, hult] at hp2; simp only [↓reduceIte, hbr] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_XORI s2 .x22 .x21 1#12 (by rw [hcd2, hp2]; exact hc{pc_fst_lt2}))
    rw [hp2, code_pc_add4 {pc_fst_lt2} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    exact ⟨s3, k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3),
      ⟨hp3, hcd3, hm3, (reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0)),
       (reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0)),
       (reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0))⟩,
      by rw [hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      by rw [reg_eq hr3, (hr2 .x21).trans h1_21]; exact hval,
      fun r ⟨h5, h22⟩ => (reg_ne hr3 r h22).trans ((hr2 r).trans (reg_ne hr1 r h5))⟩
  have hge2_branch : ∀ (hult : BitVec.ult op 2#64 = false) (hval : (7#64 - op) = cmpWord (cmpNeg (cmpOfWord op))),
      ∃ s', K1Steps s0 s' ∧ K1At payload s' {pc_fst_nd} ∧
        s'.cost.le (s0.cost + {{ alu := 4, mem := 0, branch := 2, mulDiv := 0 }}) ∧
        s'.getReg .x22 = cmpWord (cmpNeg (cmpOfWord op)) ∧
        (∀ r, r ≠ .x5 ∧ r ≠ .x22 → s'.getReg r = s0.getReg r) := by
    intro hult hval
    rw [h1_21, h1_5, hult] at hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp2
    rw [hp1, code_pc_add4 {pc_fst_op + 4} (by decide)] at hp2
    obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x5 .x0 7#12 (by rw [hcd2, hp2]; exact hc{pc_fst_op + 5}))
    rw [hp2, code_pc_add4 {pc_fst_op + 5} (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
    obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide) (step_SUB s3 .x22 .x5 .x21 (by rw [hcd3, hp3]; exact hc{pc_fst_op + 6}))
    rw [hp3, code_pc_add4 {pc_fst_op + 6} (by decide)] at hp4; rw [hcd3] at hcd4; rw [hm3] at hm4
    have ha4 : K1At payload s4 {pc_fst_op + 7} := ⟨hp4, hcd4, hm4, (reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1_0))), (reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10_0))), (reg_ne hr4 .x11 (by decide)).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11_0)))⟩
    obtain ⟨s5, hst5, ha5, hco5, hr5⟩ := exec_jal payload {pc_fst_op + 7} {pc_fst_nd} {j21(pc_fst_op + 7, pc_fst_nd)} s4 ha4 (by decide) hc{pc_fst_op + 7} (by decide) rfl
    have h4_22 : s4.getReg .x22 = cmpWord (cmpNeg (cmpOfWord op)) := by
      rw [reg_eq hr4, reg_eq hr3, MachineState.getReg_x0, (reg_ne hr3 .x21 (by decide)).trans ((hr2 .x21).trans h1_21)]; exact hval
    exact ⟨s5, k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)) (k1Steps_one hs3)) (k1Steps_one hs4)) hst5,
      ha5, by rw [hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      (hr5 .x22).trans h4_22,
      fun r ⟨h5, h22⟩ => (hr5 r).trans ((reg_ne hr4 r h22).trans ((reg_ne hr3 r h5).trans ((hr2 r).trans (reg_ne hr1 r h5))))⟩
  rcases cmp_of_le5 hop5 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hlt2_branch rfl (by decide)
  · exact hlt2_branch rfl (by decide)
  · exact hge2_branch rfl (by decide)
  · exact hge2_branch rfl (by decide)
  · exact hge2_branch rfl (by decide)
  · exact hge2_branch rfl (by decide)

private theorem exec_fam_first (payload : List Word) (hlen : payload.length = 94)
    (hmin1 : 1 ≤ (payload[2]'(by omega)).toNat)
    (hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_first']})
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega)) :
    K1Halts s0 {{ alu := 900, mem := 210, branch := 250, mulDiv := 120 }}
      (SoundPayloadWithCert payload) False := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_first_spec1 payload (by omega) hmax s0 ha0
  refine k1Halts_pre (c1 := {{ alu := 820, mem := 195, branch := 235, mulDiv := 120 }}) hst1 hco1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_ld_lt_rej payload {pc_fst_op} 19 6 .x21 {br13(pc_fst_op + 2, pc_rej)} s1 ha1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
    hc{pc_fst_op} hc{pc_fst_op + 1} hc{pc_fst_op + 2} (by decide) rfl
    (SoundPayloadWithCert payload) False
    {{ alu := 810, mem := 190, branch := 230, mulDiv := 120 }} {{ alu := 820, mem := 195, branch := 235, mulDiv := 120 }}
    False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s2 ha2 hx21_2 hop6 hr2
  obtain ⟨s3, hst3, ha3, hco3, hx22_3, hr3⟩ := exec_first_neg_op payload (payload[19]'(by omega)) s2 ha2 hx21_2 (by omega)
  obtain ⟨s4, hst4, ha4, hco4, hr4, hacc4⟩ := exec_acc_reg payload {pc_fst_nd} 32 .x22 _ s3 ha3 (by decide) hx22_3 (by omega) hmax (by decide) (by decide) hc{pc_fst_nd} hc{pc_fst_nd + 1} hc{pc_fst_nd + 2}
  obtain ⟨s5, hst5, ha5, hco5, hr5, hacc5⟩ := exec_acc_reg payload {pc_fst_nd + 3} 52 .x22 _ s4 ha4 (by decide) ((hr4 .x22 (by decide)).trans hx22_3) (by omega) hmax (by decide) (by decide) hc{pc_fst_nd + 3} hc{pc_fst_nd + 4} hc{pc_fst_nd + 5}
  obtain ⟨s6, hst6, ha6, hco6, hr6, hacc6⟩ := blk_first_spec2 payload (by omega) hmax s5 ha5
  have hst_mid : K1Steps s2 s6 := k1Steps_trans (k1Steps_trans (k1Steps_trans hst3 hst4) hst5) hst6
  have hco_mid : s6.cost.le (s2.cost + {{ alu := 210, mem := 45, branch := 40, mulDiv := 0 }}) := by
    rw [hco6, hco5, hco4]
    have h1 := CostVec.add_le_add hco3 (CostVec.le_refl ({{ alu := {2 + 2 + block_costs['blk_first_spec2'][0]}, mem := {1 + 1 + block_costs['blk_first_spec2'][1]}, branch := {block_costs['blk_first_spec2'][2]}, mulDiv := 0 }} : CostVec))
    simp only [CostVec.add_assoc] at h1 ⊢
    exact CostVec.le_trans h1 (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
  have htail_tie : K1Halts s6 {{ alu := 590, mem := 145, branch := 190, mulDiv := 120 }} (SoundPayloadWithCert payload) False := by
    apply exec_ld_lt_rej payload {pc_fst_tie} 59 3 .x20 {br13(pc_fst_tie + 2, pc_rej)} s6 ha6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) (by decide)
      hc{pc_fst_tie} hc{pc_fst_tie + 1} hc{pc_fst_tie + 2} (by decide) rfl
      (SoundPayloadWithCert payload) False
      {{ alu := 580, mem := 140, branch := 185, mulDiv := 120 }} {{ alu := 590, mem := 145, branch := 190, mulDiv := 120 }}
      False.elim ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    intro s7 ha7 _ htie3 hr7
    obtain ⟨s8, hst8, ha8, hco8, hr8, hacc8⟩ := blk_first_code1 payload (by omega) hmax s7 ha7
    have hx21_8 : s8.getReg .x21 = payload[19]'(by omega) :=
      (hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans hx21_2)))))
    obtain ⟨s9, hst9, ha9, hco9, hx23_9, hr9⟩ := exec_cmp_branch_first payload (payload[19]'(by omega)) s8 ha8 hx21_8 (by omega)
    obtain ⟨s10, hst10, ha10, hco10, hx6_10, hr10⟩ := {lift_for('ld_first_w88_hi')} payload s9 ha9 (by decide) (by decide) (by decide) (ld_first_w88_hi s9 ha9.1 ha9.2.1)
    obtain ⟨s11, hst11, ha11, hco11, hr11, hacc11⟩ := exec_slli6_or23_acc payload {pc_fst_w88_chk} 88 {fmt_bv64(fst0_w5)} _ s10 ha10 hx6_10 ((hr10 .x23 (by decide)).trans hx23_9) (by omega) hmax (by decide) (by decide) hc{pc_fst_w88_chk} hc{pc_fst_w88_chk + 1} hc{pc_fst_w88_chk + 2} hc{pc_fst_w88_chk + 3} hc{pc_fst_w88_chk + 4}
    obtain ⟨s12, hst12, ha12, hco12, hr12, hacc12⟩ := blk_first_code2 payload (by omega) hmax s11 ha11
    obtain ⟨s13, hst13, ha13, hco13, hx12_13, hr13⟩ := exec_build_tag_setup payload {pc_fst_setup} 65 7#12 10#12 s12 ha12 (by decide) (by decide) (by decide) hc{pc_fst_setup} hc{pc_fst_setup + 1} hc{pc_fst_setup + 2} hc{pc_fst_setup + 3} hc{pc_fst_setup + 4} hc{pc_fst_setup + 5}
    obtain ⟨s14, hst14, ha14, hco14, hx15_14, hr14⟩ := {lift_for('ld_first_act')} payload s13 ha13 (by decide) (by decide) (by decide) (ld_first_act s13 ha13.1 ha13.2.1)
    obtain ⟨s15, hst15, ha15, hco15, hr15⟩ := exec_jal payload {pc_fst_jmp} {pc_tail} {j21(pc_fst_jmp, pc_tail)} s14 ha14 (by decide) hc{pc_fst_jmp} (by decide) rfl
    have hst_c : K1Steps s7 s15 := k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans (k1Steps_trans hst8 hst9) hst10) hst11) hst12) hst13) hst14) hst15
    have hco_c : s15.cost.le (s7.cost + {{ alu := 80, mem := 10, branch := 10, mulDiv := 0 }}) := by
      rw [hco15, hco14, hco13, hco12, hco11, hco10]
      have h1 := CostVec.add_le_add hco9 (CostVec.le_refl ({{ alu := {const_meta['ld_first_w88_hi'][0] + 4 + block_costs['blk_first_code2'][0] + 6 + const_meta['ld_first_act'][0]}, mem := {1 + block_costs['blk_first_code2'][1]}, branch := 1, mulDiv := 0 }} : CostVec))
      rw [hco8] at h1; simp only [CostVec.add_assoc] at h1 ⊢
      exact CostVec.le_trans h1 (CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩)
    have htail : K1Halts s15 {{ alu := 74 + {cert_magic_alu} + 3 * 91, mem := 28 + 91, branch := 51 + 91, mulDiv := 9 + 91 }} (SoundPayloadWithCert payload) False := by
      apply exec_common_tail payload 65 91 1 0 5 1 0 0 2 0 1 0 0 0 {fmt_bv64(ACT_FIRST)} (s15.getReg .x14)
        (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s15 ha15 ((hr15 .x12).trans ((hr14 .x12 (by decide)).trans hx12_13)) rfl ((hr15 .x15).trans hx15_14)
        (SoundPayloadWithCert payload) False
      · intro h28 hct
        rw [hr15 .x28, hr14 .x28 (by decide), hr13 .x28 (by decide), hacc12, hacc11, hr10 .x28 (by decide), hr9 .x28 (by decide), hacc8, hr7 .x28 (by decide), hacc6, hacc5, hacc4, hr3 .x28 (by decide), hr2 .x28 (by decide), hacc1, h28_0] at h28
        obtain ⟨⟨⟨⟨⟨⟨⟨hsh, hfs1⟩, hw_32⟩, hw_52⟩, hfs2⟩, hfc1⟩, hw_88⟩, hfc2⟩ := h28
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='        ')}
{emit_unpack_blk_ok('hfs1', block_checks['blk_first_spec1'], indent='        ')}
{emit_unpack_blk_ok('hfs2', block_checks['blk_first_spec2'], indent='        ')}
{emit_unpack_blk_ok('hfc1', block_checks['blk_first_code1'], indent='        ')}
{emit_unpack_blk_ok('hfc2', block_checks['blk_first_code2'], indent='        ')}
        obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 65 91 1 0 5 1 0 0 2 0 1 0 0 0 _ (by omega) (by decide) (by decide) hct
        have hsp_drop := {build_drop_chain_expr(0, 65, fst_spec_pmap)}
        rw [List.drop_zero] at hsp_drop
        have hsp_dec : decodeSpecWirePrefix payload = some (firstSpec (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (cmpOfWord (payload[19]'(by omega))) (tieOfWord (payload[59]'(by omega))) (BudgetFromWords (payload[60]'(by omega)) (payload[61]'(by omega)) (payload[62]'(by omega)) (payload[63]'(by omega)) (payload[64]'(by omega))), payload.drop 65) :=
          (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_first _ _ _ _ _ _ _ _ _ (payload.drop 65) (by omega) (by omega) hct.2.2.2.2.1)
        have hcd_drop := {build_drop_chain_expr(86, 91, fst_code_pmap)}
        have hunp : unpackInstWords (payload[85]'(by omega)).toNat (payload.drop 86) = some (firstWords (cmpOfWord (payload[19]'(by omega))), payload.drop 91) := by
          rw [hw_85, hcd_drop]; exact unpack_first _ _
        exact soundPayloadWithCert_of_parts payload 65 91 _ (firstWords _) _ hsp_dec hcb_dec (by omega) (by rw [hw_85]; decide) hunp
          (totalCorrect_pure_cost_mono (first_totalCorrect _ _ _ _ _) hcb_val hdom)
          ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
          (first_nonVacuous _ _ hmin1 hminmax hmax1024 _ _ _) (by omega) hmag
      · exact False.elim
    rcases hst_c with ⟨n0, hn0⟩; rcases htail with ⟨n1, sf, hn1, hpc, hcost, hacc, _⟩
    refine ⟨n0 + n1, sf, by rw [stepN_add, hn0]; exact hn1, hpc, ?_, hacc, False.elim⟩
    exact CostVec.le_trans hcost (CostVec.le_trans (CostVec.add_le_add hco_c (CostVec.le_refl _))
      (by simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
  rcases hst_mid with ⟨n0, hn0⟩; rcases htail_tie with ⟨n1, sf, hn1, hpc, hcost, hacc, _⟩
  refine ⟨n0 + n1, sf, by rw [stepN_add, hn0]; exact hn1, hpc, ?_, hacc, False.elim⟩
  exact CostVec.le_trans hcost (CostVec.le_trans (CostVec.add_le_add hco_mid (CostVec.le_refl _))
    (by simp only [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩))
""")

    # ------------------------------------------------------------------
    # Family 7: BinarySearch (`fam_bsearch` @ pc=768, len=109, specLen=76, prefixLen=106)
    # ------------------------------------------------------------------
    bs_spec_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_single_hdr"] + block_checks["blk_bsearch_body"] if idx < 76}
    bs_code_pmap = {idx: f"hw_{idx}" for idx, _ in block_checks["blk_bsearch_body"] if idx >= 97}
    pc_bs_setup = m["bsearch_setup"]
    bs_tag = lib.make_family_tag(lib.FAM_BSEARCH, 0, 17)
    bs_cons = " :: ".join("_" for _ in range(76))
    parts.append(f"""
private theorem exec_fam_bsearch (payload : List Word) (hlen : payload.length = 109)
    (hmin1 : 1 ≤ (payload[2]'(by omega)).toNat)
    (hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
    (hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)
    (s0 : MachineState) (ha0 : K1At payload s0 {m['fam_bsearch']})
    (h28_0 : s0.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega)) :
    K1Halts s0 {{ alu := 900, mem := 230, branch := 250, mulDiv := 125 }}
      (SoundPayloadWithCert payload) False := by
  have hmax : payload.length ≤ MAX_ARRAY_LEN := by rw [hlen]; decide
  obtain ⟨s1, hst1, ha1, hco1, _, hacc1⟩ := blk_bsearch_body payload (by omega) hmax s0 ha0
  obtain ⟨s2, hst2, ha2, hco2, hx12_2, hr2⟩ := exec_set_x12_ptr payload {pc_bs_setup} 76 s1 ha1 (by decide) (by decide) (by decide) hc{pc_bs_setup}
  obtain ⟨s3, hst3, ha3, hco3, hx14_3, hr3⟩ := {lift_for('ld_bsearch_tag')} payload s2 ha2 (by decide) (by decide) (by decide) (ld_bsearch_tag s2 ha2.1 ha2.2.1)
  obtain ⟨s4, hst4, ha4, hco4, hx15_4, hr4⟩ := {lift_for('ld_bsearch_act')} payload s3 ha3 (by decide) (by decide) (by decide) (ld_bsearch_act s3 ha3.1 ha3.2.1)
  have hst_all : K1Steps s0 s4 := k1Steps_trans (k1Steps_trans (k1Steps_trans hst1 hst2) hst3) hst4
  have hco_all : s4.cost = s0.cost + {{ alu := {block_costs['blk_bsearch_body'][0] + 1 + const_meta['ld_bsearch_tag'][0] + const_meta['ld_bsearch_act'][0]}, mem := {block_costs['blk_bsearch_body'][1]}, branch := {block_costs['blk_bsearch_body'][2]}, mulDiv := 0 }} := by
    rw [hco4, hco3, hco2, hco1]; simp [CostVec.add_assoc]; rfl
  refine k1Halts_pre (c1 := {{ alu := 74 + {cert_magic_alu} + 3 * 106, mem := 28 + 106, branch := 51 + 106, mulDiv := 9 + 106 }}) hst_all hco_all ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_common_tail payload 76 106 0 5 8 0 1 1 0 4 5 0 0 0 {fmt_bv64(ACT_BSEARCH)} {fmt_bv64(bs_tag)}
    (by omega) hmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s4 ha4 ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_2))
    ((hr4 .x14 (by decide)).trans hx14_3) hx15_4 (SoundPayloadWithCert payload) False ?_ False.elim
  intro h28 hct
  rw [hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hacc1, h28_0] at h28
  obtain ⟨hsh, hbs⟩ := h28
{emit_unpack_blk_ok('hsh', block_checks['blk_single_hdr'], indent='  ')}
{emit_unpack_blk_ok('hbs', block_checks['blk_bsearch_body'], indent='  ')}
  obtain ⟨hcb_dec, hcb_val, hbud_val, hdom, htot, hmag⟩ := decodeCostBound_of_commonTail payload 76 106 0 5 8 0 1 1 0 4 5 0 0 0 {fmt_bv64(bs_tag)} (by omega) (by decide) (by decide) hct
  have hsp_drop := {build_drop_chain_expr(0, 76, bs_spec_pmap)}
  rw [List.drop_zero] at hsp_drop
  have hsp_dec : decodeSpecWirePrefix payload = some (bsearchSpec (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat (BudgetFromWords (payload[71]'(by omega)) (payload[72]'(by omega)) (payload[73]'(by omega)) (payload[74]'(by omega)) (payload[75]'(by omega))), payload.drop 76) :=
    (congrArg decodeSpecWirePrefix hsp_drop).trans (decodeSpecWirePrefix_bsearch _ _ _ _ _ _ _ (payload.drop 76) hct.2.2.2.2.1)
  have hcd_drop := {build_drop_chain_expr(97, 106, bs_code_pmap)}
  have hunp : unpackInstWords (payload[96]'(by omega)).toNat (payload.drop 97) = some (bsearchWords, payload.drop 106) := by
    rw [hw_96, hcd_drop]; exact unpack_bsearch _
  exact soundPayloadWithCert_of_parts payload 76 106 _ bsearchWords _ hsp_dec hcb_dec (by omega) (by rw [hw_96]; decide) hunp
    (totalCorrect_pure_cost_mono (bsearch_totalCorrect _ _ _) hcb_val hdom)
    ⟨hcb_val, hbud_val (by decide), fun n _ _ => htot n⟩
    (bsearch_nonVacuous _ _ hmin1 hminmax hmax1024 _) (by omega) hmag
""")

    return "\n".join(parts)


def emit_k1_main_lean(b: K1Builder, witnesses: Dict[str, List[int]]) -> str:
    """Emit Section 4: entry/dispatch, entropy lift, witness decoders, and `checker_sound`."""
    m = b.marks
    pc_rej = m["reject"]
    pc_sb = m["single_bounds"]
    pc_sd = m["single_dispatch"]
    pc_l61 = m["fam_len61"]
    pc_sum = m["fam_sum"]
    pc_cnt = m["fam_count"]
    pc_ext_s = m["fam_ext_single_pre"]
    pc_ext = m["fam_ext"]
    pc_con = m["fam_contains"]
    pc_dot = m["fam_dot"]
    pc_fst = m["fam_first"]
    pc_bs = m["fam_bsearch"]

    def br13(src: int, dst: int) -> str:
        return lib.fmt_bv(13, (dst - src) * 4)

    return f"""
/-! ## Section 4: Top-Level Entry Dispatch, Entropy Lift & Hardened `CheckerSound` -/

private theorem exec_dispatch_len (payload : List Word) (pc targetLen dstPc : Nat) (imm : BitVec 13)
    (s0 : MachineState) (ha0 : K1At payload s0 pc) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hpc : pc < 1017) (htlen : targetLen < 2048) (hdst : dstPc < 1020)
    (h1 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * pc)) = some (encode (.ADDI .x5 .x0 (BitVec.ofNat 12 targetLen))))
    (h2 : K1Code (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) = some (encode (.BEQ .x11 .x5 imm)))
    (hv : imm.toNat % 2 = 0)
    (htgt : (CODE_BASE + BitVec.ofNat 64 (4 * (pc + 1))) + BitVec.signExtend 64 imm = CODE_BASE + BitVec.ofNat 64 (4 * dstPc))
    (P_acc P_exact : Prop) (cHit cMiss totCost : CostVec)
    (hHit : ∀ s1, K1At payload s1 dstPc → payload.length = targetLen →
      (∀ r, r ≠ .x5 → s1.getReg r = s0.getReg r) → K1Halts s1 cHit P_acc P_exact)
    (hMiss : ∀ s1, K1At payload s1 (pc + 2) → payload.length ≠ targetLen →
      (∀ r, r ≠ .x5 → s1.getReg r = s0.getReg r) → K1Halts s1 cMiss P_acc P_exact)
    (hh_ok : ({{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} + cHit).le totCost)
    (hm_ok : ({{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} + cMiss).le totCost) :
    K1Halts s0 totCost P_acc P_exact := by
  obtain ⟨hp0, hcd0, hm0, hx1_0, hx10_0, hx11_0⟩ := ha0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide)
    (step_ADDI s0 .x5 .x0 (BitVec.ofNat 12 targetLen) (by rw [hcd0, hp0]; exact h1))
  rw [hp0, code_pc_add4 pc (by omega)] at hp1; rw [hcd0] at hcd1; rw [hm0] at hm1
  have h5_eq : s1.getReg .x5 = BitVec.ofNat 64 targetLen := by
    rw [reg_eq hr1, MachineState.getReg_x0, BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat]
    have ht : (BitVec.ofNat 12 targetLen).toNat = targetLen := Nat.mod_eq_of_lt (by omega)
    have hmsb : (BitVec.ofNat 12 targetLen).msb = false := by rw [BitVec.msb_eq_decide, ht]; exact decide_eq_false (by omega)
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, ht]
    omega
  have h11_1 : s1.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne hr1 .x11 (by decide)).trans hx11_0
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_pc
    (step_BEQ s1 .x11 .x5 imm (by rw [hcd1, hp1]; exact h2) hv (fun _ => by rw [hp1, htgt]; exact isAlignedPC_code dstPc hdst))
  rw [hcd1] at hcd2; rw [hm1] at hm2
  have hst2 : K1Steps s0 s2 := k1Steps_trans (k1Steps_one hs1) (k1Steps_one hs2)
  have hco2t : s2.cost = s0.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by rw [hco2, hco1, CostVec.add_assoc]; rfl
  have hpr2 : ∀ r, r ≠ .x5 → s2.getReg r = s0.getReg r := fun r hr => (hr2 r).trans (reg_ne hr1 r hr)
  by_cases heq : payload.length = targetLen
  · rw [h11_1, h5_eq, heq, beq_self_eq_true] at hp2; simp only [↓reduceIte, hp1, htgt] at hp2
    have ha2 : K1At payload s2 dstPc := ⟨hp2, hcd2, hm2, (hpr2 .x1 (by decide)).trans hx1_0, (hpr2 .x10 (by decide)).trans hx10_0, (hpr2 .x11 (by decide)).trans hx11_0⟩
    exact k1Halts_pre hst2 hco2t (hHit s2 ha2 heq hpr2) hh_ok
  · have hbf : (BitVec.ofNat 64 payload.length == BitVec.ofNat 64 targetLen) = false := by
      apply beq_false_of_ne; intro hbv; have ht := congrArg BitVec.toNat hbv
      have hma : MAX_ARRAY_LEN = 1024 := rfl
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : payload.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : targetLen < 2 ^ 64)] at ht
      exact heq ht
    rw [h11_1, h5_eq, hbf] at hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp2
    rw [hp1, code_pc_add4 (pc + 1) (by omega)] at hp2
    have ha2 : K1At payload s2 (pc + 2) := ⟨hp2, hcd2, hm2, (hpr2 .x1 (by decide)).trans hx1_0, (hpr2 .x10 (by decide)).trans hx10_0, (hpr2 .x11 (by decide)).trans hx11_0⟩
    exact k1Halts_pre hst2 hco2t (hMiss s2 ha2 heq hpr2) hm_ok

private theorem exec_k1_default (payload : List Word)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    K1Halts (initPureState checkerWords {{ arrays := [payload], scalars := [] }})
      {{ alu := {K1_MAX_ALU}, mem := {K1_MAX_MEM}, branch := {K1_MAX_BR}, mulDiv := {K1_MAX_MD} }}
      (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2) := by
  let s0 := initPureState checkerWords {{ arrays := [payload], scalars := [] }}
  have ha0 : K1At payload s0 0 := ⟨by simp [s0, initPureState, initPureStateAtFrame, standardFrame], rfl, by simp [s0, initPureState, initPureStateAtFrame, standardFrame, K1Mem], rfl, rfl, rfl⟩
  -- pc=0: ADDI x28, x0, 0
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s0 .x28 .x0 0#12 (by rw [ha0.2.1, ha0.1]; exact hc0))
  rw [ha0.1, code_pc_add4 0 (by decide)] at hp1; rw [ha0.2.1] at hcd1; rw [ha0.2.2.1] at hm1
  have ha1 : K1At payload s1 1 := ⟨hp1, hcd1, hm1, (reg_ne hr1 .x1 (by decide)).trans ha0.2.2.2.1, (reg_ne hr1 .x10 (by decide)).trans ha0.2.2.2.2.1, (reg_ne hr1 .x11 (by decide)).trans ha0.2.2.2.2.2⟩
  have h28_1 : s1.getReg .x28 = 0#64 := by rw [reg_eq hr1, MachineState.getReg_x0]; rfl
  refine k1Halts_pre (c1 := {{ alu := 1020, mem := 256, branch := 288, mulDiv := 128 }}) (k1Steps_one hs1) hco1 ?_ ⟨by decide, by decide, by decide, by decide⟩
  -- pc=1..2: if len == 73 -> fam_dot
  apply exec_dispatch_len payload 1 73 {pc_dot} {br13(2, pc_dot)} s1 ha1 hmax (by decide) (by decide) (by decide)
    hc1 hc2 (by decide) rfl (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
    {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }} {{ alu := 1010, mem := 256, branch := 285, mulDiv := 128 }} _
    (fun sd had h73 hrd => k1Halts_mono (exec_fam_dot payload h73 sd had ((hrd .x28 (by decide)).trans h28_1)) (CostVec.le_refl _) id (fun h => by rcases h with rfl | rfl <;> simp [posPayload1, posPayload2] at h73))
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s2 ha2 _ hr2
  -- pc=3..4: if len < 57 -> reject
  obtain ⟨hp2, hcd2, hm2, hx1_2, hx10_2, hx11_2⟩ := ha2
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x5 .x0 57#12 (by rw [hcd2, hp2]; exact hc3))
  rw [hp2, code_pc_add4 3 (by decide)] at hp3; rw [hcd2] at hcd3; rw [hm2] at hm3
  have ha3 : K1At payload s3 4 := ⟨hp3, hcd3, hm3, (reg_ne hr3 .x1 (by decide)).trans hx1_2, (reg_ne hr3 .x10 (by decide)).trans hx10_2, (reg_ne hr3 .x11 (by decide)).trans hx11_2⟩
  have h3_11 : (s3.getReg .x11).toNat = payload.length := by rw [(reg_ne hr3 .x11 (by decide)).trans hx11_2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : MAX_ARRAY_LEN = 1024 := rfl; omega)]
  have h3_5 : (s3.getReg .x5).toNat = 57 := by rw [reg_eq hr3, MachineState.getReg_x0]; rfl
  refine k1Halts_pre (c1 := {{ alu := 1005, mem := 256, branch := 285, mulDiv := 128 }}) (k1Steps_one hs3) hco3 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_guard_bltu_rej payload 4 .x11 .x5 {br13(4, pc_rej)} s3 ha3 (by decide) hc4 (by decide) rfl
    (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
    {{ alu := 1005, mem := 256, branch := 284, mulDiv := 128 }} {{ alu := 1005, mem := 256, branch := 285, mulDiv := 128 }}
    (fun h => by rw [h3_11, h3_5]; rcases h with rfl | rfl <;> decide)
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s4 ha4 hr4 h57W
  have hlen57 : 57 ≤ payload.length := by rw [h3_11, h3_5] at h57W; exact h57W
  -- pc=5..15: blk_single_hdr
  obtain ⟨s5, hst5, ha5, hco5, _, hacc5⟩ := blk_single_hdr payload hlen57 hmax s4 ha4
  have h28_5 : s5.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload hlen57 := by
    rw [hacc5, hr4 .x28, reg_ne hr3 .x28 (by decide), hr2 .x28 (by decide), h28_1]
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  -- pc=15..17: load w[2] -> x18, w[3] -> x19
  obtain ⟨s6, hst6, ha6, hco6, h18_6, hr6⟩ := exec_ld_in payload {pc_sb} 2 .x18 s5 ha5 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_sb}
  obtain ⟨s7, hst7, ha7, hco7, h19_7, hr7⟩ := exec_ld_in payload {pc_sb + 1} 3 .x19 s6 ha6 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_sb + 1}
  have hst_sb : K1Steps s4 s7 := k1Steps_trans (k1Steps_trans hst5 hst6) hst7
  have hco_sb : s7.cost = s4.cost + {{ alu := 6, mem := 6, branch := 0, mulDiv := 0 }} := by rw [hco7, hco6, hco5]; simp [CostVec.add_assoc]; rfl
  have h7_18 : s7.getReg .x18 = payload[2]'(by omega) := (hr7 .x18 (by decide)).trans h18_6
  have h7_28 : s7.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload hlen57 := by rw [hr7 .x28 (by decide), hr6 .x28 (by decide)]; exact h28_5
  refine k1Halts_pre (c1 := {{ alu := 990, mem := 248, branch := 280, mulDiv := 128 }}) hst_sb hco_sb ?_ ⟨by decide, by decide, by decide, by decide⟩
  -- pc=17..20: single_bounds guards (1 <= w2 <= w3 <= 1024)
  apply exec_guard_beq_rej payload {pc_sb + 2} .x18 .x0 {br13(pc_sb + 2, pc_rej)} s7 ha7 (by decide) hc{pc_sb + 2} (by decide) rfl
    (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
    {{ alu := 990, mem := 248, branch := 279, mulDiv := 128 }} {{ alu := 990, mem := 248, branch := 280, mulDiv := 128 }}
    (fun h => h.elim (fun h1 => by rw [h7_18, MachineState.getReg_x0]; subst h1; change posPayload1[2]'(by decide) ≠ 0#64; decide)
                     (fun h2 => by rw [h7_18, MachineState.getReg_x0]; subst h2; change posPayload2[2]'(by decide) ≠ 0#64; decide))
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s8 ha8 hr8 hw2ne
  have hmin1 : 1 ≤ (payload[2]'(by omega)).toNat := pos_of_ne_zero (by rw [h7_18, MachineState.getReg_x0] at hw2ne; exact hw2ne)
  apply exec_guard_bltu_rej payload {pc_sb + 3} .x19 .x18 {br13(pc_sb + 3, pc_rej)} s8 ha8 (by decide) hc{pc_sb + 3} (by decide) rfl
    (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
    {{ alu := 990, mem := 248, branch := 278, mulDiv := 128 }} _
    (fun h => h.elim (fun h1 => by rw [(hr8 .x18).trans h7_18, (hr8 .x19).trans h19_7]; subst h1; change (posPayload1[2]'(by decide)).toNat ≤ (posPayload1[3]'(by decide)).toNat; decide)
                     (fun h2 => by rw [(hr8 .x18).trans h7_18, (hr8 .x19).trans h19_7]; subst h2; change (posPayload2[2]'(by decide)).toNat ≤ (posPayload2[3]'(by decide)).toNat; decide))
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro s9 ha9 hr9 hminmaxW
  have hminmax : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by rw [(hr8 .x18).trans h7_18, (hr8 .x19).trans h19_7] at hminmaxW; exact hminmaxW
  obtain ⟨hp9, hcd9, hm9, hx1_9, hx10_9, hx11_9⟩ := ha9
  obtain ⟨s10, hs10, hp10, hcd10, hm10, hco10, hr10⟩ := mk_step_reg (by decide) (step_ADDI s9 .x5 .x0 1025#12 (by rw [hcd9, hp9]; exact hc{pc_sb + 4}))
  rw [hp9, code_pc_add4 {pc_sb + 4} (by decide)] at hp10; rw [hcd9] at hcd10; rw [hm9] at hm10
  have ha10 : K1At payload s10 {pc_sb + 5} := ⟨hp10, hcd10, hm10, (reg_ne hr10 .x1 (by decide)).trans hx1_9, (reg_ne hr10 .x10 (by decide)).trans hx10_9, (reg_ne hr10 .x11 (by decide)).trans hx11_9⟩
  have h10_19 : s10.getReg .x19 = payload[3]'(by omega) := (reg_ne hr10 .x19 (by decide)).trans ((hr9 .x19).trans ((hr8 .x19).trans h19_7))
  have h10_5 : (s10.getReg .x5).toNat = 1025 := by rw [reg_eq hr10, MachineState.getReg_x0]; rfl
  refine k1Halts_pre (c1 := {{ alu := 980, mem := 248, branch := 276, mulDiv := 128 }}) (k1Steps_one hs10) hco10 ?_ ⟨by decide, by decide, by decide, by decide⟩
  apply exec_guard_bgeu_rej payload {pc_sb + 5} .x19 .x5 {br13(pc_sb + 5, pc_rej)} s10 ha10 (by decide) hc{pc_sb + 5} (by decide) rfl
    (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
    {{ alu := 980, mem := 248, branch := 275, mulDiv := 128 }} {{ alu := 980, mem := 248, branch := 276, mulDiv := 128 }}
    (fun h => h.elim (fun h1 => by rw [h10_19, h10_5]; subst h1; change (posPayload1[3]'(by decide)).toNat < 1025; decide)
                     (fun h2 => by rw [h10_19, h10_5]; subst h2; change (posPayload2[3]'(by decide)).toNat < 1025; decide))
    ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  intro sd0 had0 hrd0 hmaxW
  have hmax1024 : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN := by rw [h10_19, h10_5] at hmaxW; exact Nat.le_of_lt_succ hmaxW
  have hpr_sd0 : ∀ r, r ≠ .x5 → sd0.getReg r = s7.getReg r := fun r hr => (hrd0 r).trans ((reg_ne hr10 r hr).trans ((hr9 r).trans (hr8 r)))
  -- pc=21..33: single_dispatch (61 -> fam_len61, 68 -> fam_ext, 70 -> fam_contains, 94 -> fam_first, 109 -> fam_bsearch, 57 -> fam_sum)
  apply exec_dispatch_len payload {pc_sd} 61 {pc_l61} {br13(pc_sd + 1, pc_l61)} sd0 had0 hmax (by decide) (by decide) (by decide)
    hc{pc_sd} hc{pc_sd + 1} (by decide) rfl (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
    {{ alu := 950, mem := 230, branch := 260, mulDiv := 125 }} {{ alu := 970, mem := 245, branch := 270, mulDiv := 128 }} _
    ?_ ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
  · -- len = 61 -> fam_len61: LD x5 w[4]; BEQ x5 x0 -> ext_single, else XORI 1; OR x28 -> fam_count
    intro sl0 hal0 h61 hrl0
    obtain ⟨sl1, hstl1, hal1, hcol1, h5_l1, hrl1⟩ := exec_ld_in payload {pc_l61} 4 .x5 sl0 hal0 (by decide) (by decide) (by decide) (by decide) (by omega) hmax (by decide) (by decide) hc{pc_l61}
    obtain ⟨hpl1, hcdl1, hml1, hx1l1, hx10l1, hx11l1⟩ := hal1
    have hbr_es : sl1.pc + BitVec.signExtend 64 {br13(pc_l61 + 1, pc_ext_s)} = CODE_BASE + BitVec.ofNat 64 (4 * {pc_ext_s}) := by rw [hpl1]; rfl
    obtain ⟨sl2, hsl2, hpl2, hcdl2, hml2, hcol2, hrl2⟩ := mk_step_pc (step_BEQ sl1 .x5 .x0 {br13(pc_l61 + 1, pc_ext_s)} (by rw [hcdl1, hpl1]; exact hc{pc_l61 + 1}) (by decide) (fun _ => by rw [hbr_es]; exact isAlignedPC_code {pc_ext_s} (by decide)))
    rw [hcdl1] at hcdl2; rw [hml1] at hml2
    have hst_l2 : K1Steps sl0 sl2 := k1Steps_trans hstl1 (k1Steps_one hsl2)
    have hco_l2 : sl2.cost = sl0.cost + {{ alu := 0, mem := 1, branch := 1, mulDiv := 0 }} := by rw [hcol2, hcol1, CostVec.add_assoc]; rfl
    have hpr_l2 : ∀ r, r ≠ .x5 → sl2.getReg r = s7.getReg r := fun r hr => (hrl2 r).trans ((hrl1 r hr).trans ((hrl0 r hr).trans (hpr_sd0 r hr)))
    by_cases hw4 : payload[4]'(by omega) = 0#64
    · rw [h5_l1, MachineState.getReg_x0, hw4, beq_self_eq_true] at hpl2; simp only [↓reduceIte, hbr_es] at hpl2
      have hal2 : K1At payload sl2 {pc_ext_s} := ⟨hpl2, hcdl2, hml2, (hrl2 .x1).trans hx1l1, (hrl2 .x10).trans hx10l1, (hrl2 .x11).trans hx11l1⟩
      refine k1Halts_pre hst_l2 hco_l2 (k1Halts_mono (exec_fam_ext_single payload h61 sl2 hal2 ((hpr_l2 .x18 (by decide)).trans h7_18) ((hpr_l2 .x19 (by decide)).trans h19_7) (by rw [hpr_l2 .x28 (by decide)]; exact h7_28) hw4) (CostVec.le_refl _) id ?_) ⟨by decide, by decide, by decide, by decide⟩
      rintro (rfl | rfl)
      · simp [posPayload1] at h61
      · rfl
    · rw [h5_l1, MachineState.getReg_x0, beq_false_of_ne hw4] at hpl2; simp only [Bool.false_eq_true, ↓reduceIte] at hpl2
      rw [hpl1, code_pc_add4 {pc_l61 + 1} (by decide)] at hpl2
      have hal2 : K1At payload sl2 {pc_l61 + 2} := ⟨hpl2, hcdl2, hml2, (hrl2 .x1).trans hx1l1, (hrl2 .x10).trans hx10l1, (hrl2 .x11).trans hx11l1⟩
      obtain ⟨sl3, hstl3, hal3, hcol3, hrl3, haccl3⟩ := exec_xori_or28 payload {pc_l61 + 2} .x5 1#12 sl2 hal2 (by decide) hc{pc_l61 + 2} hc{pc_l61 + 3}
      have hst_l3 : K1Steps sl0 sl3 := k1Steps_trans hst_l2 hstl3
      have hco_l3 : sl3.cost = sl0.cost + {{ alu := 2, mem := 1, branch := 1, mulDiv := 0 }} := by rw [hcol3, hco_l2, CostVec.add_assoc]; rfl
      have h28_l3 : sl3.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega) ∧ payload[4]'(by omega) = 1#64 := by
        rw [haccl3, hpr_l2 .x28 (by decide), h7_28, hrl2 .x5, h5_l1]; rfl
      refine k1Halts_pre hst_l3 hco_l3 (k1Halts_mono (exec_fam_count payload h61 hmin1 hminmax hmax1024 sl3 hal3 h28_l3) (CostVec.le_refl _) id ?_) ⟨by decide, by decide, by decide, by decide⟩
      rintro (rfl | rfl)
      · simp [posPayload1] at h61
      · exact absurd rfl hw4
  · intro sd1 had1 hne61 hrd1
    apply exec_dispatch_len payload {pc_sd + 2} 68 {pc_ext} {br13(pc_sd + 3, pc_ext)} sd1 had1 hmax (by decide) (by decide) (by decide)
      hc{pc_sd + 2} hc{pc_sd + 3} (by decide) rfl (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
      {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }} {{ alu := 960, mem := 240, branch := 268, mulDiv := 128 }} _
      (fun se hae h68 hre => k1Halts_mono (exec_fam_ext_full payload h68 hmin1 hminmax hmax1024 se hae (by rw [hre .x28 (by decide), hrd1 .x28 (by decide), hpr_sd0 .x28 (by decide)]; exact h7_28)) (CostVec.le_refl _) id (fun h => by rcases h with rfl | rfl <;> simp [posPayload1, posPayload2] at h68))
      ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    intro sd2 had2 _ hrd2
    apply exec_dispatch_len payload {pc_sd + 4} 70 {pc_con} {br13(pc_sd + 5, pc_con)} sd2 had2 hmax (by decide) (by decide) (by decide)
      hc{pc_sd + 4} hc{pc_sd + 5} (by decide) rfl (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
      {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }} {{ alu := 950, mem := 238, branch := 266, mulDiv := 128 }} _
      (fun se hae h70 hre => k1Halts_mono (exec_fam_contains payload h70 hmin1 hminmax hmax1024 se hae (by rw [hre .x28 (by decide), hrd2 .x28 (by decide), hrd1 .x28 (by decide), hpr_sd0 .x28 (by decide)]; exact h7_28)) (CostVec.le_refl _) id (fun h => by rcases h with rfl | rfl <;> simp [posPayload1, posPayload2] at h70))
      ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    intro sd3 had3 _ hrd3
    apply exec_dispatch_len payload {pc_sd + 6} 94 {pc_fst} {br13(pc_sd + 7, pc_fst)} sd3 had3 hmax (by decide) (by decide) (by decide)
      hc{pc_sd + 6} hc{pc_sd + 7} (by decide) rfl (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
      {{ alu := 900, mem := 210, branch := 250, mulDiv := 120 }} {{ alu := 940, mem := 236, branch := 264, mulDiv := 128 }} _
      (fun se hae h94 hre => k1Halts_mono (exec_fam_first payload h94 hmin1 hminmax hmax1024 se hae (by rw [hre .x28 (by decide), hrd3 .x28 (by decide), hrd2 .x28 (by decide), hrd1 .x28 (by decide), hpr_sd0 .x28 (by decide)]; exact h7_28)) (CostVec.le_refl _) id (fun h => by rcases h with rfl | rfl <;> simp [posPayload1, posPayload2] at h94))
      ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    intro sd4 had4 _ hrd4
    apply exec_dispatch_len payload {pc_sd + 8} 109 {pc_bs} {br13(pc_sd + 9, pc_bs)} sd4 had4 hmax (by decide) (by decide) (by decide)
      hc{pc_sd + 8} hc{pc_sd + 9} (by decide) rfl (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
      {{ alu := 900, mem := 230, branch := 250, mulDiv := 125 }} {{ alu := 930, mem := 230, branch := 260, mulDiv := 125 }} _
      (fun se hae h109 hre => k1Halts_mono (exec_fam_bsearch payload h109 hmin1 hminmax hmax1024 se hae (by rw [hre .x28 (by decide), hrd4 .x28 (by decide), hrd3 .x28 (by decide), hrd2 .x28 (by decide), hrd1 .x28 (by decide), hpr_sd0 .x28 (by decide)]; exact h7_28)) (CostVec.le_refl _) id (fun h => by rcases h with rfl | rfl <;> simp [posPayload1, posPayload2] at h109))
      ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    intro sd5 had5 _ hrd5
    -- pc=31..32: ADDI x5, x0, 57; BNE x11, x5 -> reject; fallthrough -> fam_sum!
    obtain ⟨hpd5, hcdd5, hmd5, hx1d5, hx10d5, hx11d5⟩ := had5
    obtain ⟨sd6, hsd6, hpd6, hcdd6, hmd6, hcod6, hrd6⟩ := mk_step_reg (by decide) (step_ADDI sd5 .x5 .x0 57#12 (by rw [hcdd5, hpd5]; exact hc{pc_sd + 10}))
    rw [hpd5, code_pc_add4 {pc_sd + 10} (by decide)] at hpd6; rw [hcdd5] at hcdd6; rw [hmd5] at hmd6
    have had6 : K1At payload sd6 {pc_sd + 11} := ⟨hpd6, hcdd6, hmd6, (reg_ne hrd6 .x1 (by decide)).trans hx1d5, (reg_ne hrd6 .x10 (by decide)).trans hx10d5, (reg_ne hrd6 .x11 (by decide)).trans hx11d5⟩
    have h6_11 : sd6.getReg .x11 = BitVec.ofNat 64 payload.length := (reg_ne hrd6 .x11 (by decide)).trans hx11d5
    have h6_5 : sd6.getReg .x5 = BitVec.ofNat 64 57 := by rw [reg_eq hrd6, MachineState.getReg_x0]; rfl
    refine k1Halts_pre (c1 := {{ alu := 920, mem := 230, branch := 258, mulDiv := 125 }}) (k1Steps_one hsd6) hcod6 ?_ ⟨by decide, by decide, by decide, by decide⟩
    apply exec_guard_bne_rej payload {pc_sd + 11} .x11 .x5 {br13(pc_sd + 11, pc_rej)} sd6 had6 (by decide) hc{pc_sd + 11} (by decide) rfl
      (SoundPayloadWithCert payload) (payload = posPayload1 ∨ payload = posPayload2)
      {{ alu := 900, mem := 200, branch := 250, mulDiv := 120 }} {{ alu := 920, mem := 230, branch := 258, mulDiv := 125 }}
      (fun h => h.elim (fun h1 => by rw [h6_11, h6_5, h1]; rfl)
                       (fun h2 => absurd (by rw [h2]; rfl) hne61))
      ?_ ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    intro sd7 had7 hrd7 h57bv
    have h57 : payload.length = 57 := by
      rw [h6_11, h6_5] at h57bv; have ht := congrArg BitVec.toNat h57bv
      have hma : MAX_ARRAY_LEN = 1024 := rfl
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : payload.length < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 57 < 2 ^ 64)] at ht
      exact ht
    have h28_d7 : sd7.getReg .x28 = 0#64 ↔ blk_single_hdr_OK payload (by omega) := by
      rw [hrd7 .x28, reg_ne hrd6 .x28 (by decide), hrd5 .x28 (by decide), hrd4 .x28 (by decide), hrd3 .x28 (by decide), hrd2 .x28 (by decide), hrd1 .x28 (by decide), hpr_sd0 .x28 (by decide)]; exact h7_28
    exact k1Halts_mono (exec_fam_sum payload h57 hmin1 hminmax hmax1024 sd7 had7 h28_d7) (CostVec.le_refl _) id
      (fun h => h.elim id (fun h2 => absurd (h2 ▸ h57) (by decide)))

private theorem lift_checker_entropy (payload : List Word)
    (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    ∃ steps s',
      stepN steps (initPureState checkerWords {{ arrays := [payload], scalars := [] }} entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (checkerCostBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 → SoundPayloadWithCert payload) ∧
      ((payload = posPayload1 ∨ payload = posPayload2) → s'.getReg .x10 = 0#64) := by
  obtain ⟨steps, s', hrun, hpc, hcost, hacc, hex⟩ := exec_k1_default payload hmax
  have hnoSeed : CodeNoSeed (initPureState checkerWords {{ arrays := [payload], scalars := [] }}).code :=
    codeNoSeed_loadWords CODE_BASE checkerWords checkerWords_noSeed
  obtain ⟨s2', hrun2, hregs, _, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hnoSeed hrun entropyTape seedOpstTape
  have hcost_eval : (CostVec.zero + {{ alu := {K1_MAX_ALU}, mem := {K1_MAX_MEM}, branch := {K1_MAX_BR}, mulDiv := {K1_MAX_MD} }}).le
      (checkerCostBound.eval payload.length) := by
    simp only [checkerCostBound, CostBound.eval, AxisBound.eval, ceilDiv_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have hx10_eq : s2'.getReg .x10 = s'.getReg .x10 := by simp [MachineState.getReg, hregs]
  exact ⟨steps, s2', hrun2, hpc2.trans hpc,
    by rw [hcost2]; exact CostVec.le_trans hcost hcost_eval,
    fun h0 => hacc (hx10_eq.symm.trans h0),
    fun h => hx10_eq.trans (hex h)⟩

private def posSpec1 : WrelaSpec :=
  sumSpec 1 64 .any {{ linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }}

private def posSpec2 : WrelaSpec :=
  extremumSpec false 1 1 .smallest {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }}

private theorem decode_posPayload1 :
    decodeCheckerInputWire posPayload1 = some (posSpec1, sumWords, sumBound) := by
  unfold decodeCheckerInputWire
  have hsp : decodeSpecWirePrefix posPayload1 = some (posSpec1, posPayload1.drop 28) :=
    decodeSpecWirePrefix_sum _ _ _ _ _ _ _ _ (posPayload1.drop 28) (by decide) (by decide)
  rw [hsp]; dsimp only
  have hcb : decodeCostBoundWirePrefix (posPayload1.drop 28) = some (sumBound, posPayload1.drop 48) := rfl
  rw [hcb]; dsimp only
  change (match unpackInstWords 9 (posPayload1.drop 49) with
    | some (candWords, _) => some (posSpec1, candWords, sumBound)
    | none => none) = some (posSpec1, sumWords, sumBound)
  have hd : posPayload1.drop 49 = posPayload1[49] :: posPayload1[50] :: posPayload1[51] :: posPayload1[52] :: posPayload1[53] :: posPayload1.drop 54 := rfl
  rw [hd]; exact congrArg (fun x => match x with | some (candWords, _) => some (posSpec1, candWords, sumBound) | none => none) (unpack_sum (posPayload1.drop 54))

private theorem decode_posPayload2 :
    decodeCheckerInputWire posPayload2 = some (posSpec2, extremumSingleWords, extremumSingleBound) := by
  unfold decodeCheckerInputWire
  have hsp : decodeSpecWirePrefix posPayload2 = some (posSpec2, posPayload2.drop 36) :=
    decodeSpecWirePrefix_extremum false _ _ _ _ _ _ _ _ (posPayload2.drop 36) (by decide) (by decide)
  rw [hsp]; dsimp only
  have hcb : decodeCostBoundWirePrefix (posPayload2.drop 36) = some (extremumSingleBound, posPayload2.drop 56) := rfl
  rw [hcb]; dsimp only
  change (match unpackInstWords 2 (posPayload2.drop 57) with
    | some (candWords, _) => some (posSpec2, candWords, extremumSingleBound)
    | none => none) = some (posSpec2, extremumSingleWords, extremumSingleBound)
  have hd : posPayload2.drop 57 = posPayload2[57] :: posPayload2.drop 58 := rfl
  rw [hd]; exact congrArg (fun x => match x with | some (candWords, _) => some (posSpec2, candWords, extremumSingleBound) | none => none) (unpack_ext_single (posPayload2.drop 58))

private theorem decode_negPayload1 :
    decodeCheckerInputWire negPayload1 = some (posSpec1, sumWords, sumBound) := by
  unfold decodeCheckerInputWire
  have hsp : decodeSpecWirePrefix negPayload1 = some (posSpec1, negPayload1.drop 28) :=
    decodeSpecWirePrefix_sum _ _ _ _ _ _ _ _ (negPayload1.drop 28) (by decide) (by decide)
  rw [hsp]; dsimp only
  have hcb : decodeCostBoundWirePrefix (negPayload1.drop 28) = some (sumBound, negPayload1.drop 48) := rfl
  rw [hcb]; dsimp only
  change (match unpackInstWords 9 (negPayload1.drop 49) with
    | some (candWords, _) => some (posSpec1, candWords, sumBound)
    | none => none) = some (posSpec1, sumWords, sumBound)
  have hd : negPayload1.drop 49 = negPayload1[49] :: negPayload1[50] :: negPayload1[51] :: negPayload1[52] :: negPayload1[53] :: negPayload1.drop 54 := rfl
  rw [hd]; exact congrArg (fun x => match x with | some (candWords, _) => some (posSpec1, candWords, sumBound) | none => none) (unpack_sum (negPayload1.drop 54))

private theorem decode_negPayload2 :
    decodeCheckerInputWire negPayload2 = some (posSpec2, extremumSingleWords, extremumSingleBound) := by
  unfold decodeCheckerInputWire
  have hsp : decodeSpecWirePrefix negPayload2 = some (posSpec2, negPayload2.drop 36) :=
    decodeSpecWirePrefix_extremum false _ _ _ _ _ _ _ _ (negPayload2.drop 36) (by decide) (by decide)
  rw [hsp]; dsimp only
  have hcb : decodeCostBoundWirePrefix (negPayload2.drop 36) = some (extremumSingleBound, negPayload2.drop 56) := rfl
  rw [hcb]; dsimp only
  change (match unpackInstWords 2 (negPayload2.drop 57) with
    | some (candWords, _) => some (posSpec2, candWords, extremumSingleBound)
    | none => none) = some (posSpec2, extremumSingleWords, extremumSingleBound)
  have hd : negPayload2.drop 57 = negPayload2[57] :: negPayload2.drop 58 := rfl
  rw [hd]; exact congrArg (fun x => match x with | some (candWords, _) => some (posSpec2, candWords, extremumSingleBound) | none => none) (unpack_ext_single (negPayload2.drop 58))

theorem checker_sound :
    WrelaCore.Constitution.CheckerSound checkerWords checkerCostBound := by
  refine ⟨⟨by decide, ?_⟩, by rw [checkerWords_len]; decide, ?_, ?_, ?_⟩
  · -- Part 1: Universal soundness over ALL (entropyTape, seedOpstTape)
    intro payload entropyTape seedOpstTape _ hmax
    obtain ⟨steps, s', hrun, hpc, hcost, hacc, _⟩ := lift_checker_entropy payload hmax entropyTape seedOpstTape
    exact ⟨steps, s', hrun, hpc, hcost, fun h0 => (hacc h0).1⟩
  · -- Part 3: Default-tape universal soundness
    intro payload _ hmax
    obtain ⟨steps, s', hrun, hpc, hcost, hacc, _⟩ := lift_checker_entropy payload hmax (fun _ => 0#64) (fun _ => .es16)
    exact ⟨steps, s', hrun, hpc, hcost, fun h0 => (hacc h0).1⟩
  · -- Part 4: 2 distinct accepted spec profiles (SumMod64 [1..64] vs Argmin n=1 [1..1]) under ALL tapes
    refine ⟨posPayload1, posPayload2, posSpec1, posSpec2, sumWords, extremumSingleWords, sumBound, extremumSingleBound,
      by decide, by decide, by decide, by decide, by decide, by decide, decode_posPayload1, decode_posPayload2, ?_, ?_⟩
    · intro et st
      obtain ⟨steps, s', hrun, hpc, hcost, _, hex⟩ := lift_checker_entropy posPayload1 (by decide) et st
      exact ⟨steps, s', hrun, hpc, hcost, hex (Or.inl rfl)⟩
    · intro et st
      obtain ⟨steps, s', hrun, hpc, hcost, _, hex⟩ := lift_checker_entropy posPayload2 (by decide) et st
      exact ⟨steps, s', hrun, hpc, hcost, hex (Or.inr rfl)⟩
  · -- Part 5: 2 distinct rejected payloads (tampered proof certificate magic = 0) under ALL tapes
    refine ⟨negPayload1, negPayload2, posSpec1, posSpec2, sumWords, extremumSingleWords, sumBound, extremumSingleBound,
      by decide, Or.inl (by decide), by decide, by decide, by decide, by decide, decode_negPayload1, decode_negPayload2, ?_, ?_⟩
    · intro et st
      obtain ⟨steps, s', hrun, hpc, hcost, hacc, _⟩ := lift_checker_entropy negPayload1 (by decide) et st
      exact ⟨steps, s', hrun, hpc, hcost, fun h0 => absurd ((hacc h0).2 (by decide)) (by decide)⟩
    · intro et st
      obtain ⟨steps, s', hrun, hpc, hcost, hacc, _⟩ := lift_checker_entropy negPayload2 (by decide) et st
      exact ⟨steps, s', hrun, hpc, hcost, fun h0 => absurd ((hacc h0).2 (by decide)) (by decide)⟩
"""


def emit_full_solution_lean(b: K1Builder, cmp_infos: Dict[str, Dict[str, int]]) -> str:
    words = [ins.word for ins in b.a.instrs]
    words_lean = lib.fmt_words_lean(words)
    c_lean = lib.cost_lean(K1_MAX_ALU, K1_MAX_MEM, K1_MAX_BR, K1_MAX_MD)
    witnesses = make_witness_payloads()

    # Sanity-check witnesses in the Python RV64IM simulator before emitting Lean!
    for wname, expected in [("pos1", 0), ("pos2", 0), ("neg1", 1), ("neg2", 1)]:
        rc, _, _, cost = lib.sim_rv64(words, witnesses[wname])
        assert rc == expected, f"witness {wname} sim rc={rc}, expected {expected}"
        assert cost[0] <= K1_MAX_ALU and cost[1] <= K1_MAX_MEM and cost[2] <= K1_MAX_BR and cost[3] <= K1_MAX_MD, (
            f"witness {wname} cost {cost} exceeds K1 bound"
        )

    header = f"""import WrelaCore.Constitution.Bridge

set_option maxRecDepth 4096

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def checkerWords : List (BitVec 32) := {words_lean}

def checkerCostBound : WrelaCore.Constitution.CostBound := {c_lean}

theorem checker_words_exact : checkerWords = {words_lean} := rfl

theorem checker_cost_exact : checkerCostBound = {c_lean} := rfl
"""
    fetch = lib.emit_chunked_fetch_and_noseed("checkerWords", b.a.instrs, chunk_sz=16)
    core = emit_k1_core_lean(b)
    blocks, block_checks, block_costs, const_meta = emit_k1_blocks_lean(b, cmp_infos)
    families = emit_k1_families_lean(b, block_checks, block_costs, const_meta, witnesses)
    main_sec = emit_k1_main_lean(b, witnesses)
    return header + lib.LEAN_ALL_TARGETS_AND_DECODERS + "\n" + fetch + core + blocks + families + main_sec


def run_self_test(b: K1Builder) -> None:
    """Simulate K1.bin on all 8 pure families (positive + negative cases)."""
    words = [ins.word for ins in b.a.instrs]
    assert len(words) <= 1020, f"word count {len(words)} > 1020"
    for pc, ins in enumerate(b.a.instrs):
        w = ins.word
        assert (w & 3) == 3, f"RVC at pc={pc}: {w:#x}"
        opc = w & 0x7F
        assert opc != 0x73, f"SYSTEM opcode at pc={pc}: {w:#x}"
        if opc == 0x67:
            assert w == 0x00008067, f"non-ret JALR at pc={pc}: {w:#x}"

    def make_payload(spec: List[int], cb: List[int], code: List[int], fam: int, mode: int) -> List[int]:
        pref = spec + cb + [len(code)] + lib.pack_inst_words(code)
        return pref + lib.make_cert_words(pref, fam, mode, len(code))

    pos_cases: List[Tuple[str, List[int]]] = []
    # 1. Sum (tight & loose & fractional budget)
    cb_sum = [2, 1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    pos_cases.append(("sum_tight", make_payload(lib.wire_sum(1, 64, 0, (4, 1, 0, 0, 5)), cb_sum, lib.TARGET_SUM_WORDS, lib.FAM_SUM, 0)))
    pos_cases.append(("sum_loose_frac", make_payload(lib.wire_sum(5, 1024, 2, (9, 2, 0, 0, 20)), cb_sum, lib.TARGET_SUM_WORDS, lib.FAM_SUM, 0)))
    # 2. CountPred (all 6 ops)
    cb_cnt = [2, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    for op in range(6):
        pos_cases.append((f"count_op{op}", make_payload(lib.wire_count(1, 128, op, op % 3, (12, 2, 0, 0, 10)), cb_cnt, lib.target_count_words(op), lib.FAM_COUNT, op)))
    # 3. Argmin & Argmax full (all 3 ties) + n=1 single fast path
    cb_ext = [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0]
    cb_ext1 = [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    for is_max, fam in [(False, lib.FAM_ARGMIN), (True, lib.FAM_ARGMAX)]:
        for tie in range(3):
            pos_cases.append((f"ext_m{int(is_max)}_t{tie}", make_payload(lib.wire_extremum(is_max, 1, 1024, tie, (6, 1, 0, 0, 3)), cb_ext, lib.target_ext_words(is_max, tie == 2), fam, tie)))
            pos_cases.append((f"ext1_m{int(is_max)}_t{tie}", make_payload(lib.wire_extremum(is_max, 1, 1, tie, (0, 1, 0, 0, 2)), cb_ext1, lib.TARGET_EXT_SINGLE_WORDS, fam, tie)))
    # 4. Contains (all 6 ops)
    cb_con = [1, 1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    for op in range(6):
        pos_cases.append((f"contains_op{op}", make_payload(lib.wire_contains(1, 256, op, 0, (4, 1, 0, 0, 4)), cb_con, lib.target_contains_words(op), lib.FAM_CONTAINS, op)))
    # 5. DotProduct
    cb_dot = [3, 1, 0, 0, 5, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0]
    pos_cases.append(("dot_overlap", make_payload(lib.wire_dot(1, 512, 1, 512, 0, (7, 1, 0, 0, 6)), cb_dot, lib.TARGET_DOT_WORDS, lib.FAM_DOT, 0)))
    pos_cases.append(("dot_asym", make_payload(lib.wire_dot(4, 200, 10, 824, 1, (16, 2, 0, 0, 16)), cb_dot, lib.TARGET_DOT_WORDS, lib.FAM_DOT, 0)))
    # 6. FirstIndex (all 6 ops)
    cb_fst = [1, 1, 0, 0, 5, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0]
    for op in range(6):
        pos_cases.append((f"first_op{op}", make_payload(lib.wire_first(1, 512, op, 1, (4, 1, 0, 0, 6)), cb_fst, lib.target_first_words(op), lib.FAM_FIRST, op)))
    # 7. BinarySearch
    cb_bs = [0, 1, 5, 0, 8, 0, 1, 1, 0, 1, 0, 1, 4, 0, 5, 0, 1, 0, 0, 0]
    pos_cases.append(("bsearch", make_payload(lib.wire_bsearch(1, 1024, (0, 1, 10, 0, 14)), cb_bs, lib.TARGET_BSEARCH_WORDS, lib.FAM_BSEARCH, 0)))

    max_cost = [0, 0, 0, 0]
    for name, pl in pos_cases:
        rc, _, _, cost = lib.sim_rv64(words, pl)
        assert rc == 0, f"FAIL positive {name}: rc={rc}"
        for i in range(4):
            max_cost[i] = max(max_cost[i], cost[i])

    # Negative cases (tampered cert, wrong binary, over-budget, too-tight bound, bad bounds)
    base_sum = pos_cases[0][1]
    neg_cases: List[Tuple[str, List[int]]] = [
        ("bad_magic", base_sum[:-3] + [0, base_sum[-2], base_sum[-1]]),
        ("bad_tag", base_sum[:-2] + [base_sum[-2] ^ 1, base_sum[-1]]),
        ("bad_digest", base_sum[:-1] + [base_sum[-1] ^ 1]),
        ("missing_cert", base_sum[:-3]),
        ("extra_word", base_sum + [0]),
        ("wrong_bin", make_payload(lib.wire_sum(1, 64, 0, (8, 1, 0, 0, 16)), cb_sum, lib.TARGET_SUM_WORDS[:-1] + [0x00000013], lib.FAM_SUM, 0)),
        ("too_tight_bound", make_payload(lib.wire_sum(1, 64, 0, (8, 1, 0, 0, 16)), [1, 1, 0, 0, 4] + cb_sum[5:], lib.TARGET_SUM_WORDS, lib.FAM_SUM, 0)),
        ("over_budget", make_payload(lib.wire_sum(1, 64, 0, (3, 1, 0, 0, 5)), cb_sum, lib.TARGET_SUM_WORDS, lib.FAM_SUM, 0)),
        ("ext1_on_n2", make_payload(lib.wire_extremum(False, 1, 2, 0, (0, 1, 0, 0, 16)), cb_ext1, lib.TARGET_EXT_SINGLE_WORDS, lib.FAM_ARGMIN, 0)),
        ("dot_non_overlap", make_payload(lib.wire_dot(1, 10, 20, 30, 0, (8, 1, 0, 0, 16)), cb_dot, lib.TARGET_DOT_WORDS, lib.FAM_DOT, 0)),
        ("dot_sum_gt_1024", make_payload(lib.wire_dot(1, 600, 1, 600, 0, (8, 1, 0, 0, 16)), cb_dot, lib.TARGET_DOT_WORDS, lib.FAM_DOT, 0)),
    ]
    for name, pl in neg_cases:
        rc, _, _, cost = lib.sim_rv64(words, pl)
        assert rc == 1, f"FAIL negative {name}: expected rc=1, got {rc}"
        for i in range(4):
            max_cost[i] = max(max_cost[i], cost[i])

    assert max_cost[0] <= K1_MAX_ALU and max_cost[1] <= K1_MAX_MEM and max_cost[2] <= K1_MAX_BR and max_cost[3] <= K1_MAX_MD, (
        f"max dynamic cost {max_cost} exceeds declared bound"
    )
    print(
        f"SELF-TEST OK: {len(words)} words, {len(pos_cases)} positive + {len(neg_cases)} negative cases passed; "
        f"max dynamic cost = {tuple(max_cost)} (total {sum(max_cost)}) <= "
        f"({K1_MAX_ALU}, {K1_MAX_MEM}, {K1_MAX_BR}, {K1_MAX_MD})"
    )


def generate(out_dir: Path, self_test: bool = False) -> None:
    b, cmp_infos = build_k1()
    if self_test:
        run_self_test(b)
    out_dir.mkdir(parents=True, exist_ok=True)
    cost_csv = (
        f"0,1,0,0,{K1_MAX_ALU},"
        f"0,1,0,0,{K1_MAX_MEM},"
        f"0,1,0,0,{K1_MAX_BR},"
        f"0,1,0,0,{K1_MAX_MD}"
    )
    sol = emit_full_solution_lean(b, cmp_infos)
    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", ins.word) for ins in b.a.instrs))
    (out_dir / "cost.txt").write_text(cost_csv + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(sol, encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate Stage-2 verified multi-family RV64IM proof checker K1.bin")
    ap.add_argument("--out", help="Output directory for prog.bin, cost.txt, Solution.lean")
    ap.add_argument("--self-test", action="store_true", help="Run Python RV64IM simulator self-test across all 8 families")
    args = ap.parse_args()
    if args.out:
        generate(Path(args.out), self_test=args.self_test)
    elif args.self_test:
        b, _ = build_k1()
        run_self_test(b)
    else:
        ap.error("provide --out <dir> and/or --self-test")


if __name__ == "__main__":
    main()
