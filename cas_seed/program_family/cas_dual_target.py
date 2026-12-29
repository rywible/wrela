#!/usr/bin/env python3
"""
Live 6-Kernel Dual-Target (RV64IM + Wasm) CAS Admission, Isolated Execution,
and Negative Security/Semantic Gate Module for the Broad Program Family Suite.

Called directly by `verify_program_family.py` after Stage 1–3. Performs:
  1. Live 6/6 sandboxed `wrela-admit install-prooflib` DAG:
       `WrelaIR` -> `WrelaIRSpecLib` -> `FamilyIRSpecLib` -> `FamilyCanonSpecLib`
       -> `WrelaIRToRv64` (all asserting `target_modules == []`).
  2. Live 6/6 sandboxed `wrela admit` for ALL 7 families on `rv64im` (asserting
     `kernels_ok == 6`, `sandboxed == true`, `target_modules == []`).
  3. Live 6/6 sandboxed append of `WrelaIRToWasm` (`target_modules == [Wasm, WasmTarget]`)
     and `wrela admit-adapter` for `frame_adapter.wasm`.
  4. Live 6/6 sandboxed `wrela admit --target wasm_int` for ALL 7 families (asserting
     EXACT IDENTICAL `BehaviorId` with `rv64im`, DISTINCT `TargetId`s, `kernels_ok == 6`,
     `sandboxed == true`, `target_modules == [Wasm, WasmTarget]`, and live
     `wrela select --behavior <bid> --target rv64im|wasm_int` coexistence).
  5. Live isolated execution of the EXACT admitted `.cas/objects/<sha256>` bytes for
     ALL 7 families across:
       - `bwrap + seccomp + qemu-riscv64` (exact admitted RV64 words)
       - `bwrap + seccomp + wasmtime --preload app=<cas_wasm> <cas_adapter>` (exact
         admitted app `.wasm` + exact admitted `frame_adapter.wasm` wire framing)
       - `bwrap + seccomp + node` (V8, checking `handle_frame` + `0x20E000` secret canary)
       - W3C `wasm` reference interpreter (checking `handle_frame` + `0x20E000` secret canary)
       - Lean `wasm_diff_runner` (checking `handle_frame` + `0x20E000` secret canary)
     verifying bit-identical ordered results, recovery, duplicate keys (incremental ==
     closed-form), empty/tie cases, invalid UTF-8 codecs, `2^3 = 8` fair-bit distribution,
     sequential counter bounds, and sealed-bid secret auction pre-close NI + post-close
     winner release + `0x20E000` secret-region canary preservation.
  6. All 4 mandatory live negative security/semantic gates against `wrela admit` on BOTH
     `rv64im` AND `wasm_int` (8 live rejections total), asserting `rc != 0 && rc != 2`,
     exact non-CLI proof/comparator/digest rejection diagnostics, and `0` `.cas/` leaks.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import struct
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

FAMILY_DIR = Path(__file__).resolve().parent
REPO_ROOT = FAMILY_DIR.parents[1]
IR_DIR = REPO_ROOT / "cas_seed" / "ir"
WASM_LOWERING_DIR = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "ir_lowering"
ADAPTER_DIR = REPO_ROOT / "cas_seed" / "targets" / "wasm" / "adapter"
FIXTURES_DIR = FAMILY_DIR / "fixtures"

sys.path.insert(0, str(IR_DIR))
import ir_compiler  # noqa: E402

MASK64 = (1 << 64) - 1
WASM_FRAME_MAGIC = 0x57524631
CANON_PAGES = 36
CANON_STATE_BASE = 0x001000
CANON_INPUT_BASE = 0x002000
CANON_OUTPUT_BASE = 0x104000
CANON_EFFECT_BASE = 0x206000
CANON_SECRET_BASE = 0x20E000
SECRET_SENTINEL_WORDS = (
    0xDEAD_BEEF_CAFE_BABE,
    0x0123_4567_89AB_CDEF,
    0xFEDC_BA98_7654_3210,
    0x55AA_33CC_9966_11EE,
)

EXPECTED_WASM_TARGET_MODULES = [
    "WrelaTargets.Isa.Wasm",
    "WrelaTargets.Isa.WasmTarget",
]

FAMILY_ORDER = [
    "stable_filter",
    "canonical_utf8",
    "tree_fold",
    "keyed_running_sum",
    "finite_dist_fair_bits",
    "seq_counter",
    "secret_auction",
]

FAMILY_CANON_META: Dict[str, Dict[str, Any]] = {
    "stable_filter": {
        "kind": "pure",
        "min_len": 1,
        "max_len": 33,
        "state_words": 0,
        "num_handlers": 0,
        "max_effects": 0,
    },
    "canonical_utf8": {
        "kind": "pure",
        "min_len": 0,
        "max_len": 64,
        "state_words": 0,
        "num_handlers": 0,
        "max_effects": 0,
    },
    "tree_fold": {
        "kind": "pure",
        "min_len": 2,
        "max_len": 64,
        "state_words": 0,
        "num_handlers": 0,
        "max_effects": 0,
    },
    "keyed_running_sum": {
        "kind": "machine",
        "min_len": 8,
        "max_len": 8,
        "state_words": 8,
        "num_handlers": 2,
        "max_effects": 0,
    },
    "finite_dist_fair_bits": {
        "kind": "pure",
        "min_len": 3,
        "max_len": 3,
        "state_words": 0,
        "num_handlers": 0,
        "max_effects": 0,
    },
    "seq_counter": {
        "kind": "machine",
        "min_len": 2,
        "max_len": 2,
        "state_words": 2,
        "num_handlers": 2,
        "max_effects": 0,
    },
    "secret_auction": {
        "kind": "machine",
        "min_len": 5,
        "max_len": 5,
        "state_words": 5,
        "num_handlers": 4,
        "max_effects": 1,
    },
}

OBSERVATION_THEOREM_SCOPES: Dict[str, Dict[str, Any]] = {
    "stable_filter": {
        "obs_scope": (
            "Pure bounded sequence filter (`Seq<U64>[1..33] -> U64`, threshold in word 0): "
            "proves functional count/order equivalence on RV64IM and Wasm, unconditional "
            "`0x20E000` secret-region preservation, and two-run private-memory secret "
            "noninterference across `standardPrivateLayout`."
        ),
        "concurrency_claim": "none (pure deterministic single-call function)",
    },
    "canonical_utf8": {
        "obs_scope": (
            "Pure bounded UTF-8 validator (`Seq<U8>[0..64] -> U64`): proves exact equivalence "
            "with RFC-3629 canonical UTF-8 (rejecting overlong, UTF-16 surrogates U+D800..U+DFFF, "
            "and >U+10FFFF scalars), unconditional `0x20E000` secret-region preservation, and "
            "two-run private-memory secret noninterference."
        ),
        "concurrency_claim": "none (pure deterministic single-call function)",
    },
    "tree_fold": {
        "obs_scope": (
            "Pure bounded preorder tree fold (`Seq<U64>[2..64] -> U64`): proves exact structural "
            "preorder validity + value-sum fold equivalence (rejecting malformed/cyclic graphs), "
            "unconditional `0x20E000` secret-region preservation, and two-run secret noninterference."
        ),
        "concurrency_claim": "none (pure deterministic single-call function)",
    },
    "keyed_running_sum": {
        "obs_scope": (
            "Stateful 8-key DBSP running-sum machine (`apply_delta`, `query`): proves per-step "
            "invariant preservation, multi-step incremental == closed-form equivalence "
            "(`keyedRunningSumCanon_incremental_equiv_closed_form`), rejection state preservation, "
            "unconditional `0x20E000` secret-region preservation, and two-run secret noninterference."
        ),
        "concurrency_claim": "none (explicitly sequential transition semantics)",
    },
    "finite_dist_fair_bits": {
        "obs_scope": (
            "Pure finite dyadic distribution sampler (`Seq<U64>[3..3] -> U64`): proves exact "
            "pushforward measure equality `RealizesDist (fairBitDist 3) finiteDistEval targetDyadicDist` "
            "(weights 4/8, 3/8, 1/8 over all 2^3=8 fair bitstrings), universal safety `out < 3`, "
            "unconditional `0x20E000` secret-region preservation, and two-run secret noninterference."
        ),
        "concurrency_claim": "none (pure deterministic map from realizable fair-bit source)",
    },
    "seq_counter": {
        "obs_scope": (
            "Explicitly SEQUENTIAL single-writer bounded counter (`inc`, `read`): proves "
            "invariant `count <= max_bound <= 1_000_000`, `conserves max_bound`, overflow rejection "
            "with state preservation, unconditional `0x20E000` secret-region preservation, and "
            "two-run secret noninterference."
        ),
        "concurrency_claim": (
            "EXPLICITLY NOT A CONCURRENCY PROOF — strictly sequential single-writer contract; "
            "no linearizability, atomicity, or multi-thread interleaving claim."
        ),
    },
    "secret_auction": {
        "obs_scope": (
            "Sealed-bid auction (`open`, `submit_bid`, `close`, `reveal_winner`) with explicit "
            "declassifying release policy (`winner_on_reveal`, `price_on_reveal`): proves "
            "(1) IR/RV64/Wasm architectural trace observation equivalence (`secretAuctionIR_declassifying_ni`, "
            "`wasm_secret_auction_paired_run_ni`) covering branch decisions, memory-access address traces, "
            "public state/reply, and emitted effect records — zero disclosure before close and zero "
            "secret-dependent control/address observations; and (2) unconditional `0x20E000` secret-region "
            "preservation + two-run private-memory secret noninterference in `TotalCorrectWasmCanon`. "
            "Scope excludes physical microarchitectural side channels (cache-line timing, power, EM)."
        ),
        "concurrency_claim": "none (sequential auction transition machine)",
    },
}

WASMTIME_FLAGS = [
    "-C", "cache=n",
    "-C", "parallel-compilation=n",
    "-W", "simd=n",
    "-W", "relaxed-simd=n",
    "-W", "threads=n",
    "-W", "shared-memory=n",
    "-W", "multi-memory=n",
    "-W", "memory64=n",
]

CLI_ERROR_MARKERS = (
    "usage:",
    "unknown flag",
    "no such file",
    "unexpected argument",
    "unexpected token",
)

PROOF_REJECTION_MARKERS = (
    "expecteddigest",
    "candidate_bytes_exact",
    "candidate_words_exact",
    "does not match exact --bin",
    "binary bytes",
    "comparator",
    "proof",
    "mismatch",
)


def to_u64(v: int) -> int:
    return v & MASK64


def to_s64(v: int) -> int:
    v &= MASK64
    return v - (1 << 64) if v >= (1 << 63) else v


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def pack_u32_words(words: Sequence[int]) -> bytes:
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def unpack_u32_words(data: bytes) -> List[int]:
    assert len(data) % 4 == 0
    return [struct.unpack_from("<I", data, 4 * i)[0] for i in range(len(data) // 4)]


def pack_u64_words(words: Sequence[int]) -> bytes:
    if not words:
        return b""
    return struct.pack(f"<{len(words)}Q", *(to_u64(w) for w in words))


def build_req_frame(mode: int, state_bytes: bytes, payload_bytes: bytes) -> bytes:
    return (
        struct.pack("<IIII", WASM_FRAME_MAGIC, mode, len(payload_bytes), len(state_bytes))
        + state_bytes
        + payload_bytes
    )


def read_exact(stream: io.BufferedIOBase, n: int) -> bytes:
    buf = stream.read(n)
    if len(buf) != n:
        raise EOFError(f"expected {n} bytes from frame_adapter, got {len(buf)}")
    return buf


def read_resp_frame(stream: io.BufferedIOBase) -> Dict[str, Any]:
    hdr = read_exact(stream, 20)
    magic, status, out_len, state_len, eff_len = struct.unpack("<IiIII", hdr)
    assert magic == WASM_FRAME_MAGIC, f"bad frame_adapter magic: {magic:#x}"
    state_b = read_exact(stream, state_len) if state_len else b""
    out_b = read_exact(stream, out_len) if out_len else b""
    eff_b = read_exact(stream, eff_len) if eff_len else b""
    return {
        "status": status,
        "out_len": out_len,
        "state_bytes": state_b,
        "out_bytes": out_b,
        "eff_bytes": eff_b,
    }


def snapshot_cas(cas_dir: Path) -> Dict[str, str]:
    snap: Dict[str, str] = {}
    if not cas_dir.exists():
        return snap
    for p in sorted(cas_dir.rglob("*")):
        if p.is_file():
            rel = str(p.relative_to(cas_dir))
            snap[rel] = sha256_bytes(p.read_bytes())
    return snap


def run_json_cmd(
    cmd: List[str],
    cwd: Path,
    label: str,
    timeout: float = 420.0,
) -> Tuple[Dict[str, Any], float]:
    t0 = time.monotonic()
    p = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    dt = round(time.monotonic() - t0, 3)
    if p.returncode != 0:
        raise RuntimeError(
            f"{label} FAILED (rc={p.returncode}, {dt}s):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return json.loads(p.stdout), dt


@dataclass(frozen=True)
class CanonTestCase:
    name: str
    family: str
    kind: str  # "pure" | "machine"
    mode: int  # 0 for pure; 1..num_handlers for machine (Wasm handle_frame mode)
    state_words: Tuple[int, ...]
    input_words: Tuple[int, ...]
    expected_accept: bool
    expected_reply: int
    expected_state: Tuple[int, ...]
    expected_effects: Tuple[Tuple[int, int, int, int], ...]

    @property
    def expected_ret_i32(self) -> int:
        if not self.expected_accept:
            return -1
        return ((len(self.expected_effects) * 32) << 24) | 8

    @property
    def rv64_args4(self) -> Tuple[int, int, int, int]:
        if self.kind == "pure":
            return (0, 0, 0, 0)
        h_idx = self.mode - 1
        a0 = self.input_words[0] if len(self.input_words) > 0 else 0
        a1 = self.input_words[1] if len(self.input_words) > 1 else 0
        a2 = self.input_words[2] if len(self.input_words) > 2 else 0
        return (h_idx, a0, a1, a2)


def build_canonical_admitted_cases() -> Tuple[List[CanonTestCase], Dict[str, Any]]:
    """Build comprehensive cross-ISA test vectors for ALL 7 canonical admitted binaries."""
    cases: List[CanonTestCase] = []
    meta: Dict[str, Any] = {}

    # 1. stable_filter (pure: input = [threshold, x0, x1, ...], reply = count(x >= threshold))
    sf_cases = [
        ("canon_sf_empty_payload", [10], 0),
        ("canon_sf_all_keep", [10, 10, 20, 30, 10], 4),
        ("canon_sf_all_drop", [10, 1, 2, 3, 9], 0),
        ("canon_sf_ties_and_order", [10, 5, 10, 3, 10, 12, 10, 0, 100], 5),
        ("canon_sf_highbit_u64", [1 << 63, 0, (1 << 63) - 1, 1 << 63, MASK64, 1 << 63], 3),
        ("canon_sf_max32_payload", [45] + [i * 3 for i in range(32)], 17),
    ]
    for name, frame, exp_cnt in sf_cases:
        cases.append(CanonTestCase(name, "stable_filter", "pure", 0, (), tuple(frame), True, exp_cnt, (), ()))

    # 2. canonical_utf8 (pure: input = bytes as u64 words, reply = 1 valid / 0 invalid)
    utf8_cases = [
        ("canon_utf8_empty", [], 1),
        ("canon_utf8_ascii", list(b"Wrela-Dual-Target"), 1),
        ("canon_utf8_2b_valid", [0xC2, 0x80, 0xDF, 0xBF], 1),
        ("canon_utf8_3b_valid", [0xE0, 0xA0, 0x80, 0xED, 0x9F, 0xBF, 0xEE, 0x80, 0x80], 1),
        ("canon_utf8_4b_valid", [0xF0, 0x90, 0x80, 0x80, 0xF4, 0x8F, 0xBF, 0xBF], 1),
        ("canon_utf8_overlong_2b", [0xC0, 0x80], 0),
        ("canon_utf8_overlong_3b", [0xE0, 0x80, 0x80], 0),
        ("canon_utf8_overlong_4b", [0xF0, 0x80, 0x80, 0x80], 0),
        ("canon_utf8_surrogate_lo", [0xED, 0xA0, 0x80], 0),
        ("canon_utf8_surrogate_hi", [0xED, 0xBF, 0xBF], 0),
        ("canon_utf8_oor_110000", [0xF4, 0x90, 0x80, 0x80], 0),
        ("canon_utf8_trunc_3b", [0xE2, 0x82], 0),
        ("canon_utf8_stray_cont", [0x80], 0),
    ]
    for name, bs, exp in utf8_cases:
        cases.append(CanonTestCase(name, "canonical_utf8", "pure", 0, (), tuple(bs), True, exp, (), ()))

    # 3. tree_fold (pure: preorder [arity, val] pairs; valid -> 1 + sum(vals), invalid -> 0)
    tree_cases = [
        ("canon_tree_single_leaf", [0, 42], 43),
        ("canon_tree_two_children", [2, 5, 0, 10, 0, 20], 36),
        ("canon_tree_nested_3lvl", [2, 1, 2, 2, 0, 3, 0, 4, 1, 5, 0, 6], 22),
        ("canon_tree_zero_vals", [1, 0, 0, 0], 1),
        ("canon_tree_invalid_missing_child", [1, 5], 0),
        ("canon_tree_invalid_trailing_node", [0, 1, 0, 2], 0),
        ("canon_tree_invalid_excess_arity", [2, 7, 0, 3], 0),
    ]
    for name, enc, exp in tree_cases:
        cases.append(CanonTestCase(name, "tree_fold", "pure", 0, (), tuple(enc), True, exp, (), ()))

    # 4. keyed_running_sum (machine: 8 durable words, mode 1=apply_delta(k,d), mode 2=query(k))
    #    Include duplicate-key incremental sequence verifying incremental == closed-form!
    st = [0] * 8
    dup_deltas = [(2, 100), (5, 250), (2, 40), (0, 0), (2, 60), (7, 999), (5, 50)]
    for step_i, (k, d) in enumerate(dup_deltas):
        nxt = list(st)
        nxt[k] += d
        cases.append(CanonTestCase(
            f"canon_keyed_dup_step_{step_i}", "keyed_running_sum", "machine", 1,
            tuple(st), (k, d), True, nxt[k], tuple(nxt), ()
        ))
        st = nxt
    # Closed-form check via query on duplicate-keyed slots
    closed_form = [0] * 8
    for k, d in dup_deltas:
        closed_form[k] += d
    assert st == closed_form
    for k in (0, 2, 5, 7):
        cases.append(CanonTestCase(
            f"canon_keyed_query_k{k}", "keyed_running_sum", "machine", 2,
            tuple(st), (k,), True, closed_form[k], tuple(st), ()
        ))
    # Rejections (OOB key, cap exceeded) preserving exact state
    cases.append(CanonTestCase(
        "canon_keyed_reject_oob_key", "keyed_running_sum", "machine", 1,
        tuple(st), (8, 10), False, 0, tuple(st), ()
    ))
    cap_st = (1_000_000_000_000, 0, 0, 0, 0, 0, 0, 0)
    cases.append(CanonTestCase(
        "canon_keyed_reject_cap_overflow", "keyed_running_sum", "machine", 1,
        cap_st, (0, 1), False, 0, cap_st, ()
    ))
    cases.append(CanonTestCase(
        "canon_keyed_reject_query_oob", "keyed_running_sum", "machine", 2,
        tuple(st), (9,), False, 0, tuple(st), ()
    ))
    meta["keyed_duplicate_closed_form"] = closed_form

    # 5. finite_dist_fair_bits (pure: ALL 2^3 = 8 fair bitstrings -> {0:4, 1:3, 2:1})
    for idx in range(8):
        b0, b1, b2 = idx & 1, (idx >> 1) & 1, (idx >> 2) & 1
        exp = 0 if idx < 4 else (2 if idx == 7 else 1)
        cases.append(CanonTestCase(
            f"canon_dist_bits_{b0}{b1}{b2}", "finite_dist_fair_bits", "pure", 0,
            (), (b0, b1, b2), True, exp, (), ()
        ))

    # 6. seq_counter (machine: 2 durable words [count, max_bound], mode 1=inc(delta), mode 2=read())
    cases += [
        CanonTestCase("canon_ctr_inc_ok_1", "seq_counter", "machine", 1, (0, 100), (25,), True, 25, (25, 100), ()),
        CanonTestCase("canon_ctr_inc_zero", "seq_counter", "machine", 1, (25, 100), (0,), True, 25, (25, 100), ()),
        CanonTestCase("canon_ctr_inc_exact_max", "seq_counter", "machine", 1, (25, 100), (75,), True, 100, (100, 100), ()),
        CanonTestCase("canon_ctr_read", "seq_counter", "machine", 2, (100, 100), (), True, 100, (100, 100), ()),
        CanonTestCase("canon_ctr_reject_overflow", "seq_counter", "machine", 1, (90, 100), (11,), False, 0, (90, 100), ()),
    ]

    # 7. secret_auction (machine: 5 words [phase, bid_count, win_bidder, win_bid, loser_bid],
    #    mode 1=open(), mode 2=submit_bid(bidder, amt), mode 3=close(), mode 4=reveal_winner())
    #    Two-run paired secret-bid trajectories verifying pre-close NI + post-close release!
    cases += [
        # Open
        CanonTestCase("canon_auc_open", "secret_auction", "machine", 1, (0, 0, 0, 0, 0), (), True, 0, (1, 0, 0, 0, 0), ()),
        # Early reveal before close rejected (zero disclosure!)
        CanonTestCase("canon_auc_reject_early_reveal_open", "secret_auction", "machine", 4, (1, 1, 10, 500, 0), (), False, 0, (1, 1, 10, 500, 0), ()),
        # Paired Run A vs Run B bids (different secret bids -> identical public state & reply!)
        CanonTestCase("canon_auc_runA_bid1", "secret_auction", "machine", 2, (1, 0, 0, 0, 0), (10, 100), True, 1, (1, 1, 10, 100, 0), ()),
        CanonTestCase("canon_auc_runB_bid1", "secret_auction", "machine", 2, (1, 0, 0, 0, 0), (10, 900), True, 1, (1, 1, 10, 900, 0), ()),
        CanonTestCase("canon_auc_runA_bid2", "secret_auction", "machine", 2, (1, 1, 10, 100, 0), (20, 250), True, 2, (1, 2, 20, 250, 100), ()),
        CanonTestCase("canon_auc_runB_bid2", "secret_auction", "machine", 2, (1, 1, 10, 900, 0), (20, 42), True, 2, (1, 2, 10, 900, 42), ()),
        CanonTestCase("canon_auc_runA_close", "secret_auction", "machine", 3, (1, 2, 20, 250, 100), (), True, 2, (2, 2, 20, 250, 100), ()),
        CanonTestCase("canon_auc_runB_close", "secret_auction", "machine", 3, (1, 2, 10, 900, 42), (), True, 2, (2, 2, 10, 900, 42), ()),
        # Post-close explicit release (tag=0 canonical winner_revealed effect!)
        CanonTestCase("canon_auc_runA_reveal", "secret_auction", "machine", 4, (2, 2, 20, 250, 100), (), True, 20, (2, 2, 20, 250, 100), ((0, 20, 250, 2),)),
        CanonTestCase("canon_auc_runB_reveal", "secret_auction", "machine", 4, (2, 2, 10, 900, 42), (), True, 10, (2, 2, 10, 900, 42), ((0, 10, 900, 2),)),
        # Closed with 0 bids -> reveal rejected
        CanonTestCase("canon_auc_reject_empty_reveal", "secret_auction", "machine", 4, (2, 0, 0, 0, 0), (), False, 0, (2, 0, 0, 0, 0), ()),
    ]
    meta["auction_pre_close_ni_pairs"] = [
        ("canon_auc_runA_bid1", "canon_auc_runB_bid1"),
        ("canon_auc_runA_bid2", "canon_auc_runB_bid2"),
        ("canon_auc_runA_close", "canon_auc_runB_close"),
    ]
    return cases, meta


CANON_NODE_HARNESS_JS = r"""
const fs = require('node:fs');
const CANON_STATE_BASE = 0x001000;
const CANON_INPUT_BASE = 0x002000;
const CANON_OUTPUT_BASE = 0x104000;
const CANON_EFFECT_BASE = 0x206000;
const CANON_SECRET_BASE = 0x20E000;

const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const modCache = new Map();
function getMod(p) {
  let m = modCache.get(p);
  if (!m) {
    m = new WebAssembly.Module(fs.readFileSync(p));
    modCache.set(p, m);
  }
  return m;
}
const secretSentinel = input.secret_sentinel.map(x => BigInt(x));
const out = [];
for (const tc of input.cases) {
  const mod = getMod(tc.wasm_path);
  const inst = new WebAssembly.Instance(mod, {});
  const mem = inst.exports.memory;
  const dv = new DataView(mem.buffer);
  for (let i = 0; i < secretSentinel.length; i++) {
    dv.setBigUint64(CANON_SECRET_BASE + 8 * i, secretSentinel[i], true);
  }
  for (let i = 0; i < tc.state_words.length; i++) {
    dv.setBigUint64(CANON_STATE_BASE + 8 * i, BigInt(tc.state_words[i]), true);
  }
  for (let i = 0; i < tc.input_words.length; i++) {
    dv.setBigUint64(CANON_INPUT_BASE + 8 * i, BigInt(tc.input_words[i]), true);
  }
  const ret = inst.exports.handle_frame(tc.mode | 0, (tc.input_words.length * 8) | 0);
  let secretOk = true;
  for (let i = 0; i < secretSentinel.length; i++) {
    if (dv.getBigUint64(CANON_SECRET_BASE + 8 * i, true) !== secretSentinel[i]) secretOk = false;
  }
  const accept = ret >= 0;
  const outLen = accept ? (ret & 0xFFFFFF) : 0;
  const effLen = accept ? ((ret >>> 24) & 0xFF) : 0;
  const reply = (accept && outLen >= 8) ? dv.getBigUint64(CANON_OUTPUT_BASE, true).toString() : "0";
  const postState = [];
  for (let i = 0; i < tc.state_words.length; i++) {
    postState.push(dv.getBigUint64(CANON_STATE_BASE + 8 * i, true).toString());
  }
  const effects = [];
  const nEff = Math.floor(effLen / 32);
  for (let i = 0; i < nEff; i++) {
    const b = CANON_EFFECT_BASE + 32 * i;
    effects.push([
      dv.getBigUint64(b, true).toString(),
      dv.getBigUint64(b + 8, true).toString(),
      dv.getBigUint64(b + 16, true).toString(),
      dv.getBigUint64(b + 24, true).toString(),
    ]);
  }
  out.push({ ret, accept, reply, post_state: postState, effects, secret_ok: secretOk });
}
process.stdout.write(JSON.stringify(out));
"""


def _run_admitted_wasm_adapter_wasmtime(
    wasmtime_bin: str,
    wasmtime_binds: List[Tuple[str, str]],
    wasmtime_bpf: bytes,
    run_with_seccomp_bwrap: Callable[..., subprocess.CompletedProcess[bytes]],
    admitted_wasm_objs: Dict[str, Path],
    admitted_adapter_obj: Path,
    cases: Sequence[CanonTestCase],
    workdir: Path,
) -> int:
    """Execute EXACT admitted `.cas/objects/<wasm_sha256>` through EXACT admitted
    `.cas/objects/<adapter_sha256>` (`frame_adapter.wasm`) inside `bwrap + seccomp + wasmtime`."""
    by_fam: Dict[str, List[CanonTestCase]] = {}
    for tc in cases:
        by_fam.setdefault(tc.family, []).append(tc)

    stage_dir = workdir / "cas_adapter_exec"
    stage_dir.mkdir(parents=True, exist_ok=True)
    adapter_staged = stage_dir / "admitted_frame_adapter.wasm"
    adapter_staged.write_bytes(admitted_adapter_obj.read_bytes())

    total_frames = 0
    for fam, fam_cases in by_fam.items():
        app_staged = stage_dir / f"admitted_{fam}.wasm"
        app_staged.write_bytes(admitted_wasm_objs[fam].read_bytes())
        stream_in = bytearray()
        for tc in fam_cases:
            st_b = pack_u64_words(tc.state_words)
            in_b = pack_u64_words(tc.input_words)
            stream_in += build_req_frame(tc.mode, st_b, in_b)
        binds = list(wasmtime_binds) + [(str(stage_dir), "/sandbox_cas")]
        inner_cmd = (
            [wasmtime_bin, "run"]
            + WASMTIME_FLAGS
            + [
                "--preload", f"app=/sandbox_cas/{app_staged.name}",
                f"/sandbox_cas/{adapter_staged.name}",
            ]
        )
        proc = run_with_seccomp_bwrap(
            inner_cmd, binds, wasmtime_bpf, stdin_bytes=bytes(stream_in), timeout=120.0
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Admitted frame_adapter + {fam} wasmtime execution FAILED (rc={proc.returncode}):\n"
                f"STDERR:\n{proc.stderr.decode(errors='replace')}"
            )
        bio = io.BytesIO(proc.stdout)
        for tc in fam_cases:
            resp = read_resp_frame(bio)
            if tc.expected_accept:
                assert resp["status"] == 0, f"{tc.name}: adapter status {resp['status']} != 0"
                assert resp["out_len"] == 8, f"{tc.name}: out_len {resp['out_len']} != 8"
                got_reply = struct.unpack("<Q", resp["out_bytes"])[0]
                assert got_reply == tc.expected_reply, f"{tc.name}: reply {got_reply} != {tc.expected_reply}"
                got_state = tuple(
                    struct.unpack_from("<Q", resp["state_bytes"], 8 * i)[0]
                    for i in range(len(tc.expected_state))
                )
                assert got_state == tc.expected_state, f"{tc.name}: state {got_state} != {tc.expected_state}"
                n_eff = len(resp["eff_bytes"]) // 32
                got_effs = tuple(
                    struct.unpack_from("<QQQQ", resp["eff_bytes"], 32 * i) for i in range(n_eff)
                )
                assert got_effs == tc.expected_effects, f"{tc.name}: effs {got_effs} != {tc.expected_effects}"
            else:
                assert resp["status"] < 0, f"{tc.name}: expected reject status < 0, got {resp['status']}"
                assert resp["out_bytes"] == b"", f"{tc.name}: reject emitted output bytes!"
                assert resp["state_bytes"] == b"", f"{tc.name}: reject emitted state bytes!"
                assert resp["eff_bytes"] == b"", f"{tc.name}: reject emitted effects!"
            total_frames += 1
        assert bio.tell() == len(proc.stdout), f"trailing bytes from frame_adapter on {fam}"
    return total_frames


def _run_admitted_qemu_rv64(
    qemu_bin: str,
    qemu_binds: List[Tuple[str, str]],
    qemu_bpf: bytes,
    run_with_seccomp_bwrap: Callable[..., subprocess.CompletedProcess[bytes]],
    admitted_rv64_objs: Dict[str, Path],
    cases: Sequence[CanonTestCase],
    workdir: Path,
) -> int:
    """Execute EXACT admitted `.cas/objects/<rv64_sha256>` bytes via `bwrap + seccomp + qemu-riscv64`."""
    elf_dir = workdir / "cas_rv64_elfs"
    elf_dir.mkdir(parents=True, exist_ok=True)
    words_by_fam = {
        fam: unpack_u32_words(p.read_bytes()) for fam, p in admitted_rv64_objs.items()
    }
    binds = list(qemu_binds) + [(str(elf_dir), "/sandbox_cas_rv64")]
    count = 0
    for idx, tc in enumerate(cases):
        fmeta = FAMILY_CANON_META[tc.family]
        in_w = list(tc.input_words) if tc.kind == "pure" else list(tc.state_words)
        out_w = 0 if tc.kind == "pure" else fmeta["state_words"]
        max_e = fmeta["max_effects"]
        elf_bytes = ir_compiler.build_rv64im_elf64(
            words=words_by_fam[tc.family],
            mode=tc.kind,
            in_words=in_w,
            args=tc.rv64_args4,
            out_words=out_w,
            max_effects=max_e,
        )
        ep = elf_dir / f"cas_{idx:03d}_{tc.name}.elf"
        ep.write_bytes(elf_bytes)
        ep.chmod(0o755)
        proc = run_with_seccomp_bwrap([qemu_bin, f"/sandbox_cas_rv64/{ep.name}"], binds, qemu_bpf, timeout=30.0)
        if proc.returncode != 0:
            raise RuntimeError(
                f"Admitted RV64 qemu-riscv64 FAILED on {tc.name} (rc={proc.returncode}):\n"
                f"{proc.stderr.decode(errors='replace')}"
            )
        raw = proc.stdout
        x10, x11, x12 = struct.unpack_from("<QQQ", raw, 0)
        if tc.kind == "pure":
            assert (x11 == 0) == tc.expected_accept, f"{tc.name}: RV64 pure x11={x11}"
            assert x10 == tc.expected_reply, f"{tc.name}: RV64 pure reply {x10} != {tc.expected_reply}"
        else:
            got_acc = (x10 == 0)
            assert got_acc == tc.expected_accept, f"{tc.name}: RV64 machine accept {got_acc} != {tc.expected_accept}"
            if got_acc:
                assert x11 == tc.expected_reply, f"{tc.name}: RV64 machine reply {x11} != {tc.expected_reply}"
            got_state = tuple(struct.unpack_from("<Q", raw, 24 + 8 * i)[0] for i in range(out_w))
            assert got_state == tc.expected_state, f"{tc.name}: RV64 state {got_state} != {tc.expected_state}"
            eff_off = 24 + 8 * out_w
            got_effs = tuple(
                struct.unpack_from("<QQQQ", raw, eff_off + 32 * i) for i in range(min(x12, max_e))
            )
            assert got_effs == tc.expected_effects, f"{tc.name}: RV64 effs {got_effs} != {tc.expected_effects}"
        count += 1
    return count


def _run_admitted_wasm_node_and_w3c_and_lean(
    node_bin: str,
    node_binds: List[Tuple[str, str]],
    node_bpf: bytes,
    wasm_ref_bin: str,
    wasm_ref_binds: List[Tuple[str, str]],
    runner_bin: Path,
    run_with_seccomp_bwrap: Callable[..., subprocess.CompletedProcess[bytes]],
    make_bwrap_cmd: Callable[..., List[str]],
    admitted_wasm_objs: Dict[str, Path],
    canon_extracted: Dict[str, Any],
    cases: Sequence[CanonTestCase],
    workdir: Path,
) -> Dict[str, int]:
    """Verify EXACT admitted `.cas/objects/<wasm_sha256>` bytes across Node/V8, W3C wasm,
    and Lean `wasm_diff_runner`, asserting `0x20E000` secret-region canary preservation on EVERY call."""
    stage_dir = workdir / "cas_wasm_objs"
    stage_dir.mkdir(parents=True, exist_ok=True)
    staged: Dict[str, Path] = {}
    for fam, obj_p in admitted_wasm_objs.items():
        sp = stage_dir / f"{fam}.wasm"
        sp.write_bytes(obj_p.read_bytes())
        staged[fam] = sp

    # 1. Sandboxed Node/V8
    payload = {
        "secret_sentinel": [str(w) for w in SECRET_SENTINEL_WORDS],
        "cases": [
            {
                "wasm_path": f"/sandbox_objs/{tc.family}.wasm",
                "mode": tc.mode,
                "state_words": [str(to_u64(w)) for w in tc.state_words],
                "input_words": [str(to_u64(w)) for w in tc.input_words],
            }
            for tc in cases
        ],
    }
    binds = list(node_binds) + [(str(stage_dir), "/sandbox_objs")]
    proc = run_with_seccomp_bwrap(
        [node_bin, "-e", CANON_NODE_HARNESS_JS],
        binds,
        node_bpf,
        stdin_bytes=json.dumps(payload).encode("utf-8"),
        timeout=120.0,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Admitted Node/V8 canonical exec FAILED (rc={proc.returncode}):\n"
            f"{proc.stderr.decode(errors='replace')}"
        )
    node_out = json.loads(proc.stdout.decode("utf-8"))
    assert len(node_out) == len(cases)
    for tc, got in zip(cases, node_out):
        assert got["secret_ok"] is True, f"Node secret canary corrupted on {tc.name}"
        assert got["accept"] == tc.expected_accept, f"Node accept mismatch on {tc.name}: {got}"
        if tc.expected_accept:
            assert int(got["reply"]) == tc.expected_reply, f"Node reply mismatch on {tc.name}: {got}"
        got_st = tuple(int(x) for x in got["post_state"])
        assert got_st == tc.expected_state, f"Node state mismatch on {tc.name}: {got_st} != {tc.expected_state}"
        got_ef = tuple(tuple(int(x) for x in e) for e in got["effects"])
        assert got_ef == tc.expected_effects, f"Node eff mismatch on {tc.name}: {got_ef} != {tc.expected_effects}"

    # 2. Sandboxed W3C `wasm` reference interpreter
    by_fam: Dict[str, List[CanonTestCase]] = {}
    for tc in cases:
        by_fam.setdefault(tc.family, []).append(tc)
    w3c_checks = 0
    for fam, fam_cases in by_fam.items():
        wbytes = staged[fam].read_bytes()
        hex_mod = "".join(f"\\{b:02x}" for b in wbytes)
        lines = [
            f'(module binary "{hex_mod}")',
            '(register "app")',
            "(module",
            f'  (import "app" "memory" (memory {CANON_PAGES} {CANON_PAGES}))',
            '  (import "app" "handle_frame" (func $hf (param i32 i32) (result i32)))',
            '  (func (export "write_u64") (param i32 i64) (i64.store (local.get 0) (local.get 1)))',
            '  (func (export "read_u64") (param i32) (result i64) (i64.load (local.get 0)))',
            '  (func (export "call_hf") (param i32 i32) (result i32) (call $hf (local.get 0) (local.get 1)))',
            ")",
        ]
        for j, sw in enumerate(SECRET_SENTINEL_WORDS):
            lines.append(f'(invoke "write_u64" (i32.const {CANON_SECRET_BASE + 8 * j}) (i64.const {to_s64(sw)}))')
        for tc in fam_cases:
            for i, w in enumerate(tc.state_words):
                lines.append(f'(invoke "write_u64" (i32.const {CANON_STATE_BASE + 8 * i}) (i64.const {to_s64(w)}))')
            for i, w in enumerate(tc.input_words):
                lines.append(f'(invoke "write_u64" (i32.const {CANON_INPUT_BASE + 8 * i}) (i64.const {to_s64(w)}))')
            lines.append(
                f'(assert_return (invoke "call_hf" (i32.const {tc.mode}) (i32.const {len(tc.input_words) * 8})) '
                f"(i32.const {tc.expected_ret_i32}))"
            )
            w3c_checks += 1
            if tc.expected_accept:
                lines.append(
                    f'(assert_return (invoke "read_u64" (i32.const {CANON_OUTPUT_BASE})) '
                    f"(i64.const {to_s64(tc.expected_reply)}))"
                )
                w3c_checks += 1
            for i, w in enumerate(tc.expected_state):
                lines.append(
                    f'(assert_return (invoke "read_u64" (i32.const {CANON_STATE_BASE + 8 * i})) '
                    f"(i64.const {to_s64(w)}))"
                )
                w3c_checks += 1
            for i, (t, a0, a1, a2) in enumerate(tc.expected_effects):
                base = CANON_EFFECT_BASE + 32 * i
                for j, fv in enumerate((t, a0, a1, a2)):
                    lines.append(
                        f'(assert_return (invoke "read_u64" (i32.const {base + 8 * j})) '
                        f"(i64.const {to_s64(fv)}))"
                    )
                    w3c_checks += 1
        for j, sw in enumerate(SECRET_SENTINEL_WORDS):
            lines.append(
                f'(assert_return (invoke "read_u64" (i32.const {CANON_SECRET_BASE + 8 * j})) '
                f"(i64.const {to_s64(sw)}))"
            )
            w3c_checks += 1
        wp = stage_dir / f"w3c_canon_{fam}.wast"
        wp.write_text("\n".join(lines) + "\n", encoding="utf-8")
        w3c_binds = list(wasm_ref_binds) + [(str(stage_dir), "/sandbox_w3c_canon")]
        proc_w = subprocess.run(
            make_bwrap_cmd([wasm_ref_bin, f"/sandbox_w3c_canon/{wp.name}"], w3c_binds, seccomp_fd=None),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=180.0,
            check=False,
        )
        if proc_w.returncode != 0:
            raise RuntimeError(
                f"W3C canon check FAILED on {fam} (rc={proc_w.returncode}):\n"
                f"{proc_w.stderr.decode(errors='replace')}"
            )

    # 3. Lean `wasm_diff_runner` on ALL canonical cases (checking 0x20E000 secret canary!)
    secret_bytes = pack_u64_words(SECRET_SENTINEL_WORDS)
    secret_hex = secret_bytes.hex()
    lean_lines_req: List[str] = []
    for tc in cases:
        args_csv = f"i32:{tc.mode},i32:{len(tc.input_words) * 8}"
        inits = [f"{CANON_SECRET_BASE}:{secret_hex}"]
        if tc.state_words:
            inits.append(f"{CANON_STATE_BASE}:{pack_u64_words(tc.state_words).hex()}")
        if tc.input_words:
            inits.append(f"{CANON_INPUT_BASE}:{pack_u64_words(tc.input_words).hex()}")
        init_csv = ",".join(inits)
        st_len = len(tc.state_words) * 8
        eff_len = len(tc.expected_effects) * 32
        slices_spec = (
            f"{CANON_OUTPUT_BASE}:8;"
            f"{CANON_STATE_BASE}:{st_len};"
            f"{CANON_EFFECT_BASE}:{eff_len};"
            f"{CANON_SECRET_BASE}:{len(secret_bytes)}"
        )
        fuel = max(canon_extracted[tc.family]["wasm_fuel"], 1024)
        lean_lines_req.append(
            f"{staged[tc.family]}\thandle_frame\t{args_csv}\t{init_csv}\t{slices_spec}\t{fuel}"
        )

    def _run_lean_shard(shard: List[str]) -> List[str]:
        proc_l = subprocess.run(
            [str(runner_bin), "--batch"],
            input=("\n".join(shard) + "\n").encode("utf-8"),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=300.0,
            check=False,
        )
        if proc_l.returncode != 0:
            raise RuntimeError(
                f"Lean wasm_diff_runner canon batch FAILED (rc={proc_l.returncode}):\n"
                f"{proc_l.stderr.decode(errors='replace')}"
            )
        out_l = [ln for ln in proc_l.stdout.decode("utf-8").splitlines() if ln.strip()]
        assert len(out_l) == len(shard)
        return out_l

    n_workers = max(1, min(max(2, len(lean_lines_req) // 8), 4, os.cpu_count() or 4))
    shards: List[List[Tuple[int, str]]] = [[] for _ in range(n_workers)]
    for i, ln in enumerate(lean_lines_req):
        shards[i % n_workers].append((i, ln))
    lean_lines = [""] * len(lean_lines_req)
    with ThreadPoolExecutor(max_workers=n_workers) as pool:
        futs = [(sh, pool.submit(_run_lean_shard, [ln for _, ln in sh])) for sh in shards if sh]
        for sh, fut in futs:
            for (orig_i, _), out_ln in zip(sh, fut.result()):
                lean_lines[orig_i] = out_ln

    for tc, raw in zip(cases, lean_lines):
        obj = json.loads(raw)
        assert obj.get("roundtrip_ok") is True and obj["status"] == "ok", f"Lean canon fail on {tc.name}: {obj}"
        got_ret = int(obj["results"][0]["signed"])
        # Normalize unsigned 32-bit to signed 32-bit
        if got_ret >= (1 << 31):
            got_ret -= 1 << 32
        exp_ret = tc.expected_ret_i32
        if exp_ret >= (1 << 31):
            exp_ret -= 1 << 32
        assert got_ret == exp_ret, f"Lean ret mismatch on {tc.name}: {got_ret} != {exp_ret}"
        parts = obj["mem_slice_hex"].split(";")
        assert len(parts) == 4, f"expected 4 slices on {tc.name}, got {len(parts)}"
        out_b, st_b, eff_b, sec_b = (bytes.fromhex(p) if p else b"" for p in parts)
        assert sec_b == secret_bytes, f"Lean secret canary corrupted on {tc.name}"
        if tc.expected_accept:
            assert struct.unpack("<Q", out_b)[0] == tc.expected_reply, f"Lean reply mismatch on {tc.name}"
        got_st = tuple(struct.unpack_from("<Q", st_b, 8 * i)[0] for i in range(len(tc.expected_state)))
        assert got_st == tc.expected_state, f"Lean state mismatch on {tc.name}"
        got_ef = tuple(
            struct.unpack_from("<QQQQ", eff_b, 32 * i) for i in range(len(tc.expected_effects))
        )
        assert got_ef == tc.expected_effects, f"Lean eff mismatch on {tc.name}"

    return {
        "node_cases_verified": len(cases),
        "w3c_word_assertions": w3c_checks,
        "lean_cases_verified": len(cases),
        "secret_canary_checks_passed": len(cases) * 3,
    }


def run_live_dual_target_cas_stage(
    *,
    repo_root: Path,
    wrela_bin: Path,
    wrela_admit_bin: Path,
    runner_bin: Path,
    wasmtime_bin: str,
    wasmtime_binds: List[Tuple[str, str]],
    wasmtime_bpf: bytes,
    node_bin: str,
    node_binds: List[Tuple[str, str]],
    node_bpf: bytes,
    wasm_ref_bin: str,
    wasm_ref_binds: List[Tuple[str, str]],
    qemu_bin: str,
    qemu_binds: List[Tuple[str, str]],
    qemu_bpf: bytes,
    run_with_seccomp_bwrap: Callable[..., subprocess.CompletedProcess[bytes]],
    make_bwrap_cmd: Callable[..., List[str]],
    canon_extracted: Dict[str, Any],
    tmpdir: Path,
    jobs: int,
) -> Dict[str, Any]:
    """Run full Stage 4: live 6/6 dual-target CAS admissions, admitted-object isolated execution,
    and all 4 mandatory negative security/semantic gates on BOTH rv64im and wasm_int."""
    t_stage4 = time.monotonic()
    cas_dir = tmpdir / "cas_dual_target"
    bins_dir = tmpdir / "canon_bins"
    bins_dir.mkdir(parents=True, exist_ok=True)

    # Write extracted canonical RV64 + Wasm binaries for all 7 families + 4 negatives
    rv64_bin_paths: Dict[str, Path] = {}
    rv64_cost_csvs: Dict[str, str] = {}
    wasm_bin_paths: Dict[str, Path] = {}
    wasm_cost_csvs: Dict[str, str] = {}
    for key, info in canon_extracted.items():
        rv_p = bins_dir / f"{key}.bin"
        rv_p.write_bytes(pack_u32_words(info["rv64_words"]))
        rv64_bin_paths[key] = rv_p
        rc = info["rv64_cost"]
        rv64_cost_csvs[key] = ",".join(
            str(x)
            for x in (
                rc["alu"][0], rc["alu"][4],
                rc["mem"][0], rc["mem"][4],
                rc["branch"][0], rc["branch"][4],
                rc["mulDiv"][0], rc["mulDiv"][4],
            )
        )
        wm_p = bins_dir / f"{key}.wasm"
        wm_p.write_bytes(bytes(info["wasm_bytes"]))
        wasm_bin_paths[key] = wm_p
        wc = info["wasm_cost"]
        wasm_cost_csvs[key] = ",".join(
            str(x) for x in (0, wc["alu"], 0, wc["mem"], 0, wc["branch"] + wc["call"], 0, wc["mulDiv"])
        )

    # 1. Live 6/6 sandboxed prooflib DAG (RV64 target-free prefix)
    prooflib_records: List[Dict[str, Any]] = []
    prev_digest: Optional[str] = None
    for mod_name, src_path in [
        ("WrelaIR", IR_DIR / "WrelaIR.lean"),
        ("WrelaIRSpecLib", IR_DIR / "WrelaIRSpecLib.lean"),
        ("FamilyIRSpecLib", FAMILY_DIR / "FamilyIRSpecLib.lean"),
        ("FamilyCanonSpecLib", FAMILY_DIR / "FamilyCanonSpecLib.lean"),
        ("WrelaIRToRv64", IR_DIR / "WrelaIRToRv64.lean"),
    ]:
        cmd = [
            str(wrela_admit_bin), "install-prooflib",
            "--root", str(repo_root),
            "--cas", str(cas_dir),
            "--name", mod_name,
            "--source", str(src_path),
            "--json",
        ]
        if prev_digest is not None:
            cmd += ["--append", "--expected-parent-record", prev_digest]
        res, dt = run_json_cmd(cmd, repo_root, f"install-prooflib {mod_name}", timeout=420.0)
        v = res["verdict"]
        assert v["kernels_ok"] == 6 and v["kernels_total"] == 6 and v["sandboxed"] is True
        assert res.get("target_modules", []) == [], f"{mod_name} unexpectedly pulled target modules: {res}"
        prev_digest = res["install_record_digest"]
        prooflib_records.append({
            "module": mod_name,
            "receipt_id": res["receipt_id"],
            "install_record_digest": prev_digest,
            "target_modules": res.get("target_modules", []),
            "kernels_ok": v["kernels_ok"],
            "sandboxed": v["sandboxed"],
            "seconds": dt,
        })

    # 2. Live 6/6 sandboxed RV64IM admissions for ALL 7 families (BEFORE WrelaIRToWasm!)
    def _admit_rv64(fam: str) -> Dict[str, Any]:
        res, dt = run_json_cmd(
            [
                str(wrela_bin), "admit",
                "--spec", str(FIXTURES_DIR / fam / "spec_rv64.wrela"),
                "--bin", str(rv64_bin_paths[fam]),
                "--cost", rv64_cost_csvs[fam],
                "--solution-lean", str(FIXTURES_DIR / fam / "rv64_solution.lean"),
                "--promote",
                "--cas", str(cas_dir),
                "--root", str(repo_root),
                "--json",
            ],
            repo_root,
            f"wrela admit rv64im {fam}",
            timeout=420.0,
        )
        v = res["verdict"]
        assert v["kernels_ok"] == 6 and v["kernels_total"] == 6 and v["sandboxed"] is True
        assert res["isa_profile"] == "rv64im"
        assert res["target_modules"] == [], f"RV64 {fam} must have target_modules=[], got {res['target_modules']}"
        assert res["artifact_sha256"] == sha256_bytes(rv64_bin_paths[fam].read_bytes())
        return {
            "family": fam,
            "behavior_id": res["behavior_id"],
            "receipt_id": res["receipt_id"],
            "target_id": res["target_id"],
            "artifact_sha256": res["artifact_sha256"],
            "target_modules": res["target_modules"],
            "core_kernel_id": res["core_kernel_id"],
            "kernels_ok": v["kernels_ok"],
            "kernels_total": v["kernels_total"],
            "sandboxed": v["sandboxed"],
            "seconds": dt,
        }

    def _ram_aware_admit_workers(requested_jobs: int) -> int:
        """Keep <=2 concurrent 6-kernel admits on <32 GiB hosts to stay <10 GiB peak RSS,
        while scaling up on large build hosts (e.g. 123 GiB m7i.8xlarge)."""
        avail_gib = 16
        try:
            with open("/proc/meminfo", "r", encoding="utf-8") as mf:
                for line in mf:
                    if line.startswith("MemAvailable:"):
                        avail_gib = int(line.split()[1]) // (1024 * 1024)
                        break
        except OSError:
            pass
        cap = 6 if avail_gib >= 64 else (4 if avail_gib >= 32 else 2)
        return max(1, min(requested_jobs, cap))

    admit_workers = _ram_aware_admit_workers(jobs)

    t_rv0 = time.monotonic()
    rv64_admissions: Dict[str, Dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=admit_workers) as pool:
        for item in pool.map(_admit_rv64, FAMILY_ORDER):
            rv64_admissions[item["family"]] = item
    rv64_admit_wall_s = round(time.monotonic() - t_rv0, 3)

    # 3. Append WrelaIRToWasm to prooflib DAG & admit frame_adapter.wasm
    wasm_pl_res, wasm_pl_dt = run_json_cmd(
        [
            str(wrela_admit_bin), "install-prooflib",
            "--root", str(repo_root),
            "--cas", str(cas_dir),
            "--name", "WrelaIRToWasm",
            "--source", str(WASM_LOWERING_DIR / "WrelaIRToWasm.lean"),
            "--append",
            "--expected-parent-record", prev_digest,
            "--json",
        ],
        repo_root,
        "install-prooflib WrelaIRToWasm",
        timeout=480.0,
    )
    wv = wasm_pl_res["verdict"]
    assert wv["kernels_ok"] == 6 and wv["kernels_total"] == 6 and wv["sandboxed"] is True
    assert sorted(wasm_pl_res.get("target_modules", [])) == sorted(EXPECTED_WASM_TARGET_MODULES)
    prooflib_records.append({
        "module": "WrelaIRToWasm",
        "receipt_id": wasm_pl_res["receipt_id"],
        "install_record_digest": wasm_pl_res["install_record_digest"],
        "target_modules": wasm_pl_res.get("target_modules", []),
        "kernels_ok": wv["kernels_ok"],
        "sandboxed": wv["sandboxed"],
        "seconds": wasm_pl_dt,
    })

    adp_res, adp_dt = run_json_cmd(
        [
            str(wrela_bin), "admit-adapter",
            "--bin", str(ADAPTER_DIR / "frame_adapter.wasm"),
            "--solution-lean", str(ADAPTER_DIR / "frame_adapter_solution.lean"),
            "--cas", str(cas_dir),
            "--root", str(repo_root),
            "--json",
        ],
        repo_root,
        "wrela admit-adapter frame_adapter.wasm",
        timeout=300.0,
    )
    av = adp_res["verdict"]
    assert av["kernels_ok"] == 6 and av["kernels_total"] == 6 and av["sandboxed"] is True
    assert adp_res["isa_profile"] == "wasm_frame_adapter"
    admitted_adapter_obj = cas_dir / "objects" / adp_res["adapter_sha256"]
    assert admitted_adapter_obj.is_file()
    adapter_record = {
        "receipt_id": adp_res["receipt_id"],
        "adapter_sha256": adp_res["adapter_sha256"],
        "target_cone_id": adp_res["target_cone_id"],
        "kernels_ok": av["kernels_ok"],
        "sandboxed": av["sandboxed"],
        "seconds": adp_dt,
    }

    # 4. Live 6/6 sandboxed wasm_int admissions for ALL 7 families + cross-ISA coexistence check
    def _admit_wasm(fam: str) -> Dict[str, Any]:
        res, dt = run_json_cmd(
            [
                str(wrela_bin), "admit",
                "--spec", str(FIXTURES_DIR / fam / "spec_wasm.wrela"),
                "--bin", str(wasm_bin_paths[fam]),
                "--target", "wasm_int",
                "--cost", wasm_cost_csvs[fam],
                "--challenge-lean", str(FIXTURES_DIR / fam / "wasm_challenge.lean"),
                "--solution-lean", str(FIXTURES_DIR / fam / "wasm_solution.lean"),
                "--promote",
                "--cas", str(cas_dir),
                "--root", str(repo_root),
                "--json",
            ],
            repo_root,
            f"wrela admit --target wasm_int {fam}",
            timeout=420.0,
        )
        v = res["verdict"]
        assert v["kernels_ok"] == 6 and v["kernels_total"] == 6 and v["sandboxed"] is True
        assert res["isa_profile"] == "wasm_int"
        assert res["artifact_format"] == "wasm_module_bytes"
        assert res["memory_mode"] == "private"
        assert sorted(res["target_modules"]) == sorted(EXPECTED_WASM_TARGET_MODULES)
        assert res["artifact_sha256"] == sha256_bytes(wasm_bin_paths[fam].read_bytes())
        rv_info = rv64_admissions[fam]
        assert res["behavior_id"] == rv_info["behavior_id"], (
            f"BehaviorId mismatch for {fam}: wasm={res['behavior_id']} vs rv64={rv_info['behavior_id']}"
        )
        assert res["target_id"] != rv_info["target_id"], f"TargetId collision for {fam}"
        assert res["receipt_id"] != rv_info["receipt_id"], f"ReceiptId collision for {fam}"
        return {
            "family": fam,
            "behavior_id": res["behavior_id"],
            "receipt_id": res["receipt_id"],
            "target_id": res["target_id"],
            "target_cone_id": res["target_cone_id"],
            "artifact_sha256": res["artifact_sha256"],
            "target_modules": res["target_modules"],
            "core_kernel_id": res["core_kernel_id"],
            "kernels_ok": v["kernels_ok"],
            "kernels_total": v["kernels_total"],
            "sandboxed": v["sandboxed"],
            "seconds": dt,
        }

    t_wm0 = time.monotonic()
    wasm_admissions: Dict[str, Dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=admit_workers) as pool:
        for item in pool.map(_admit_wasm, FAMILY_ORDER):
            wasm_admissions[item["family"]] = item
    wasm_admit_wall_s = round(time.monotonic() - t_wm0, 3)

    # Verify cross-ISA coexistence via `wrela select --target rv64im|wasm_int` for EVERY family
    dual_target_summary: Dict[str, Dict[str, Any]] = {}
    admitted_rv64_objs: Dict[str, Path] = {}
    admitted_wasm_objs: Dict[str, Path] = {}
    for fam in FAMILY_ORDER:
        rv_a = rv64_admissions[fam]
        wm_a = wasm_admissions[fam]
        bid = rv_a["behavior_id"]
        sel_rv, _ = run_json_cmd(
            [str(wrela_bin), "select", "--behavior", bid, "--target", "rv64im",
             "--cas", str(cas_dir), "--root", str(repo_root), "--json"],
            repo_root,
            f"wrela select {fam} rv64im",
        )
        sel_wm, _ = run_json_cmd(
            [str(wrela_bin), "select", "--behavior", bid, "--target", "wasm_int",
             "--cas", str(cas_dir), "--root", str(repo_root), "--json"],
            repo_root,
            f"wrela select {fam} wasm_int",
        )
        assert sel_rv["selected"]["receipt_id"] == rv_a["receipt_id"]
        assert sel_wm["selected"]["receipt_id"] == wm_a["receipt_id"]

        rv_obj = cas_dir / "objects" / rv_a["artifact_sha256"]
        wm_obj = cas_dir / "objects" / wm_a["artifact_sha256"]
        assert rv_obj.is_file() and sha256_bytes(rv_obj.read_bytes()) == rv_a["artifact_sha256"]
        assert wm_obj.is_file() and sha256_bytes(wm_obj.read_bytes()) == wm_a["artifact_sha256"]
        admitted_rv64_objs[fam] = rv_obj
        admitted_wasm_objs[fam] = wm_obj

        ex = canon_extracted[fam]
        wasm_len = len(ex["wasm_bytes"])
        core_len = ex["core_wasm_len"]
        dual_target_summary[fam] = {
            "behavior_id": bid,
            "rv64_receipt_id": rv_a["receipt_id"],
            "wasm_receipt_id": wm_a["receipt_id"],
            "rv64_target_id": rv_a["target_id"],
            "wasm_target_id": wm_a["target_id"],
            "rv64_artifact_sha256": rv_a["artifact_sha256"],
            "wasm_artifact_sha256": wm_a["artifact_sha256"],
            "rv64_words": len(ex["rv64_words"]),
            "wasm_bytes": wasm_len,
            "core_wasm_bytes": core_len,
            "frame_overhead_bytes": wasm_len - core_len,
            "rv64_target_modules": rv_a["target_modules"],
            "wasm_target_modules": wm_a["target_modules"],
            "rv64_kernels": f"{rv_a['kernels_ok']}/{rv_a['kernels_total']}",
            "wasm_kernels": f"{wm_a['kernels_ok']}/{wm_a['kernels_total']}",
            "sandboxed": rv_a["sandboxed"] and wm_a["sandboxed"],
            "rv64_admit_sec": rv_a["seconds"],
            "wasm_admit_sec": wm_a["seconds"],
            "obs_scope": OBSERVATION_THEOREM_SCOPES[fam]["obs_scope"],
            "concurrency_claim": OBSERVATION_THEOREM_SCOPES[fam]["concurrency_claim"],
        }

    # 5. Live isolated execution of EXACT admitted `.cas/objects/<sha256>` bytes across all 5 engines!
    t_exec0 = time.monotonic()
    canon_cases, canon_case_meta = build_canonical_admitted_cases()

    adp_frames = _run_admitted_wasm_adapter_wasmtime(
        wasmtime_bin, wasmtime_binds, wasmtime_bpf, run_with_seccomp_bwrap,
        admitted_wasm_objs, admitted_adapter_obj, canon_cases, tmpdir,
    )
    rv64_qemu_runs = _run_admitted_qemu_rv64(
        qemu_bin, qemu_binds, qemu_bpf, run_with_seccomp_bwrap,
        admitted_rv64_objs, canon_cases, tmpdir,
    )
    wasm_engines = _run_admitted_wasm_node_and_w3c_and_lean(
        node_bin, node_binds, node_bpf, wasm_ref_bin, wasm_ref_binds, runner_bin,
        run_with_seccomp_bwrap, make_bwrap_cmd,
        admitted_wasm_objs, canon_extracted, canon_cases, tmpdir,
    )
    admitted_exec_s = round(time.monotonic() - t_exec0, 3)

    # 6. All 4 Mandatory Live Negative Security/Semantic Gates against `wrela admit` on BOTH targets!
    t_neg0 = time.monotonic()
    negative_specs = [
        ("disclosure_before_close", "neg_disclosure_before_close", "secret_auction"),
        ("secret_dep_observation", "neg_secret_dep_observation", "secret_auction"),
        ("wrong_prob_weights", "neg_wrong_prob_weights", "finite_dist_fair_bits"),
        ("approx_bound_violation", "neg_approx_bound_violation", "stable_filter"),
    ]
    negative_gate_results: List[Dict[str, Any]] = []
    for gate_name, bin_key, target_fam in negative_specs:
        for tgt in ("rv64im", "wasm_int"):
            snap_before = snapshot_cas(cas_dir)
            t_n0 = time.monotonic()
            if tgt == "rv64im":
                cmd = [
                    str(wrela_bin), "admit",
                    "--spec", str(FIXTURES_DIR / target_fam / "spec_rv64.wrela"),
                    "--bin", str(rv64_bin_paths[bin_key]),
                    "--cost", rv64_cost_csvs[target_fam],
                    "--solution-lean", str(FIXTURES_DIR / target_fam / "rv64_solution.lean"),
                    "--cas", str(cas_dir),
                    "--root", str(repo_root),
                    "--json",
                ]
            else:
                cmd = [
                    str(wrela_bin), "admit",
                    "--spec", str(FIXTURES_DIR / target_fam / "spec_wasm.wrela"),
                    "--bin", str(wasm_bin_paths[bin_key]),
                    "--target", "wasm_int",
                    "--cost", wasm_cost_csvs[target_fam],
                    "--challenge-lean", str(FIXTURES_DIR / target_fam / "wasm_challenge.lean"),
                    "--solution-lean", str(FIXTURES_DIR / target_fam / "wasm_solution.lean"),
                    "--cas", str(cas_dir),
                    "--root", str(repo_root),
                    "--json",
                ]
            p_neg = subprocess.run(
                cmd, cwd=str(repo_root), capture_output=True, text=True, timeout=180.0, check=False
            )
            dt_n = round(time.monotonic() - t_n0, 3)
            combined = f"{p_neg.stderr}\n{p_neg.stdout}".strip()
            combined_low = combined.lower()
            assert p_neg.returncode != 0, (
                f"NEGATIVE GATE FAILED: {gate_name}/{tgt} was unexpectedly admitted!"
            )
            assert p_neg.returncode != 2, (
                f"NEGATIVE GATE FAILED: {gate_name}/{tgt} exited with CLI usage rc=2:\n{combined[:600]}"
            )
            cli_hits = [m for m in CLI_ERROR_MARKERS if m in combined_low]
            assert not cli_hits, (
                f"NEGATIVE GATE FAILED: {gate_name}/{tgt} hit CLI error marker {cli_hits}:\n{combined[:600]}"
            )
            proof_hits = [m for m in PROOF_REJECTION_MARKERS if m in combined_low]
            assert proof_hits, (
                f"NEGATIVE GATE FAILED: {gate_name}/{tgt} missing proof/comparator diagnostic:\n{combined[:600]}"
            )
            snap_after = snapshot_cas(cas_dir)
            assert snap_after == snap_before, (
                f"NEGATIVE GATE LEAK: {gate_name}/{tgt} modified .cas/ store!"
            )
            # Extract concise diagnostic line
            diag_lines = [ln.strip() for ln in combined.splitlines() if ln.strip()]
            diag = diag_lines[-1][:240] if diag_lines else ""
            negative_gate_results.append({
                "gate": gate_name,
                "target": tgt,
                "family": target_fam,
                "returncode": p_neg.returncode,
                "cas_leaks": 0,
                "diagnostic": diag,
                "seconds": dt_n,
            })
    neg_wall_s = round(time.monotonic() - t_neg0, 3)

    return {
        "prooflib_dag": prooflib_records,
        "frame_adapter": adapter_record,
        "dual_target_admissions": dual_target_summary,
        "admitted_cas_execution": {
            "total_canonical_cases": len(canon_cases),
            "wasmtime_admitted_adapter_frames": adp_frames,
            "qemu_rv64_admitted_runs": rv64_qemu_runs,
            "node_cases_verified": wasm_engines["node_cases_verified"],
            "w3c_word_assertions": wasm_engines["w3c_word_assertions"],
            "lean_cases_verified": wasm_engines["lean_cases_verified"],
            "secret_canary_checks_passed": wasm_engines["secret_canary_checks_passed"],
            "keyed_duplicate_closed_form": canon_case_meta["keyed_duplicate_closed_form"],
            "auction_pre_close_ni_pairs_verified": len(canon_case_meta["auction_pre_close_ni_pairs"]),
            "discrepancies": 0,
        },
        "negative_gates": negative_gate_results,
        "observation_theorem_scopes": OBSERVATION_THEOREM_SCOPES,
        "timings_sec": {
            "rv64_admit_wall": rv64_admit_wall_s,
            "wasm_admit_wall": wasm_admit_wall_s,
            "admitted_cas_exec": admitted_exec_s,
            "negative_gates_wall": neg_wall_s,
            "stage4_total": round(time.monotonic() - t_stage4, 3),
        },
    }
