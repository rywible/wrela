#!/usr/bin/env python3
"""End-to-end verification harness for the RLE and core data-family RV64 proof corpus.

Stages:
  1. Dynamic Lean.collectAxioms audit across every declaration in
     RleCorpusProof.lean and DataFamilyProof.lean (zero sorryAx, strictly
     within {propext, Quot.sound, Classical.choice}, zero forbidden tokens).
  2. Tier 2A (wrela check-spec, wrela expand + idempotence) and Tier 0A
     (wrela-admit verify-canonical) certification on all 7 corpus specs.
  3. Live bwrap + seccomp-bpf + qemu-riscv64 execution parity via wrela eval-bin
     against golden Python reference oracles across all 6 executable RV64IM
     binaries plus both inverse RLE decoders.
  4. Live 6/6 sandboxed wrela-admit verification into a temporary CAS directory
     (removed on exit) for all 6 RV64IM admissions plus live 6/6 sandboxed
     impossibility refutation for rle_impossible_1024_512 (confirming no binary
     admission is accepted for it).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


ROOT = Path(__file__).resolve().parent.parent.parent
CORPUS_DIR = Path(__file__).resolve().parent

SPECS: List[Tuple[str, Path, bool]] = [
    ("rle_impossible_1024_512", ROOT / "specs/algorithms/rle_impossible_1024_512.wrela", False),
    ("rle_exact_511", ROOT / "specs/algorithms/rle_exact_511.wrela", True),
    ("rle_corrected_1024", ROOT / "specs/algorithms/rle_corrected_1024.wrela", True),
    ("bytes_filter", ROOT / "specs/algorithms/bytes_filter.wrela", True),
    ("canonical_utf8", ROOT / "specs/algorithms/canonical_utf8.wrela", True),
    ("bounded_tree_fold", ROOT / "specs/algorithms/bounded_tree_fold.wrela", True),
    ("map_256", ROOT / "specs/algorithms/map_256.wrela", True),
]

ADMIT_TARGETS: List[str] = [
    "rle_exact_511",
    "rle_corrected_1024",
    "bytes_filter",
    "canonical_utf8",
    "bounded_tree_fold",
    "map_256",
]

PERMITTED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"(?m)^\s*axiom\b", "custom axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bbv_decide\b", "bv_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\b", "partial"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bFloat\b", "Float"),
]


def run_cmd(
    cmd: Sequence[str],
    cwd: Path = ROOT,
    expect_ok: bool = True,
    env: Optional[Dict[str, str]] = None,
) -> Tuple[subprocess.CompletedProcess, int]:
    t0 = time.monotonic()
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
    )
    ms = int((time.monotonic() - t0) * 1000)
    if expect_ok and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}, {ms}ms): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if not expect_ok and proc.returncode == 0:
        raise RuntimeError(
            f"command UNEXPECTEDLY SUCCEEDED ({ms}ms): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc, ms


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def check_forbidden_lean_tokens(path: Path) -> None:
    cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
    for pat, label in FORBIDDEN_LEAN_PATTERNS:
        if re.search(pat, cleaned):
            raise RuntimeError(f"forbidden Lean construct '{label}' detected in {path}")


# ---------------------------------------------------------------------------
# Stage 1: Dynamic Lean.collectAxioms audit
# ---------------------------------------------------------------------------

def run_stage1(tmp: Path) -> Dict[str, object]:
    print("=== Stage 1: Dynamic Lean.collectAxioms & Zero-Sorry Audit ===")
    proof_files = [
        (
            "RleCorpusProof",
            CORPUS_DIR / "RleCorpusProof.lean",
            [
                ("RleCorpusProof.rleExact511EncWords", CORPUS_DIR / "rle_exact_511/prog.bin"),
                ("RleCorpusProof.rleExact511DecWords", CORPUS_DIR / "rle_exact_511/decode.bin"),
                ("RleCorpusProof.rleCorrected1024EncWords", CORPUS_DIR / "rle_corrected_1024/prog.bin"),
                ("RleCorpusProof.rleCorrected1024DecWords", CORPUS_DIR / "rle_corrected_1024/decode.bin"),
            ],
        ),
        (
            "DataFamilyProof",
            CORPUS_DIR / "DataFamilyProof.lean",
            [
                ("CorpusData.bytesFilterWords", CORPUS_DIR / "bytes_filter/prog.bin"),
                ("CorpusData.canonicalUtf8Words", CORPUS_DIR / "canonical_utf8/prog.bin"),
                ("CorpusData.boundedTreeFoldWords", CORPUS_DIR / "bounded_tree_fold/prog.bin"),
                ("CorpusData.map256Words", CORPUS_DIR / "map_256/prog.bin"),
            ],
        ),
    ]
    for _, pf, _ in proof_files:
        if not pf.is_file():
            raise RuntimeError(f"missing proof file: {pf}")
        check_forbidden_lean_tokens(pf)

    # Also scan every Solution.lean for forbidden tokens
    for name in ADMIT_TARGETS + ["rle_impossible_1024_512"]:
        sol = CORPUS_DIR / name / "Solution.lean"
        if not sol.is_file():
            raise RuntimeError(f"missing Solution.lean: {sol}")
        check_forbidden_lean_tokens(sol)

    olean_dir = tmp / "stage1_oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)
    lake_olean_root = ROOT / ".lake/build/lib/lean"

    env = os.environ.copy()
    existing_lp = env.get("LEAN_PATH", "")
    lp_parts = [str(olean_dir), str(lake_olean_root)]
    if existing_lp:
        lp_parts.append(existing_lp)
    env["LEAN_PATH"] = os.pathsep.join(lp_parts)

    module_reports: Dict[str, object] = {}
    total_decls = 0
    total_theorems = 0
    all_axioms: set[str] = set()
    verified_bins: Dict[str, int] = {}

    for mod_name, pf, word_bindings in proof_files:
        olean_out = olean_dir / f"{mod_name}.olean"
        _, compile_ms = run_cmd(
            ["lake", "env", "lean", "-o", str(olean_out), str(pf)],
            cwd=ROOT,
            env=env,
        )
        print(f"  compiled {mod_name}.lean ({compile_ms}ms)")

        dump_lines = "\n".join(
            f'  IO.println s!"WORDS={lean_sym}={{String.intercalate "," ({lean_sym}.map (fun w => toString w.toNat))}}"'
            for lean_sym, _ in word_bindings
        )
        inspector = tmp / f"inspect_{mod_name}.lean"
        inspector.write_text(
            f"""import Lean
import {mod_name}

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{{ module := `{mod_name} }}] {{}}
  let some modIdx := env.getModuleIdx? `{mod_name}
    | throw (IO.userError "module `{mod_name}` not found")
  let constNames := env.header.moduleData[modIdx]!.constNames
  let mut declCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut usedAxioms : NameSet := {{}}
  let coreCtx : Core.Context := {{ fileName := "inspect", fileMap := FileMap.ofString "" }}
  let coreState : Core.State := {{ env := env }}
  for n in constNames do
    if !n.isInternal then
      if let some ci := env.constants.find? n then
        match ci with
        | .thmInfo _ =>
          declCount := declCount + 1
          thmCount := thmCount + 1
          let (axs, _) ← ((Lean.collectAxioms n : CoreM (Array Name)).toIO coreCtx coreState)
          for ax in axs do
            usedAxioms := usedAxioms.insert ax
        | .defnInfo v =>
          declCount := declCount + 1
          if v.safety != DefinitionSafety.safe then
            throw (IO.userError s!"non-safe definition: {{n}}")
          let (axs, _) ← ((Lean.collectAxioms n : CoreM (Array Name)).toIO coreCtx coreState)
          for ax in axs do
            usedAxioms := usedAxioms.insert ax
        | .axiomInfo _ =>
          throw (IO.userError s!"custom axiom declared in module: {{n}}")
        | _ => pure ()
  let axList := usedAxioms.toList.map toString
  IO.println s!"DECLS={{declCount}}"
  IO.println s!"THEOREMS={{thmCount}}"
  IO.println s!"AXIOMS={{String.intercalate "," axList}}"
{dump_lines}
""",
            encoding="utf-8",
        )
        proc, inspect_ms = run_cmd(
            ["lake", "env", "lean", "--run", str(inspector)],
            cwd=ROOT,
            env=env,
        )
        decls = 0
        thms = 0
        axioms: List[str] = []
        lean_words_map: Dict[str, List[int]] = {}
        for line in proc.stdout.splitlines():
            if line.startswith("DECLS="):
                decls = int(line.split("=", 1)[1].strip())
            elif line.startswith("THEOREMS="):
                thms = int(line.split("=", 1)[1].strip())
            elif line.startswith("AXIOMS="):
                raw = line.split("=", 1)[1].strip()
                axioms = sorted(a for a in raw.split(",") if a)
            elif line.startswith("WORDS="):
                payload = line.split("=", 1)[1]
                sym, csv = payload.split("=", 1)
                lean_words_map[sym] = [int(x) for x in csv.split(",") if x]

        bad_axioms = [a for a in axioms if a not in PERMITTED_AXIOMS]
        if bad_axioms:
            raise RuntimeError(f"{mod_name} depends on forbidden axioms: {bad_axioms}")
        if thms == 0:
            raise RuntimeError(f"{mod_name} declared zero theorems")

        for lean_sym, bin_path in word_bindings:
            if not bin_path.is_file():
                raise RuntimeError(f"missing committed binary: {bin_path}")
            if lean_sym not in lean_words_map:
                raise RuntimeError(f"missing Lean word dump for {lean_sym}")
            raw_bytes = bin_path.read_bytes()
            if len(raw_bytes) == 0 or len(raw_bytes) % 4 != 0:
                raise RuntimeError(f"invalid binary byte length ({len(raw_bytes)}) for {bin_path}")
            disk_words = list(struct.unpack(f"<{len(raw_bytes) // 4}I", raw_bytes))
            lean_words = lean_words_map[lean_sym]
            if disk_words != lean_words:
                raise RuntimeError(
                    f"bit-exact mismatch between {bin_path.relative_to(ROOT)} ({len(disk_words)}w) "
                    f"and {lean_sym} ({len(lean_words)}w)"
                )
            rel = str(bin_path.relative_to(CORPUS_DIR))
            verified_bins[rel] = len(disk_words)

        total_decls += decls
        total_theorems += thms
        all_axioms.update(axioms)
        module_reports[mod_name] = {
            "declarations": decls,
            "theorems": thms,
            "axioms": axioms,
            "compile_ms": compile_ms,
            "inspect_ms": inspect_ms,
        }
        print(
            f"  PASS  {mod_name}: decls={decls}, theorems={thms}, "
            f"axioms={axioms}, bin_parity={len(word_bindings)}/{len(word_bindings)} ({inspect_ms}ms)"
        )

    assert len(verified_bins) == 8, f"expected 8 verified binaries, got {len(verified_bins)}"
    print(f"  PASS  bit-exact .bin <-> Lean word list parity verified for all {len(verified_bins)}/8 binaries")

    return {
        "modules": module_reports,
        "total_declarations": total_decls,
        "total_theorems": total_theorems,
        "axioms": sorted(all_axioms),
        "verified_bins": verified_bins,
    }


# ---------------------------------------------------------------------------
# Stage 2: Tier 2A + Tier 0A spec certification on all 7 specs
# ---------------------------------------------------------------------------

def run_stage2(wrela: Path, wrela_admit: Path, tmp: Path) -> Dict[str, Dict[str, object]]:
    print("=== Stage 2: Tier 2A (check-spec, expand) & Tier 0A (verify-canonical) ===")
    spec_meta: Dict[str, Dict[str, object]] = {}
    for name, spec_path, executable in SPECS:
        if not spec_path.is_file():
            raise RuntimeError(f"missing spec: {spec_path}")

        chk_proc, _ = run_cmd(
            [str(wrela), "check-spec", str(spec_path), "--root", str(ROOT), "--json"],
            cwd=ROOT,
        )
        chk = json.loads(chk_proc.stdout)
        assert chk["name"] == name, f"spec name mismatch: {chk['name']} != {name}"

        exp_dir = tmp / f"exp_{name}"
        exp_proc, _ = run_cmd(
            [
                str(wrela),
                "expand",
                str(spec_path),
                "--out-dir",
                str(exp_dir),
                "--root",
                str(ROOT),
                "--json",
            ],
            cwd=ROOT,
        )
        exp = json.loads(exp_proc.stdout)
        assert exp["behavior_id"] == chk["behavior_id"], f"{name}: expand BehaviorId mismatch"
        assert exp["deploy_id"] == chk["deploy_id"], f"{name}: expand DeployId mismatch"

        # Check expand idempotence: expand(expand(x)) == expand(x)
        exp2_dir = tmp / f"exp2_{name}"
        run_cmd(
            [
                str(wrela),
                "expand",
                str(exp_dir / "canonical.wrela"),
                "--out-dir",
                str(exp2_dir),
                "--root",
                str(ROOT),
                "--json",
            ],
            cwd=ROOT,
        )
        assert (exp_dir / "canonical.wrela").read_bytes() == (
            exp2_dir / "canonical.wrela"
        ).read_bytes(), f"{name}: expand not idempotent"

        ver_proc, _ = run_cmd(
            [
                str(wrela_admit),
                "verify-canonical",
                "--spec",
                str(spec_path),
                "--behavior-tlv",
                str(exp_dir / "behavior.tlv"),
                "--deploy-tlv",
                str(exp_dir / "deploy.tlv"),
                "--behavior-id",
                chk["behavior_id"],
                "--deploy-id",
                chk["deploy_id"],
                "--root",
                str(ROOT),
                "--json",
            ],
            cwd=ROOT,
        )
        ver = json.loads(ver_proc.stdout)
        assert ver["behavior_id"] == chk["behavior_id"]
        assert ver["deploy_id"] == chk["deploy_id"]

        spec_meta[name] = {
            "spec_path": str(spec_path.relative_to(ROOT)),
            "executable": executable,
            "behavior_id": ver["behavior_id"],
            "deploy_id": ver["deploy_id"],
            "size_range": chk["size_range"],
        }
        print(
            f"  PASS  {name}: bid={ver['behavior_id'][:16]}... "
            f"did={ver['deploy_id'][:16]}... range={chk['size_range']}"
        )
    return spec_meta


# ---------------------------------------------------------------------------
# Stage 3: Live bwrap + seccomp-bpf + qemu-riscv64 execution parity
# ---------------------------------------------------------------------------

def eval_bin_qemu(
    wrela: Path,
    bin_path: Path,
    arrays: Optional[List[List[int]]] = None,
    scalars: Optional[List[int]] = None,
    out_is_array: bool = False,
    out_words: int = 1,
) -> object:
    cmd = [str(wrela), "eval-bin", "--bin", str(bin_path), "--mode", "pure", "--root", str(ROOT), "--json"]
    if arrays is not None:
        if len(arrays) == 1:
            cmd += ["--input", ",".join(str(x) for x in arrays[0])]
        elif len(arrays) == 2:
            cmd += [
                "--input",
                ",".join(str(x) for x in arrays[0]),
                "--input2",
                ",".join(str(x) for x in arrays[1]),
            ]
        else:
            raise ValueError(f"unsupported array count {len(arrays)}")
    if scalars:
        cmd += ["--args", ",".join(str(x) for x in scalars)]
    if out_is_array:
        cmd += ["--out-is-array", "--out-words", str(out_words)]
    proc, _ = run_cmd(cmd, cwd=ROOT)
    return json.loads(proc.stdout)["result"]


def oracle_rle_encode_255(bs: Sequence[int]) -> List[Tuple[int, int]]:
    if not bs:
        return []
    runs: List[Tuple[int, int]] = []
    cur, cnt = bs[0], 1
    for b in bs[1:]:
        if b == cur and cnt < 255:
            cnt += 1
        else:
            runs.append((cnt, cur))
            cur, cnt = b, 1
    runs.append((cnt, cur))
    return runs


def oracle_canonical_utf8(bs: Sequence[int]) -> Tuple[bool, int]:
    i = 0
    n = len(bs)
    scalars = 0
    while i < n:
        b0 = bs[i]
        if b0 <= 0x7F:
            i += 1
            scalars += 1
        elif 0xC2 <= b0 <= 0xDF:
            if i + 1 >= n or not (0x80 <= bs[i + 1] <= 0xBF):
                return False, 1
            i += 2
            scalars += 1
        elif 0xE0 <= b0 <= 0xEF:
            if i + 2 >= n:
                return False, 1
            b1, b2 = bs[i + 1], bs[i + 2]
            if not (0x80 <= b1 <= 0xBF and 0x80 <= b2 <= 0xBF):
                return False, 1
            if b0 == 0xE0 and b1 < 0xA0:
                return False, 1
            if b0 == 0xED and b1 >= 0xA0:
                return False, 1
            i += 3
            scalars += 1
        elif 0xF0 <= b0 <= 0xF4:
            if i + 3 >= n:
                return False, 1
            b1, b2, b3 = bs[i + 1], bs[i + 2], bs[i + 3]
            if not (0x80 <= b1 <= 0xBF and 0x80 <= b2 <= 0xBF and 0x80 <= b3 <= 0xBF):
                return False, 1
            if b0 == 0xF0 and b1 < 0x90:
                return False, 1
            if b0 == 0xF4 and b1 >= 0x90:
                return False, 1
            i += 4
            scalars += 1
        else:
            return False, 1
    return True, scalars


def oracle_tree_fold(arities: Sequence[int], vals: Sequence[int]) -> Tuple[bool, int]:
    need = 1
    acc = 0
    for a, v in zip(arities, vals):
        if need == 0:
            return False, 1
        need = need - 1 + a
        acc += v
    if need != 0:
        return False, 2
    return True, acc


def oracle_map_256(
    keys: Sequence[int], vals: Sequence[int], op: int, key: int, val: int
) -> Tuple[int, int, List[int], List[int]]:
    if op == 0:
        for k, v in zip(keys, vals):
            if k == key:
                return 0, v, [], []
        return 1, 0, [], []
    # op == 1: insert/replace
    for idx, k in enumerate(keys):
        if k == key:
            new_vals = list(vals)
            new_vals[idx] = val
            return 0, len(keys), list(keys), new_vals
    if len(keys) >= 256:
        return 1, 256, [], []
    pos = 0
    while pos < len(keys) and keys[pos] < key:
        pos += 1
    new_keys = list(keys[:pos]) + [key] + list(keys[pos:])
    new_vals = list(vals[:pos]) + [val] + list(vals[pos:])
    return 0, len(new_keys), new_keys, new_vals


def run_stage3(wrela: Path) -> Dict[str, int]:
    print("=== Stage 3: Live bwrap + seccomp-bpf + qemu-riscv64 Execution Parity ===")
    counts: Dict[str, int] = {}

    # 1. rle_exact_511 + inverse decode
    rle511_cases = [
        ("empty", []),
        ("single", [42]),
        ("mixed", [5, 5, 5, 9, 2, 2, 0, 255, 255]),
        ("split_300", [7] * 300),
        ("alt_511", [i % 2 for i in range(511)]),
    ]
    enc511 = CORPUS_DIR / "rle_exact_511/prog.bin"
    dec511 = CORPUS_DIR / "rle_exact_511/decode.bin"
    for label, bs in rle511_cases:
        exp_runs = oracle_rle_encode_255(bs)
        rc = eval_bin_qemu(wrela, enc511, [bs])
        assert rc == len(exp_runs), f"rle_exact_511 {label}: rc={rc} != {len(exp_runs)}"
        out = eval_bin_qemu(wrela, enc511, [bs], out_is_array=True, out_words=1 + 2 * len(exp_runs))
        exp_words = [len(exp_runs)] + [x for c, v in exp_runs for x in (c, v)]
        assert out == exp_words, f"rle_exact_511 {label}: OUT mismatch"
        dec_len = eval_bin_qemu(wrela, dec511, [out])
        assert dec_len == len(bs), f"rle_exact_511 decode len {label}: {dec_len} != {len(bs)}"
        if bs:
            dec = eval_bin_qemu(wrela, dec511, [out], out_is_array=True, out_words=len(bs))
            assert dec == bs, f"rle_exact_511 roundtrip {label}: mismatch"
    counts["rle_exact_511"] = len(rle511_cases)
    print(f"  PASS  rle_exact_511 + decode ({len(rle511_cases)} cases, incl. 511-byte alt & 300-byte split)")

    # 2. rle_corrected_1024 + inverse decode
    rle1024_cases = [
        ("empty", []),
        ("alt_513", [i % 2 for i in range(513)]),
        ("alt_1024", [i % 2 for i in range(1024)]),
        ("same_1024", [9] * 1024),
        ("mixed_1024", ([3] * 260) + ([i % 7 for i in range(504)]) + ([250] * 260)),
    ]
    enc1024 = CORPUS_DIR / "rle_corrected_1024/prog.bin"
    dec1024 = CORPUS_DIR / "rle_corrected_1024/decode.bin"
    for label, bs in rle1024_cases:
        exp_runs = oracle_rle_encode_255(bs)
        rc = eval_bin_qemu(wrela, enc1024, [bs])
        assert rc == len(exp_runs), f"rle_corrected_1024 {label}: rc={rc} != {len(exp_runs)}"
        if exp_runs:
            out = eval_bin_qemu(wrela, enc1024, [bs], out_is_array=True, out_words=len(exp_runs))
            exp_packed = [(c << 8) | v for c, v in exp_runs]
            assert out == exp_packed, f"rle_corrected_1024 {label}: OUT mismatch"
            dec_len = eval_bin_qemu(wrela, dec1024, [out])
            assert dec_len == len(bs), f"rle_corrected_1024 decode len {label}: {dec_len} != {len(bs)}"
            dec = eval_bin_qemu(wrela, dec1024, [out], out_is_array=True, out_words=len(bs))
            assert dec == bs, f"rle_corrected_1024 roundtrip {label}: mismatch"
    counts["rle_corrected_1024"] = len(rle1024_cases)
    print(f"  PASS  rle_corrected_1024 + decode ({len(rle1024_cases)} cases, incl. 513 & 1024-byte alt)")

    # 3. bytes_filter
    bf_cases = [
        ("empty", [], 10),
        ("all_dropped", [0, 1, 5, 9], 10),
        ("all_kept", [10, 255, 10, 42], 10),
        ("stable_dups", [5, 10, 3, 10, 99, 1, 99, 10, 255, 9], 10),
        ("max_1024", [(i * 37) % 256 for i in range(1024)], 128),
    ]
    bf_bin = CORPUS_DIR / "bytes_filter/prog.bin"
    for label, bs, th in bf_cases:
        exp = [b for b in bs if b >= th]
        cnt = eval_bin_qemu(wrela, bf_bin, [bs], [th])
        assert cnt == len(exp), f"bytes_filter {label}: cnt={cnt} != {len(exp)}"
        if exp:
            out = eval_bin_qemu(wrela, bf_bin, [bs], [th], out_is_array=True, out_words=len(exp))
            assert out == exp, f"bytes_filter {label}: OUT mismatch"
    counts["bytes_filter"] = len(bf_cases)
    print(f"  PASS  bytes_filter ({len(bf_cases)} cases, incl. empty/all-drop/all-keep/stable-dups/1024)")

    # 4. canonical_utf8
    utf8_cases = [
        ("empty", []),
        ("ascii", list(b"Wrela RV64 corpus!")),
        ("2byte_min", [0xC2, 0x80]),
        ("2byte_max", [0xDF, 0xBF]),
        ("3byte_e0_min", [0xE0, 0xA0, 0x80]),
        ("3byte_pre_surr", [0xED, 0x9F, 0xBF]),
        ("3byte_post_surr", [0xEE, 0x80, 0x80]),
        ("4byte_f0_min", [0xF0, 0x90, 0x80, 0x80]),
        ("4byte_f4_max", [0xF4, 0x8F, 0xBF, 0xBF]),
        ("mixed_valid", list("Aé€😀".encode("utf-8"))),
        ("overlong_2_c0", [0xC0, 0x80]),
        ("overlong_2_c1", [0xC1, 0xBF]),
        ("overlong_3_e0_80", [0xE0, 0x80, 0x80]),
        ("overlong_3_e0_9f", [0xE0, 0x9F, 0xBF]),
        ("overlong_4_f0_80", [0xF0, 0x80, 0x80, 0x80]),
        ("overlong_4_f0_8f", [0xF0, 0x8F, 0xBF, 0xBF]),
        ("surrogate_d800", [0xED, 0xA0, 0x80]),
        ("surrogate_dfff", [0xED, 0xBF, 0xBF]),
        ("oor_110000", [0xF4, 0x90, 0x80, 0x80]),
        ("oor_f5", [0xF5, 0x80, 0x80, 0x80]),
        ("oor_ff", [0xFF]),
        ("trunc_2", [0xC2]),
        ("trunc_3", [0xE2, 0x82]),
        ("trunc_4", [0xF0, 0x9F, 0x98]),
        ("stray_cont", [0x80]),
        ("extra_cont", [0xC2, 0x80, 0x80]),
    ]
    utf8_bin = CORPUS_DIR / "canonical_utf8/prog.bin"

    def _check_utf8(item: Tuple[str, List[int]]) -> None:
        label, bs = item
        ok, exp_val = oracle_canonical_utf8(bs)
        out = eval_bin_qemu(wrela, utf8_bin, [bs], out_is_array=True, out_words=2)
        exp_out = [0 if ok else 1, exp_val]
        assert out == exp_out, f"canonical_utf8 {label}: got {out} != {exp_out}"

    with ThreadPoolExecutor(max_workers=8) as pool:
        list(pool.map(_check_utf8, utf8_cases))
    counts["canonical_utf8"] = len(utf8_cases)
    print(f"  PASS  canonical_utf8 ({len(utf8_cases)} cases, incl. overlongs/surrogates/OOR/truncation)")

    # 5. bounded_tree_fold
    tree_cases = [
        ("empty_len0", [], []),
        ("leaf", [0], [42]),
        ("rose_3", [2, 0, 0], [10, 20, 30]),
        ("nested_rose", [3, 0, 2, 0, 0, 1, 0], [1, 2, 3, 4, 5, 6, 7]),
        ("deep_16", [1] * 15 + [0], list(range(1, 17))),
        ("max_64", [1] * 63 + [0], [100] * 64),
        ("malformed_trailing", [0, 0], [1, 2]),
        ("malformed_truncated", [2, 0], [1, 2]),
        ("malformed_mid_trailing", [1, 0, 0], [1, 2, 3]),
    ]
    tree_bin = CORPUS_DIR / "bounded_tree_fold/prog.bin"
    for label, ar, vs in tree_cases:
        ok, exp_val = oracle_tree_fold(ar, vs)
        out = eval_bin_qemu(wrela, tree_bin, [ar, vs], out_is_array=True, out_words=2)
        exp_out = [0 if ok else 1, exp_val]
        assert out == exp_out, f"bounded_tree_fold {label}: got {out} != {exp_out}"
    counts["bounded_tree_fold"] = len(tree_cases)
    print(f"  PASS  bounded_tree_fold ({len(tree_cases)} cases, incl. empty-len0, deep-16, max-64, malformed)")

    # 6. map_256
    ks256 = [i * 2 for i in range(256)]
    vs256 = [i * 10 + 1 for i in range(256)]
    map_cases = [
        ("empty_lookup_miss", [], [], 0, 42, 0),
        ("empty_insert", [], [], 1, 42, 999),
        ("head_insert", [10, 30], [100, 300], 1, 5, 50),
        ("mid_insert", [10, 30], [100, 300], 1, 20, 200),
        ("tail_insert", [10, 30], [100, 300], 1, 40, 400),
        ("lookup_hit", [10, 20, 30], [100, 200, 300], 0, 20, 0),
        ("lookup_miss", [10, 20, 30], [100, 200, 300], 0, 25, 0),
        ("overwrite_small", [10, 20, 30], [100, 200, 300], 1, 20, 9999),
        ("full_256_lookup_hit", ks256, vs256, 0, 510, 0),
        ("full_256_overwrite", ks256, vs256, 1, 200, 77777),
        ("full_256_reject_257", ks256, vs256, 1, 999, 123),
    ]
    map_bin = CORPUS_DIR / "map_256/prog.bin"

    def _check_map(item: Tuple[str, List[int], List[int], int, int, int]) -> None:
        label, ks, vs, op, key, val = item
        exp_st, exp_res, exp_ks, exp_vs = oracle_map_256(ks, vs, op, key, val)
        out_words = 2 + len(exp_ks) + len(exp_vs)
        out = eval_bin_qemu(
            wrela, map_bin, [ks, vs], [op, key, val], out_is_array=True, out_words=out_words
        )
        exp_out = [exp_st, exp_res] + exp_ks + exp_vs
        assert out == exp_out, f"map_256 {label}: mismatch (status/res={out[:2]} vs {exp_out[:2]})"

    with ThreadPoolExecutor(max_workers=8) as pool:
        list(pool.map(_check_map, map_cases))
    counts["map_256"] = len(map_cases)
    print(f"  PASS  map_256 ({len(map_cases)} cases, incl. empty, overwrite-256, reject-257)")

    return counts


# ---------------------------------------------------------------------------
# Stage 4: Live 6/6 sandboxed wrela-admit admissions + RLE refutation
# ---------------------------------------------------------------------------

def run_stage4(
    wrela: Path,
    wrela_admit: Path,
    spec_meta: Dict[str, Dict[str, object]],
    tmp: Path,
) -> Dict[str, object]:
    print("=== Stage 4: Live 6/6 Sandboxed Admissions & RLE Impossibility Refutation ===")
    cas_dir = tmp / "cas"
    admissions: Dict[str, Dict[str, object]] = {}

    spec_map = {name: sp for name, sp, _ in SPECS}

    for name in ADMIT_TARGETS:
        spec_p = spec_map[name]
        fdir = CORPUS_DIR / name
        bin_p = fdir / "prog.bin"
        bin_words = len(bin_p.read_bytes()) // 4
        cost_s = (fdir / "cost.txt").read_text(encoding="utf-8").strip()
        sol_p = fdir / "Solution.lean"

        admit_cmd = [
            str(wrela),
            "admit",
            "--spec",
            str(spec_p),
            "--bin",
            str(bin_p),
            "--cost",
            cost_s,
            "--solution-lean",
            str(sol_p),
            "--cas",
            str(cas_dir),
            "--root",
            str(ROOT),
            "--json",
        ]
        t0 = time.monotonic()
        proc = subprocess.run(
            admit_cmd,
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        elapsed_ms = int((time.monotonic() - t0) * 1000)

        if proc.returncode != 0:
            err_text = (proc.stderr or "") + (proc.stdout or "")
            raise RuntimeError(
                f"wrela admit failed for {name} ({bin_words}w, rc={proc.returncode}):\n{err_text}"
            )

        res = json.loads(proc.stdout)
        verdict = res["verdict"]
        assert verdict["accepted"] is True, f"{name}: admission not accepted: {res}"
        assert verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6, (
            f"{name}: expected 6/6 kernels, got {verdict}"
        )
        assert verdict["sandboxed"] is True, f"{name}: admission must be sandboxed"
        if name in spec_meta:
            assert res["behavior_id"] == spec_meta[name]["behavior_id"]
            assert res["deploy_id"] == spec_meta[name]["deploy_id"]

        receipt_id = res["receipt_id"]
        rec_path = cas_dir / "receipts" / f"{receipt_id}.json"
        assert rec_path.is_file(), f"{name}: receipt missing at {rec_path}"
        admissions[name] = {
            "mode": "wrela_admit_cas",
            "bin_words": bin_words,
            "receipt_id": receipt_id,
            "behavior_id": res["behavior_id"],
            "deploy_id": res["deploy_id"],
            "kernels_ok": verdict["kernels_ok"],
            "kernels_total": verdict["kernels_total"],
            "sandboxed": verdict["sandboxed"],
            "wall_time_ms": res["wall_time_ms"],
            "elapsed_ms": elapsed_ms,
        }
        print(
            f"  PASS  admit {name} ({bin_words}w): 6/6 sandboxed CAS, receipt={receipt_id[:16]}..., "
            f"wall={res['wall_time_ms']}ms"
        )

    # Live 6/6 sandboxed refutation for rle_impossible_1024_512 via wrela-admit refute
    ref_dir = CORPUS_DIR / "rle_impossible_1024_512"
    ref_ch = ref_dir / "Challenge.lean"
    ref_sol = ref_dir / "Solution.lean"

    # Verify rle_impossible_1024_512/Challenge.lean's canonicalBehavior matches live wrela emit-challenge verbatim
    ref_emit_proc, _ = run_cmd(
        [
            str(wrela),
            "emit-challenge",
            "--spec",
            str(spec_map["rle_impossible_1024_512"]),
            "--bin",
            str(CORPUS_DIR / "bytes_filter/prog.bin"),
            "--cost",
            (CORPUS_DIR / "bytes_filter/cost.txt").read_text(encoding="utf-8").strip(),
            "--root",
            str(ROOT),
        ],
        cwd=ROOT,
    )

    def _extract_canonical_behavior(lean_src: str) -> str:
        m = re.search(
            r"(def canonicalBehavior\s*:\s*WrelaCore\.Core\.Canonical\.CanonBehavior\s*:=\s*\n[^\n]+)",
            lean_src,
        )
        if not m:
            raise RuntimeError("could not locate canonicalBehavior definition")
        return m.group(1).strip()

    live_cb = _extract_canonical_behavior(ref_emit_proc.stdout)
    file_cb = _extract_canonical_behavior(ref_ch.read_text(encoding="utf-8"))
    assert live_cb == file_cb, (
        "rle_impossible_1024_512/Challenge.lean canonicalBehavior drifted from live wrela emit-challenge"
    )

    ref_exp_dir = tmp / "ref_exp_rle_impossible"
    ref_exp_proc, _ = run_cmd(
        [
            str(wrela),
            "expand",
            str(spec_map["rle_impossible_1024_512"]),
            "--out-dir",
            str(ref_exp_dir),
            "--root",
            str(ROOT),
            "--json",
        ],
        cwd=ROOT,
    )
    ref_exp = json.loads(ref_exp_proc.stdout)
    ref_bid = ref_exp["behavior_id"]

    ref_proc, ref_ms = run_cmd(
        [
            str(wrela_admit),
            "refute",
            "--spec",
            str(spec_map["rle_impossible_1024_512"]),
            "--behavior-tlv",
            str(ref_exp_dir / "behavior.tlv"),
            "--deploy-tlv",
            str(ref_exp_dir / "deploy.tlv"),
            "--behavior-id",
            ref_bid,
            "--challenge-lean",
            str(ref_ch),
            "--solution-lean",
            str(ref_sol),
            "--cas",
            str(cas_dir),
            "--root",
            str(ROOT),
            "--json",
        ],
        cwd=ROOT,
    )
    ref_res = json.loads(ref_proc.stdout)
    ref_verdict = ref_res["verdict"]
    assert ref_verdict["accepted"] is True, f"refutation not accepted: {ref_res}"
    assert ref_verdict["kernels_ok"] == 6 and ref_verdict["kernels_total"] == 6
    assert ref_verdict["sandboxed"] is True
    ref_receipt_id = ref_res["receipt_id"]
    ref_head = cas_dir / "heads" / "refutation" / ref_bid
    assert ref_head.is_file(), f"refutation head missing at {ref_head}"
    ref_head_json = json.loads(ref_head.read_text(encoding="utf-8"))
    assert ref_head_json["record_digest"] == ref_res["record_digest"]
    ref_inst_rec = json.loads((cas_dir / "objects" / ref_res["record_digest"]).read_text(encoding="utf-8"))
    assert ref_inst_rec["target_digest"] == ref_receipt_id

    # Confirm rle_impossible_1024_512 is NEVER falsely admitted as a binary
    neg_cas = tmp / "neg_cas_impossible"
    neg_proc, _ = run_cmd(
        [
            str(wrela),
            "admit",
            "--spec",
            str(spec_map["rle_impossible_1024_512"]),
            "--bin",
            str(CORPUS_DIR / "bytes_filter/prog.bin"),
            "--cost",
            (CORPUS_DIR / "bytes_filter/cost.txt").read_text(encoding="utf-8").strip(),
            "--solution-lean",
            str(CORPUS_DIR / "rle_impossible_1024_512/Solution.lean"),
            "--cas",
            str(neg_cas),
            "--root",
            str(ROOT),
            "--json",
        ],
        cwd=ROOT,
        expect_ok=False,
    )
    if neg_cas.exists():
        leaked = [p for p in neg_cas.rglob("*") if p.is_file()]
        assert not leaked, f"rejected impossible admission leaked CAS files: {leaked}"

    refutation = {
        "spec": "rle_impossible_1024_512",
        "behavior_id": ref_bid,
        "deploy_id": spec_meta["rle_impossible_1024_512"]["deploy_id"]
        if "rle_impossible_1024_512" in spec_meta
        else ref_exp["deploy_id"],
        "refutation_receipt_id": ref_receipt_id,
        "kernels_ok": ref_verdict["kernels_ok"],
        "kernels_total": ref_verdict["kernels_total"],
        "sandboxed": ref_verdict["sandboxed"],
        "elapsed_ms": ref_ms,
        "binary_admission_rejected": True,
        "rejection_excerpt": (neg_proc.stderr or neg_proc.stdout).strip().splitlines()[0][:140],
    }
    print(
        f"  PASS  refute rle_impossible_1024_512: 6/6 sandboxed CAS, "
        f"receipt={ref_receipt_id[:16]}..., binary admission REJECTED ({ref_ms}ms)"
    )

    return {"admissions": admissions, "refutation": refutation}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--wrela", default=str(ROOT / "target/release/wrela"))
    ap.add_argument("--wrela-admit", default=str(ROOT / "target/release/wrela-admit"))
    ap.add_argument("--stages", default="1,2,3,4")
    ap.add_argument("--json-out", default=None)
    args = ap.parse_args()

    wrela = Path(args.wrela).resolve()
    wrela_admit = Path(args.wrela_admit).resolve()
    stages = {int(s.strip()) for s in args.stages.split(",") if s.strip()}

    if (stages & {2, 3, 4}) and not wrela.is_file():
        raise SystemExit(f"FAIL: wrela binary not found at {wrela}")
    if (stages & {2, 4}) and not wrela_admit.is_file():
        raise SystemExit(f"FAIL: wrela-admit binary not found at {wrela_admit}")

    tmp = Path(tempfile.mkdtemp(prefix="wrela_corpus_data_"))
    try:
        report: Dict[str, object] = {}
        spec_meta: Dict[str, Dict[str, object]] = {}
        if 1 in stages:
            report["stage1_lean_axioms"] = run_stage1(tmp)
        if 2 in stages:
            spec_meta = run_stage2(wrela, wrela_admit, tmp)
            report["stage2_spec_certification"] = spec_meta
        if 3 in stages:
            report["stage3_qemu_parity"] = run_stage3(wrela)
        if 4 in stages:
            report["stage4_six_kernel"] = run_stage4(wrela, wrela_admit, spec_meta, tmp)

        if args.json_out:
            Path(args.json_out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print("OK  RLE & Core Data-Family RV64 Corpus verification passed!")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
