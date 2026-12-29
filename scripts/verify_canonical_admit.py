#!/usr/bin/env python3
"""Live 6-kernel Canonical RV64 admission + adversarial negative verification.

Runs against the real `wrela` and `wrela-admit` binaries (sandboxed `bwrap` + `seccomp`
6-kernel quorum) using a clean temporary CAS directory so the repo never retains
`.cas/` or `.scratch/` state.
"""

import argparse
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path


FIXTURES = [
    ("min_u64", "pure"),
    ("counter", "transition"),
    ("add1_codec", "birel"),
]


def run_cmd(cmd, cwd, expect_ok=True):
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    if expect_ok and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}, {elapsed_ms}ms): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if not expect_ok and proc.returncode == 0:
        raise RuntimeError(
            f"command UNEXPECTEDLY SUCCEEDED ({elapsed_ms}ms): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc, elapsed_ms


def emit_tlvs_via_check_spec(wrela, root, spec_path, out_dir):
    """Use `wrela check-spec --json` to inspect IDs and build TLVs via `wrela emit-challenge`."""
    proc, _ = run_cmd(
        [str(wrela), "check-spec", "--spec", str(spec_path), "--root", str(root), "--json"],
        cwd=root,
        expect_ok=True,
    )
    assert "authored_certified" not in proc.stdout, "must never claim authored_certified"
    data = json.loads(proc.stdout)
    assert data["spec_version"] == "canonical", f"bad spec_version: {data}"
    assert data["source_authority"] == "canonical_only", f"bad source_authority: {data}"
    assert data["checker_version"] == 1, f"bad checker_version: {data}"
    assert data["tlv_version"] == 1, f"bad tlv_version: {data}"
    return data


def patch_u64(raw: bytes, offset: int, val: int) -> bytes:
    buf = bytearray(raw)
    buf[offset : offset + 8] = struct.pack("<Q", val)
    return bytes(buf)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    ap.add_argument("--wrela", default=None)
    ap.add_argument("--wrela-admit", default=None)
    ap.add_argument("--json-out", default=None)
    args = ap.parse_args()

    root = Path(args.root).resolve()
    wrela = Path(args.wrela).resolve() if args.wrela else root / "target/release/wrela"
    wrela_admit = (
        Path(args.wrela_admit).resolve()
        if args.wrela_admit
        else wrela.parent / "wrela-admit"
    )
    if not wrela.is_file():
        raise SystemExit(f"FAIL: wrela binary not found at {wrela}")
    if not wrela_admit.is_file():
        raise SystemExit(f"FAIL: wrela-admit binary not found at {wrela_admit}")

    tmp = Path(tempfile.mkdtemp(prefix="wrela_canonical_admit_live_"))
    try:
        cas_dir = tmp / "cas"
        admitted = []

        # ------------------------------------------------------------------
        # Part 1: Live 6-kernel RV64 admissions (Pure, Transition, BiRel)
        # ------------------------------------------------------------------
        print("=== Part 1: Live 6-Kernel RV64 Canonical Admissions ===")
        for name, kind in FIXTURES:
            fdir = root / "cas_seed/canonical" / name
            spec_p = fdir / "spec.wrela"
            bin_p = fdir / "prog.bin"
            cost_s = (fdir / "cost.txt").read_text(encoding="utf-8").strip()
            sol_p = fdir / "Solution.lean"

            meta = emit_tlvs_via_check_spec(wrela, root, spec_p, tmp)
            assert meta["kind"] == kind, f"{name}: expected kind {kind}, got {meta['kind']}"

            proc, elapsed_ms = run_cmd(
                [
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
                    str(root),
                    "--json",
                ],
                cwd=root,
                expect_ok=True,
            )
            assert "authored_certified" not in proc.stdout, "must never claim authored_certified"
            res = json.loads(proc.stdout)
            verdict = res["verdict"]
            assert verdict["accepted"] is True, f"{name}: verdict not accepted: {res}"
            assert verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6, (
                f"{name}: expected 6/6 kernels, got {verdict}"
            )
            assert verdict["sandboxed"] is True, f"{name}: must be sandboxed"
            assert res["spec_version"] == "canonical"
            assert res["source_authority"] == "canonical_only"
            assert res["checker_version"] == 1
            assert res["tlv_version"] == 1
            assert res["behavior_id"] == meta["behavior_id"]
            assert res["deploy_id"] == meta["deploy_id"]

            # Confirm receipt landed in .cas/receipts/<receipt_id>.json with canonical metadata
            receipt_id = res["receipt_id"]
            rec_path = cas_dir / "receipts" / f"{receipt_id}.json"
            assert rec_path.is_file(), f"{name}: receipt missing in CAS at {rec_path}"
            rec_doc = json.loads(rec_path.read_text(encoding="utf-8"))
            rec_body = rec_doc["canonical_body"]
            assert rec_body["source_authority"] == "canonical_only", f"{name}: bad CAS receipt source_authority: {rec_body}"
            assert rec_body["checker_version"] == 1, f"{name}: bad CAS receipt checker_version: {rec_body}"
            assert rec_body["kernels_ok"] == 6 and rec_body["kernels_total"] == 6, f"{name}: bad CAS receipt quorum: {rec_body}"
            admitted.append(
                {
                    "fixture": name,
                    "kind": kind,
                    "receipt_id": receipt_id,
                    "behavior_id": res["behavior_id"],
                    "deploy_id": res["deploy_id"],
                    "kernels_ok": verdict["kernels_ok"],
                    "kernels_total": verdict["kernels_total"],
                    "sandboxed": verdict["sandboxed"],
                    "wall_time_ms": res["wall_time_ms"],
                    "cli_elapsed_ms": elapsed_ms,
                }
            )
            print(
                f"  PASS  {name} ({kind}): 6/6 sandboxed kernels, "
                f"receipt={receipt_id[:16]}..., wall={res['wall_time_ms']}ms"
            )

        # ------------------------------------------------------------------
        # Part 2: Formatting/comment invariance + logical vs deploy-only edit
        # ------------------------------------------------------------------
        print("=== Part 2: Invariance & Sensitivity Checks ===")
        counter_src = (root / "cas_seed/canonical/counter/spec.wrela").read_text(
            encoding="utf-8"
        )
        base_meta = emit_tlvs_via_check_spec(
            wrela, root, root / "cas_seed/canonical/counter/spec.wrela", tmp
        )

        # Check 6: Formatting & `#` / `//` comment invariance
        commented_p = tmp / "counter_commented.wrela"
        commented_src = (
            "# leading hash comment\n"
            "// leading slash comment\n"
            + counter_src.replace("  ", "    ").replace(
                "{\n", "{\n  # inline hash\n  // inline slash\n"
            )
            + "\n# trailing hash\n// trailing slash\n"
        )
        commented_p.write_text(commented_src, encoding="utf-8")
        comm_meta = emit_tlvs_via_check_spec(wrela, root, commented_p, tmp)
        assert comm_meta["behavior_id"] == base_meta["behavior_id"], "comment changed BehaviorId"
        assert comm_meta["deploy_id"] == base_meta["deploy_id"], "comment changed DeployId"
        print("  PASS  [neg-6] formatting + #/// comment invariance -> identical BehaviorId & DeployId")

        # Check 7a: Deploy-only edit -> BehaviorId UNCHANGED, DeployId CHANGED
        dep_only_p = tmp / "counter_deploy_only.wrela"
        dep_only_src = counter_src.replace("max_mem_bytes <= 4096;", "max_mem_bytes <= 8192;")
        assert dep_only_src != counter_src, "deploy-only mutation failed to change source"
        dep_only_p.write_text(dep_only_src, encoding="utf-8")
        dep_only_meta = emit_tlvs_via_check_spec(wrela, root, dep_only_p, tmp)
        assert dep_only_meta["behavior_id"] == base_meta["behavior_id"], (
            "deploy-only edit must keep BehaviorId unchanged"
        )
        assert dep_only_meta["deploy_id"] != base_meta["deploy_id"], (
            "deploy-only edit must change DeployId"
        )
        print("  PASS  [neg-7a] deploy-only edit -> BehaviorId UNCHANGED, DeployId CHANGED")

        # Check 7b: Logical edit -> changes BOTH BehaviorId AND DeployId
        logic_p = tmp / "counter_logic_edit.wrela"
        logic_p.write_text(
            counter_src.replace("delta <= 1000", "delta <= 999"),
            encoding="utf-8",
        )
        logic_meta = emit_tlvs_via_check_spec(wrela, root, logic_p, tmp)
        assert logic_meta["behavior_id"] != base_meta["behavior_id"], (
            "logical edit must change BehaviorId"
        )
        assert logic_meta["deploy_id"] != base_meta["deploy_id"], (
            "logical edit must change DeployId"
        )
        print("  PASS  [neg-7b] logical edit -> BOTH BehaviorId & DeployId CHANGED")

        # ------------------------------------------------------------------
        # Part 3: Live Adversarial Rejections against the REAL 6-kernel gate
        # ------------------------------------------------------------------
        print("=== Part 3: Live Adversarial Gate Rejections ===")
        neg_cas = tmp / "neg_cas"
        min_dir = root / "cas_seed/canonical/min_u64"
        min_spec = min_dir / "spec.wrela"
        min_bin = min_dir / "prog.bin"
        min_cost = (min_dir / "cost.txt").read_text(encoding="utf-8").strip()
        min_sol = min_dir / "Solution.lean"

        # Emit clean Challenge.lean + TLVs for min_u64 and counter using `wrela emit-challenge`
        min_meta = emit_tlvs_via_check_spec(wrela, root, min_spec, tmp)
        min_ch = tmp / "min_Challenge.lean"
        min_beh_tlv = tmp / "min_beh.tlv"
        min_dep_tlv = tmp / "min_dep.tlv"
        proc_min_ch, _ = run_cmd(
            [
                str(wrela),
                "emit-challenge",
                "--spec",
                str(min_spec),
                "--bin",
                str(min_bin),
                "--cost",
                min_cost,
                "--out",
                str(min_ch),
                "--behavior-tlv-out",
                str(min_beh_tlv),
                "--deploy-tlv-out",
                str(min_dep_tlv),
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
            expect_ok=True,
        )
        min_ch_json = json.loads(proc_min_ch.stdout)

        cnt_dir = root / "cas_seed/canonical/counter"
        cnt_spec = cnt_dir / "spec.wrela"
        cnt_bin = cnt_dir / "prog.bin"
        cnt_cost = (cnt_dir / "cost.txt").read_text(encoding="utf-8").strip()
        cnt_sol = cnt_dir / "Solution.lean"
        cnt_meta = emit_tlvs_via_check_spec(wrela, root, cnt_spec, tmp)
        cnt_ch = tmp / "cnt_Challenge.lean"
        cnt_beh_tlv = tmp / "cnt_beh.tlv"
        cnt_dep_tlv = tmp / "cnt_dep.tlv"
        proc_cnt_ch, _ = run_cmd(
            [
                str(wrela),
                "emit-challenge",
                "--spec",
                str(cnt_spec),
                "--bin",
                str(cnt_bin),
                "--cost",
                cnt_cost,
                "--out",
                str(cnt_ch),
                "--behavior-tlv-out",
                str(cnt_beh_tlv),
                "--deploy-tlv-out",
                str(cnt_dep_tlv),
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
            expect_ok=True,
        )
        cnt_ch_json = json.loads(proc_cnt_ch.stdout)

        def call_admit_expect_reject(
            label,
            spec,
            beh_tlv,
            dep_tlv,
            behavior_id,
            deploy_id,
            min_n,
            rep_n,
            bin_path,
            cost_str,
            ch_lean,
            sol_lean,
            expected_substrings,
            extra_args=None,
        ):
            cmd = [
                str(wrela_admit),
                "admit",
                "--root",
                str(root),
                "--spec",
                str(spec),
                "--behavior-tlv",
                str(beh_tlv),
                "--deploy-tlv",
                str(dep_tlv),
                "--behavior-id",
                behavior_id,
                "--deploy-id",
                deploy_id,
                "--min-n",
                str(min_n),
                "--rep-n",
                str(rep_n),
                "--bin",
                str(bin_path),
                "--cost",
                cost_str,
                "--challenge-lean",
                str(ch_lean),
                "--solution-lean",
                str(sol_lean),
                "--cas",
                str(neg_cas),
                "--json",
            ]
            if extra_args:
                cmd.extend(extra_args)
            proc, ms = run_cmd(
                cmd,
                cwd=root,
                expect_ok=False,
            )
            combined = f"{proc.stdout}\n{proc.stderr}".strip()
            assert "missing required option" not in combined, (
                f"FAIL [{label}]: rejected for missing CLI flag instead of real gate:\n{combined}"
            )
            assert any(s in combined for s in expected_substrings), (
                f"FAIL [{label}]: expected one of {expected_substrings} in error, got:\n{combined}"
            )
            msg = combined.splitlines()[0] if combined else "(empty)"
            print(f"  PASS  [{label}] REJECTED ({ms}ms): {msg[:120]}")
            return msg

        neg_results = {}

        # Neg 1: Mismatched source vs behavior TLV
        neg_results["neg1_mismatched_behavior_tlv"] = call_admit_expect_reject(
            "neg-1 mismatched behavior TLV",
            min_spec,
            cnt_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            min_bin,
            min_cost,
            min_ch,
            min_sol,
            ["round-trip token mismatch"],
        )

        # Neg 2: Mismatched deploy TLV (dropped extra constraint `constraint audit_tier = "canonical";`)
        cnt_drop_spec = tmp / "cnt_drop_constraint.wrela"
        cnt_drop_src = counter_src.replace('  constraint audit_tier = "canonical";\n', "")
        assert cnt_drop_src != counter_src, "constraint drop mutation failed to change source"
        cnt_drop_spec.write_text(cnt_drop_src, encoding="utf-8")
        cnt_drop_ch = tmp / "cnt_drop_ch.lean"
        cnt_drop_beh = tmp / "cnt_drop_beh.tlv"
        cnt_drop_dep = tmp / "cnt_drop_dep.tlv"
        run_cmd(
            [
                str(wrela),
                "emit-challenge",
                "--spec",
                str(cnt_drop_spec),
                "--bin",
                str(cnt_bin),
                "--cost",
                cnt_cost,
                "--out",
                str(cnt_drop_ch),
                "--behavior-tlv-out",
                str(cnt_drop_beh),
                "--deploy-tlv-out",
                str(cnt_drop_dep),
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
            expect_ok=True,
        )
        neg_results["neg2_dropped_deploy_constraint"] = call_admit_expect_reject(
            "neg-2 dropped deploy constraint TLV",
            cnt_spec,
            cnt_beh_tlv,
            cnt_drop_dep,
            cnt_meta["behavior_id"],
            cnt_meta["deploy_id"],
            cnt_ch_json["min_n"],
            cnt_ch_json["max_n"],
            cnt_bin,
            cnt_cost,
            cnt_ch,
            cnt_sol,
            ["round-trip token mismatch"],
        )

        # Neg 3a/3b: Wrong checker_version (0, 2) and wrong tlv_version (3)
        raw_beh = min_beh_tlv.read_bytes()
        for bad_cv in (0, 2):
            p = tmp / f"min_beh_cv{bad_cv}.tlv"
            p.write_bytes(patch_u64(raw_beh, 16, bad_cv))
            neg_results[f"neg3_checker_v{bad_cv}"] = call_admit_expect_reject(
                f"neg-3 checker_version={bad_cv}",
                min_spec,
                p,
                min_dep_tlv,
                min_meta["behavior_id"],
                min_meta["deploy_id"],
                min_ch_json["min_n"],
                min_ch_json["max_n"],
                min_bin,
                min_cost,
                min_ch,
                min_sol,
                ["checker_version"],
            )
        p_tlv3 = tmp / "min_beh_tlv3.tlv"
        p_tlv3.write_bytes(patch_u64(raw_beh, 8, 3))
        neg_results["neg3_bad_tlv_version"] = call_admit_expect_reject(
            "neg-3 tlv_version=3 (zero fallback)",
            min_spec,
            p_tlv3,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            min_bin,
            min_cost,
            min_ch,
            min_sol,
            ["tlv_version", "version"],
        )

        # Neg 4: Mismatched RV64 binary bytes vs candidateWords (valid RV64 NOP replacing word 0!)
        bad_bin = tmp / "min_bad.bin"
        raw_bin = bytearray(min_bin.read_bytes())
        raw_bin[0:4] = struct.pack("<I", 0x00000013)  # valid RV64 ADDI x0, x0, 0 (NOP)
        assert bytes(raw_bin) != min_bin.read_bytes()
        bad_bin.write_bytes(bytes(raw_bin))
        neg_results["neg4_mismatched_rv64_bytes"] = call_admit_expect_reject(
            "neg-4 mismatched RV64 binary bytes vs candidateWords",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            bad_bin,
            min_cost,
            min_ch,
            min_sol,
            ["candidate_words_exact", "candidateWords"],
        )

        # Neg 5a: Substituted Challenge.lean weakening `canonicalBehavior` predicate (`<=` -> `>=`)
        # Passes source preflight + roundtrip, caught inside Tier 0A Lean kernel export verifier!
        min_ch_text = min_ch.read_text(encoding="utf-8")
        weak_pred_ch = tmp / "min_weak_pred_Challenge.lean"
        weak_pred_text = min_ch_text.replace("CanonBinOp.le", "CanonBinOp.ge", 1)
        assert weak_pred_text != min_ch_text
        weak_pred_ch.write_text(weak_pred_text, encoding="utf-8")
        weak_pred_sol = tmp / "min_weak_pred_Solution.lean"
        weak_pred_sol.write_text(
            min_sol.read_text(encoding="utf-8").replace("CanonBinOp.le", "CanonBinOp.ge", 1),
            encoding="utf-8",
        )
        neg_results["neg5a_weakened_challenge_predicate"] = call_admit_expect_reject(
            "neg-5a substituted Challenge.lean (weakened canonicalBehavior)",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            min_bin,
            min_cost,
            weak_pred_ch,
            weak_pred_sol,
            ["canonicalBehavior", "does not match verified CanonBehavior"],
        )

        # Neg 5b: Substituted Challenge.lean dropping `WithinBudgetRv64`
        drop_budget_ch = tmp / "min_drop_budget_Challenge.lean"
        drop_budget_ch.write_text(
            "\n".join(
                l
                for l in min_ch_text.splitlines()
                if "candidate_budget_ok" not in l and "WithinBudgetRv64" not in l
            )
            + "\n",
            encoding="utf-8",
        )
        neg_results["neg5b_dropped_within_budget"] = call_admit_expect_reject(
            "neg-5b substituted Challenge.lean (dropped WithinBudgetRv64)",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            min_bin,
            min_cost,
            drop_budget_ch,
            min_sol,
            ["WithinBudgetRv64", "candidate_budget_ok", "declaration count"],
        )

        # Neg 5c: Substituted Challenge.lean replacing `candidate_total_correct` body type with `True`
        triv_ch = tmp / "min_triv_Challenge.lean"
        triv_text = min_ch_text.replace(
            "WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound",
            "True",
        )
        assert triv_text != min_ch_text
        triv_ch.write_text(triv_text, encoding="utf-8")
        neg_results["neg5c_trivial_total_correct"] = call_admit_expect_reject(
            "neg-5c substituted Challenge.lean (TotalCorrectRv64 -> True)",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            min_bin,
            min_cost,
            triv_ch,
            min_sol,
            ["TotalCorrectRv64", "candidate_total_correct"],
        )

        # Neg 5d: Substituted Challenge.lean replacing `WithinBudgetRv64` body type with `True`
        triv_bud_ch = tmp / "min_triv_budget_Challenge.lean"
        triv_bud_text = min_ch_text.replace(
            f"WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound {min_ch_json['min_n']} {min_ch_json['max_n']}",
            "True",
        )
        assert triv_bud_text != min_ch_text
        triv_bud_ch.write_text(triv_bud_text, encoding="utf-8")
        neg_results["neg5d_trivial_within_budget"] = call_admit_expect_reject(
            "neg-5d substituted Challenge.lean (WithinBudgetRv64 -> True)",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            min_bin,
            min_cost,
            triv_bud_ch,
            min_sol,
            ["WithinBudgetRv64", "candidate_budget_ok"],
        )

        # Neg 6: Live over-budget `--min-n 0 --rep-n 0` exploit (`1000,4,0,6,0,2,0,0`) on `counter`
        # Previously bypassed `WithinBudgetRv64` and passed 6/6; MUST now fail closed in Tier 0A!
        overbudget_cost = "1000,4,0,6,0,2,0,0"
        cnt_ch_text = cnt_ch.read_text(encoding="utf-8")
        cnt_sol_text = cnt_sol.read_text(encoding="utf-8")
        exploit_ch = tmp / "cnt_exploit_0_0_Challenge.lean"
        exploit_sol = tmp / "cnt_exploit_0_0_Solution.lean"
        exploit_ch.write_text(
            cnt_ch_text.replace(
                "alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }",
                "alu := { linNum := 1000, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }",
            ).replace(
                "candidateCostBound 2 2",
                "candidateCostBound 0 0",
            ),
            encoding="utf-8",
        )
        exploit_sol.write_text(
            cnt_sol_text.replace(
                "alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }",
                "alu := { linNum := 1000, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }",
            ).replace(
                "candidateCostBound 2 2",
                "candidateCostBound 0 0",
            ),
            encoding="utf-8",
        )
        neg_results["neg6a_overbudget_min_n_0_rep_n_0_exploit"] = call_admit_expect_reject(
            "neg-6a over-budget --min-n 0 --rep-n 0 exploit on counter",
            cnt_spec,
            cnt_beh_tlv,
            cnt_dep_tlv,
            cnt_meta["behavior_id"],
            cnt_meta["deploy_id"],
            0,
            0,
            cnt_bin,
            overbudget_cost,
            exploit_ch,
            exploit_sol,
            ["does not cover required behavior size range (2..=2)"],
        )

        # Neg 6b: Narrowed `--min-n 0 --rep-n 0` on `min_u64` (req=1..=1)
        min_ch_0_0 = tmp / "min_0_0_Challenge.lean"
        min_ch_0_0.write_text(
            min_ch_text.replace("candidateCostBound 1 1", "candidateCostBound 0 0"),
            encoding="utf-8",
        )
        neg_results["neg6b_narrowed_min_n_0_pure"] = call_admit_expect_reject(
            "neg-6b narrowed --min-n 0 --rep-n 0 on min_u64",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            0,
            0,
            min_bin,
            min_cost,
            min_ch_0_0,
            min_sol,
            ["does not cover required behavior size range (1..=1)"],
        )

        # Neg 7a/7b: Binary containing Zkr `seed` instruction (`0x01501073` = `csrrw x0, seed, x0`)
        # against `min_u64` (`target rv64im`) MUST fail closed both with and without `--allow-zkr`!
        zkr_bin = tmp / "zkr_seed.bin"
        zkr_bin.write_bytes(struct.pack("<II", 0x01501073, 0x00008067))
        neg_results["neg7a_allow_zkr_on_rv64im"] = call_admit_expect_reject(
            "neg-7a --allow-zkr with 0x01501073 on rv64im target",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            zkr_bin,
            min_cost,
            min_ch,
            min_sol,
            [
                "--allow-zkr is forbidden because deploy target 'rv64im' does not authorize Zkr",
                "rv64ima_zkr",
            ],
            extra_args=["--allow-zkr"],
        )
        neg_results["neg7b_zkr_seed_without_flag_on_rv64im"] = call_admit_expect_reject(
            "neg-7b 0x01501073 without --allow-zkr on rv64im target",
            min_spec,
            min_beh_tlv,
            min_dep_tlv,
            min_meta["behavior_id"],
            min_meta["deploy_id"],
            min_ch_json["min_n"],
            min_ch_json["max_n"],
            zkr_bin,
            min_cost,
            min_ch,
            min_sol,
            ["seed", "Zkr", "zkr", "forbidden", "SYSTEM"],
        )

        # Neg 8: Adversarial `HAppend.mk (fun _ _ => [])` constraint-dropping exploit!
        # Builds a counter spec with unsatisfiable `constraint max_code_words = "1";` (18-word binary),
        # then replaces `extraConstraints` in BOTH Challenge.lean and Solution.lean with
        # `@HAppend.hAppend _ _ _ (HAppend.mk (fun _ _ => [])) [("max_code_words", "1")] []` so Lean
        # reduces `extraConstraints` to `[]` while a vulnerable HAppend decoder would see `[("max_code_words", "1")]`.
        # Tier 0A `spec_bind.rs` MUST reject `HAppend.hAppend` fail-closed with 0 CAS leaks!
        cnt_happend_spec = tmp / "cnt_max1.wrela"
        cnt_happend_src = counter_src.replace(
            'constraint audit_tier = "canonical";',
            'constraint max_code_words = "1";',
        )
        assert cnt_happend_src != counter_src, "failed to create max_code_words=1 counter spec"
        cnt_happend_spec.write_text(cnt_happend_src, encoding="utf-8")
        cnt_happend_meta = emit_tlvs_via_check_spec(wrela, root, cnt_happend_spec, tmp)
        cnt_happend_ch = tmp / "cnt_happend_Challenge.lean"
        cnt_happend_beh = tmp / "cnt_happend_beh.tlv"
        cnt_happend_dep = tmp / "cnt_happend_dep.tlv"
        proc_hap_ch, _ = run_cmd(
            [
                str(wrela),
                "emit-challenge",
                "--spec",
                str(cnt_happend_spec),
                "--bin",
                str(cnt_bin),
                "--cost",
                cnt_cost,
                "--out",
                str(cnt_happend_ch),
                "--behavior-tlv-out",
                str(cnt_happend_beh),
                "--deploy-tlv-out",
                str(cnt_happend_dep),
                "--root",
                str(root),
                "--json",
            ],
            cwd=root,
            expect_ok=True,
        )
        cnt_hap_ch_json = json.loads(proc_hap_ch.stdout)
        happend_exploit_expr = (
            '@HAppend.hAppend (List (String × String)) (List (String × String)) '
            '(List (String × String)) (HAppend.mk (fun _ _ => [])) '
            '[("max_code_words", "1")] []'
        )
        orig_ec = 'extraConstraints := [("max_code_words", "1")]'
        hap_ch_text = cnt_happend_ch.read_text(encoding="utf-8")
        assert orig_ec in hap_ch_text, "expected max_code_words extraConstraints in Challenge.lean"
        cnt_happend_ch.write_text(
            hap_ch_text.replace(orig_ec, f"extraConstraints := {happend_exploit_expr}", 1),
            encoding="utf-8",
        )
        hap_sol_text = cnt_sol_text.replace(
            'extraConstraints := [("audit_tier", "canonical")]',
            f"extraConstraints := {happend_exploit_expr}",
            1,
        ).replace(
            "  · intro kv hkv\n    simp [canonicalDeploy] at hkv\n    subst hkv\n    trivial",
            "  · intro kv hkv\n    simp [canonicalDeploy, HAppend.hAppend] at hkv",
            1,
        )
        cnt_happend_sol = tmp / "cnt_happend_Solution.lean"
        cnt_happend_sol.write_text(hap_sol_text, encoding="utf-8")
        neg_results["neg8_happend_mk_constraint_drop_exploit"] = call_admit_expect_reject(
            "neg-8 HAppend.mk constraint-dropping exploit",
            cnt_happend_spec,
            cnt_happend_beh,
            cnt_happend_dep,
            cnt_happend_meta["behavior_id"],
            cnt_happend_meta["deploy_id"],
            cnt_hap_ch_json["min_n"],
            cnt_hap_ch_json["max_n"],
            cnt_bin,
            cnt_cost,
            cnt_happend_ch,
            cnt_happend_sol,
            ["HAppend.hAppend", "expected List"],
        )

        # Confirm zero objects entered neg_cas
        if neg_cas.exists():
            objs = list(neg_cas.rglob("*"))
            files = [p for p in objs if p.is_file()]
            assert not files, f"FAIL: rejected admissions wrote files into neg_cas: {files}"
        print("  PASS  [neg-cas] ZERO files written to CAS across all rejections")

        summary = {
            "admitted": admitted,
            "invariance_passed": True,
            "negative_rejections": neg_results,
        }
        if args.json_out:
            Path(args.json_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(
            f"OK  Canonical live 6-kernel verification complete "
            f"({len(admitted)}/3 admitted 6/6, {len(neg_results)} negative gates rejected, 0 CAS leaks)"
        )
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
