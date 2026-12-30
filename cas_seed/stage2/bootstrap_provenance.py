#!/usr/bin/env python3
"""AU-T3 Explicit Bootstrap Provenance & Reproducible Dual Clean-Store Harness.

Enumerates Wrela's initial trusted basis and acyclic Stage-2 checker build sequence,
rebuilds and 6-kernel-admits the real RV64IM `K1.bin` checker TWICE from two completely
independent empty temporary `.cas/` stores (zero unverified fallback), binds the admitted
checker `AdmissionReceipt` to a live consuming Wasm application (`smoke_add_u64.wasm`)
`AdmissionReceipt`, reports the full Wasm-via-RV64 trusted cone honestly, and executes
all 5 mandatory negative rejections plus adversarial hardening checks.

Usage:
  python3 cas_seed/stage2/bootstrap_provenance.py --run-twice --write-chain [--json]
  python3 cas_seed/stage2/bootstrap_provenance.py --run-twice --verify [--json]
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import hmac
import json
import os
import platform
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
DEFAULT_CHAIN_PATH = SCRIPT_DIR / "bootstrap_chain.json"

# Domain tags mirrored byte-for-byte with `tcb/wrela-admit/src/{bootstrap,kernel_id,comparator/mod}.rs`
BOOTSTRAP_CHAIN_DOMAIN = "wrela.bootstrap.chain_root"
GRAMMAR_EPOCH_DOMAIN = "wrela.bootstrap.grammar_epoch"
DEPLOY_TOKENS_DOMAIN = "wrela.bootstrap.deploy_tokens"
TARGET_CONE_DOMAIN = "wrela.target_cone"
OLEAN_KEY_DOMAIN = "wrela.olean_manifest_key"
OLEAN_HMAC_DOMAIN = b"wrela.tcb.olean_manifest.hmac"

CANON_TLV_VERSION = 1
CANON_CHECKER_VERSION = 1
MIN_PARANOID_KERNELS = 6
U64_MAX = (1 << 64) - 1
ZERO_HEX = "0" * 64

STEP_KIND_CODE = {
    "InitialTrustedBasis": 1,
    "GrammarEpoch": 2,
    "HelperProoflib": 3,
    "VmAndSemantics": 4,
    "CheckerBinary": 5,
    "SourceEvidenceConsumer": 6,
}
REQUIRED_CHECKER_ANCESTOR_KINDS = (
    "InitialTrustedBasis",
    "GrammarEpoch",
    "HelperProoflib",
    "VmAndSemantics",
)


class BootstrapValidationError(Exception):
    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _flip_first_byte(hex_digest: str) -> str:
    raw = bytearray(bytes.fromhex(hex_digest))
    raw[0] ^= 0x01
    return raw.hex()


class WrelaHasher:
    """Byte-for-byte mirror of `tcb/wrela-admit/src/sha256.rs::Hasher`."""

    def __init__(self) -> None:
        self._h = hashlib.sha256()

    def update(self, data: bytes) -> None:
        self._h.update(data)

    def update_domain(self, tag: str) -> None:
        tb = tag.encode("utf-8")
        self._h.update(b"\x00")
        self._h.update(struct.pack(">Q", len(tb)))
        self._h.update(tb)

    def update_len_prefixed(self, data: bytes) -> None:
        self._h.update(b"\x01")
        self._h.update(struct.pack(">Q", len(data)))
        self._h.update(data)

    def hexdigest(self) -> str:
        return self._h.hexdigest()


def domain_digest(domain: str, parts: Sequence[bytes]) -> str:
    h = WrelaHasher()
    h.update_domain(domain)
    for p in parts:
        h.update_len_prefixed(p)
    return h.hexdigest()


def empty_target_cone_id() -> str:
    h = WrelaHasher()
    h.update_domain(TARGET_CONE_DOMAIN)
    h.update(struct.pack("<Q", 0))
    return h.hexdigest()


def compute_grammar_epoch_digest(
    repo_root: Path,
    *,
    tlv_version: int = CANON_TLV_VERSION,
    checker_version: int = CANON_CHECKER_VERSION,
) -> str:
    grammar_bytes = (repo_root / "wrela/GRAMMAR.md").read_bytes()
    defaults_bytes = (repo_root / "wrela/defaults.wrela").read_bytes()
    return domain_digest(
        GRAMMAR_EPOCH_DOMAIN,
        [
            struct.pack("<Q", tlv_version),
            struct.pack("<Q", checker_version),
            grammar_bytes,
            defaults_bytes,
        ],
    )


def compute_deploy_tokens_digest(
    *,
    checker_version: int,
    target: str,
    source_sha256: str,
    behavior_id: str,
    deploy_id: str,
) -> str:
    """Unified binary domain-separated deploy token digest mirrored byte-for-byte in Rust tests."""
    return domain_digest(
        DEPLOY_TOKENS_DOMAIN,
        [
            struct.pack("<Q", checker_version),
            target.encode("utf-8"),
            bytes.fromhex(source_sha256),
            bytes.fromhex(behavior_id),
            bytes.fromhex(deploy_id),
        ],
    )


def validate_target_module_name_py(mod_name: str) -> bool:
    """Exact mirror of `tcb/wrela-admit/src/kernel_id.rs::validate_target_module_name`."""
    if (
        not isinstance(mod_name, str)
        or not mod_name.startswith("WrelaTargets.")
        or len(mod_name) == len("WrelaTargets.")
    ):
        return False
    for seg in mod_name.split("."):
        if not seg or not (seg[0].isascii() and seg[0].isalpha()):
            return False
        if not all(c.isascii() and (c.isalnum() or c == "_") for c in seg):
            return False
    return True


def _receipt_body_digest_py(body: Dict[str, Any]) -> str:
    """Canonical SHA-256 digest matching `tcb/wrela-admit/src/cas/records.rs::ReceiptBody::receipt_id`."""
    norm = copy.deepcopy(body)
    if isinstance(norm.get("kernel_names"), list):
        norm["kernel_names"] = sorted(norm["kernel_names"])
    if isinstance(norm.get("target_modules"), list):
        norm["target_modules"] = sorted(set(norm["target_modules"]))
    if isinstance(norm.get("prooflib_deps"), list):
        norm["prooflib_deps"] = sorted(set(norm["prooflib_deps"]))
    raw = json.dumps(norm, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return _sha256_bytes(raw)


def _run_timed(
    cmd: Sequence[str],
    cwd: Path,
    *,
    env: Optional[Dict[str, str]] = None,
    expect_rc: Optional[int] = 0,
    timeout: float = 900.0,
) -> Tuple[subprocess.CompletedProcess[str], float, Optional[float]]:
    t0 = time.monotonic()
    has_time = Path("/usr/bin/time").is_file()
    wrapped = ["/usr/bin/time", "-v", *cmd] if has_time else list(cmd)
    p = subprocess.run(
        wrapped,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    dt = round(time.monotonic() - t0, 3)
    rss_mib: Optional[float] = None
    if has_time:
        m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", p.stderr)
        if m:
            rss_mib = round(int(m.group(1)) / 1024.0, 2)
    if expect_rc is not None and p.returncode != expect_rc:
        raise RuntimeError(
            f"command failed (expected rc={expect_rc}, got {p.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{p.stdout[-1500:]}\nSTDERR:\n{p.stderr[-1500:]}"
        )
    return p, dt, rss_mib


def _resolve_bins(repo_root: Path, bin_dir: Optional[Path]) -> Tuple[Path, Path]:
    candidates = [bin_dir] if bin_dir else [repo_root / "target/release", repo_root / "target/debug"]
    for cand in candidates:
        if cand is None:
            continue
        admit = cand / "wrela-admit"
        wrela = cand / "wrela"
        if admit.is_file() and wrela.is_file():
            return admit, wrela
    raise RuntimeError(
        "could not locate built `wrela-admit` and `wrela` binaries in target/release or target/debug"
    )


def _resolve_tcb_olean_cache_dir(repo_root: Path) -> Path:
    env_dir = os.environ.get("WRELA_TCB_OLEAN_CACHE_DIR", "").strip()
    if env_dir:
        return Path(env_dir)
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    if xdg:
        return Path(xdg) / "wrela" / "tcb_olean_cache"
    home = os.environ.get("HOME", "").strip()
    if home:
        return Path(home) / ".cache" / "wrela" / "tcb_olean_cache"
    return repo_root.resolve() / ".wrela-runtime" / "tcb_olean_cache"


def _olean_slug(target_modules: Sequence[str]) -> str:
    if not target_modules:
        return "core"
    uniq = sorted(set(target_modules))
    joined = "\n".join(uniq).encode("utf-8")
    return f"target_cone_{_sha256_bytes(joined)[:24]}"


def _manifest_filename(repo_root: Path, core_kid: str, target_cone: str, slug: str) -> str:
    rh = _sha256_bytes(str(repo_root.resolve()).encode("utf-8"))[:24]
    h = WrelaHasher()
    h.update_domain(OLEAN_KEY_DOMAIN)
    h.update(f"{core_kid}:{target_cone}".encode("utf-8"))
    kh = h.hexdigest()[:24]
    return f"olean_manifest_{rh}_{kh}_{slug}.json"


def _build_manifest_mac_input(
    canon_repo: str,
    core_kid: str,
    cone: str,
    slug: str,
    lean_h: Dict[str, str],
    olean_h: Dict[str, str],
    sidecar_h: Dict[str, str],
) -> bytes:
    out = bytearray()

    def push_lp(b: bytes) -> None:
        out.extend(struct.pack("<Q", len(b)))
        out.extend(b)

    for s in (
        OLEAN_HMAC_DOMAIN,
        canon_repo.encode("utf-8"),
        core_kid.encode("utf-8"),
        cone.encode("utf-8"),
        slug.encode("utf-8"),
    ):
        push_lp(s)
    for mp in (lean_h, olean_h, sidecar_h):
        out.extend(struct.pack("<Q", len(mp)))
        for k in sorted(mp.keys()):
            push_lp(k.encode("utf-8"))
            push_lp(bytes.fromhex(mp[k]))
    return bytes(out)


def verify_live_olean_manifest(
    repo_root: Path,
    core_kid: str,
    target_cone: str,
    target_modules: Sequence[str],
) -> Dict[str, Any]:
    """Locate and cryptographically verify the live HMAC-SHA256 authenticated .olean manifest."""
    cache_dir = _resolve_tcb_olean_cache_dir(repo_root)
    slug = _olean_slug(target_modules)
    mf_path = cache_dir / "manifests" / _manifest_filename(repo_root, core_kid, target_cone, slug)
    if not mf_path.is_file():
        raise BootstrapValidationError(
            "UnauthenticatedTargetCache",
            f"missing authenticated .olean manifest for slug={slug} cone={target_cone}",
        )
    raw = mf_path.read_bytes()
    doc = json.loads(raw.decode("utf-8"))
    if doc.get("schema_version") != 1:
        raise BootstrapValidationError("UnauthenticatedTargetCache", "invalid manifest schema_version")
    if doc.get("core_kernel_id") != core_kid or doc.get("target_cone_id") != target_cone:
        raise BootstrapValidationError("UnauthenticatedTargetCache", "manifest identity mismatch")
    if doc.get("target") != slug:
        raise BootstrapValidationError("UnauthenticatedTargetCache", "manifest target slug mismatch")
    key_path = cache_dir / "hmac_key.bin"
    if not key_path.is_file():
        raise BootstrapValidationError("UnauthenticatedTargetCache", "missing TCB hmac_key.bin")
    key = key_path.read_bytes()
    mac_in = _build_manifest_mac_input(
        doc["repo_root"],
        doc["core_kernel_id"],
        doc["target_cone_id"],
        doc["target"],
        doc["lean_hashes"],
        doc["olean_hashes"],
        doc["sidecar_hashes"],
    )
    expected_mac = hmac.new(key, mac_in, hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected_mac, doc.get("hmac_sha256", "")):
        raise BootstrapValidationError("UnauthenticatedTargetCache", "HMAC-SHA256 verification failed")

    content_payload = json.dumps(
        {
            "core_kernel_id": doc["core_kernel_id"],
            "target_cone_id": doc["target_cone_id"],
            "target": doc["target"],
            "lean_hashes": doc["lean_hashes"],
            "olean_hashes": doc["olean_hashes"],
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return {
        "slug": slug,
        "target_cone_id": target_cone,
        "lean_file_count": len(doc["lean_hashes"]),
        "olean_file_count": len(doc["olean_hashes"]),
        "sidecar_file_count": len(doc["sidecar_hashes"]),
        "hmac_verified": True,
        "manifest_content_digest": _sha256_bytes(content_payload),
        "live_manifest_file_sha256": _sha256_bytes(raw),
    }


def _cost_bound_valid(csv: str) -> bool:
    parts = csv.strip().split(",")
    if len(parts) != 20:
        return False
    try:
        vals = [int(x) for x in parts]
    except ValueError:
        return False
    if any(v < 0 or v > U64_MAX for v in vals):
        return False
    return all(vals[i] >= 1 for i in (1, 6, 11, 16))


def _check_cone_py(
    who: str,
    tc: str,
    mods: Any,
    mf: str,
    ctx: Dict[str, Any],
    empty_cone: str,
) -> List[str]:
    if not isinstance(mods, list) or len(set(mods)) != len(mods):
        raise BootstrapValidationError("InvalidBootstrap", f"{who}:duplicate_modules")
    ms = sorted(mods)
    if (tc == empty_cone) != (len(ms) == 0) or not all(validate_target_module_name_py(m) for m in ms):
        raise BootstrapValidationError("InvalidBootstrap", f"{who}:invalid_target_modules")
    auth_manifests: Dict[str, str] = ctx["authenticated_olean_manifests"]
    auth_cones: Dict[str, Sequence[str]] = ctx.get("authenticated_target_cones", {})
    if not mf or mf == ZERO_HEX or auth_manifests.get(tc) != mf:
        raise BootstrapValidationError("UnauthenticatedTargetCache", f"{who}:{tc}")
    if tc != empty_cone:
        auth_mods = auth_cones.get(tc)
        if auth_mods is None or len(auth_mods) != len(ms) or sorted(set(auth_mods)) != ms:
            raise BootstrapValidationError("UnauthenticatedTargetCache", f"{who}:{tc}")
    return ms


def _verify_receipt_py(
    expected_digest: str,
    ctx: Dict[str, Any],
    k0: str,
    cs: str,
    empty_cone: str,
) -> Dict[str, Any]:
    receipts: Dict[str, Dict[str, Any]] = ctx.get("authenticated_receipts", {})
    r = receipts.get(expected_digest)
    if not isinstance(r, dict) or not expected_digest or expected_digest == ZERO_HEX:
        raise BootstrapValidationError("InvalidBootstrap", f"{cs}:missing_receipt")
    body = r.get("canonical_body")
    if not isinstance(body, dict) or body.get("record_type") != "wrela.receipt":
        raise BootstrapValidationError("InvalidBootstrap", f"{cs}:malformed_receipt")
    if r.get("receipt_id") != expected_digest or _receipt_body_digest_py(body) != expected_digest:
        raise BootstrapValidationError("InvalidBootstrap", f"{cs}:receipt_digest_mismatch")
    tmods = body.get("target_modules", [])
    if (
        not isinstance(tmods, list)
        or not all(validate_target_module_name_py(m) for m in tmods)
        or (body.get("target_cone_id") == empty_cone) != (len(tmods) == 0)
    ):
        raise BootstrapValidationError("InvalidBootstrap", f"{cs}:receipt_target_cone_invalid")
    kernels_ok = int(body.get("kernels_ok", 0))
    kernels_total = int(body.get("kernels_total", -1))
    knames = body.get("kernel_names", [])
    if (
        body.get("sandboxed") is not True
        or kernels_ok < MIN_PARANOID_KERNELS
        or kernels_ok != kernels_total
        or not isinstance(knames, list)
        or len(set(knames)) != kernels_ok
        or not _cost_bound_valid(str(body.get("cost_bound_csv", "")))
        or int(body.get("artifact_len", 0)) <= 0
    ):
        raise BootstrapValidationError("InvalidBootstrap", f"{cs}:receipt_quorum_or_sandbox_invalid")
    if body.get("core_kernel_id") != k0:
        raise BootstrapValidationError("CoreKernelIdMismatch", cs)
    return body


def validate_bootstrap_chain_py(
    chain: Dict[str, Any],
    ctx: Dict[str, Any],
) -> Dict[str, Any]:
    """Fail-closed Python mirror of `tcb/wrela-admit/src/bootstrap.rs::validate_bootstrap_chain`."""
    nodes = chain.get("nodes", [])
    k0 = ctx["core_kernel_id"]
    g0 = ctx["grammar_epoch_digest"]
    empty_cone = empty_target_cone_id()
    if not k0 or k0 == ZERO_HEX or not g0 or g0 == ZERO_HEX or not nodes:
        raise BootstrapValidationError("InvalidBootstrap", "empty")

    by_id: Dict[str, Dict[str, Any]] = {}
    for n in nodes:
        sid = n.get("step_id", "")
        kind = n.get("kind", "")
        parents = n.get("parent_step_ids", [])
        art = n.get("artifact_sha256", "")
        cert = n.get("certified_by_receipt")
        tc = n.get("target_cone_id", "")
        tmods = n.get("target_modules", [])
        cb = n.get("cost_bound_csv", "")
        ex_w = int(n.get("executable_words", 0))
        ex_b = int(n.get("executable_bytes", 0))
        if (
            not sid
            or kind not in STEP_KIND_CODE
            or not art
            or art == ZERO_HEX
            or (cert is not None and (not isinstance(cert, str) or len(cert) != 64 or cert == ZERO_HEX))
            or not _cost_bound_valid(cb)
            or not isinstance(parents, list)
            or len(set(parents)) != len(parents)
            or (kind == "InitialTrustedBasis") != (len(parents) == 0)
            or ex_w < 0
            or ex_w > U64_MAX
            or ex_b < 0
            or ex_b > U64_MAX
            or (kind == "CheckerBinary" and (ex_w <= 0 or ex_w * 4 > U64_MAX or ex_b < ex_w * 4))
        ):
            raise BootstrapValidationError("InvalidBootstrap", f"invalid node {sid}")
        if n.get("core_kernel_id") != k0:
            raise BootstrapValidationError("CoreKernelIdMismatch", sid)
        if n.get("grammar_epoch_digest") != g0:
            raise BootstrapValidationError("GrammarEpochMismatch", sid)
        if sid in by_id:
            raise BootstrapValidationError("InvalidBootstrap", f"duplicate step {sid}")
        by_id[sid] = n
        _check_cone_py(sid, tc, tmods, n.get("olean_manifest_digest", ""), ctx, empty_cone)

    root = chain.get("root_step_id", "")
    if root not in by_id:
        raise BootstrapValidationError("MissingIntermediate", f"<root>->{root}")
    if by_id[root]["kind"] not in ("CheckerBinary", "SourceEvidenceConsumer"):
        raise BootstrapValidationError("InvalidBootstrap", root)

    done: set[str] = set()
    stk: List[str] = []
    order: List[str] = []

    def visit(nid: str) -> None:
        if nid in done:
            return
        if nid in stk:
            pos = stk.index(nid)
            has_chk = any(by_id[s]["kind"] == "CheckerBinary" for s in stk[pos:])
            if has_chk:
                raise BootstrapValidationError("CheckerSelfDependency", nid)
            raise BootstrapValidationError("CycleDetected", nid)
        stk.append(nid)
        for p in sorted(by_id[nid]["parent_step_ids"]):
            if p not in by_id:
                raise BootstrapValidationError("MissingIntermediate", f"{nid}->{p}")
            visit(p)
            if STEP_KIND_CODE[by_id[p]["kind"]] >= STEP_KIND_CODE[by_id[nid]["kind"]]:
                if by_id[nid]["kind"] == "CheckerBinary" and by_id[p]["kind"] == "SourceEvidenceConsumer":
                    raise BootstrapValidationError("CheckerSelfDependency", f"{nid}->{p}")
                raise BootstrapValidationError("InvalidBootstrap", f"{nid}->{p}")
        stk.pop()
        done.add(nid)
        order.append(nid)

    visit(root)
    if len(done) != len(by_id):
        raise BootstrapValidationError("InvalidBootstrap", "unreachable")

    ancs: Dict[str, set[str]] = {}
    cones: set[str] = set()
    mods: set[str] = set()
    rv64_boot = False

    h = WrelaHasher()
    h.update_domain(BOOTSTRAP_CHAIN_DOMAIN)
    h.update_len_prefixed(root.encode("utf-8"))
    h.update(b"\x02")
    h.update(struct.pack("<Q", len(order)))

    for nid in order:
        n = by_id[nid]
        ps = sorted(n["parent_step_ids"])
        ms = sorted(n.get("target_modules", []))
        a: set[str] = set(ps)
        for p in ps:
            a.update(ancs[p])
        if n["kind"] == "CheckerBinary":
            for req_kind in REQUIRED_CHECKER_ANCESTOR_KINDS:
                if not any(by_id[s]["kind"] == req_kind for s in a):
                    raise BootstrapValidationError("MissingIntermediate", f"{nid}:{req_kind}")
            if n.get("certified_by_receipt") == n["artifact_sha256"] or any(
                by_id[s]["kind"] == "SourceEvidenceConsumer"
                or (
                    by_id[s]["kind"] == "CheckerBinary"
                    and by_id[s]["artifact_sha256"] == n["artifact_sha256"]
                )
                for s in a
            ):
                raise BootstrapValidationError("CheckerSelfDependency", nid)
        if n["kind"] in ("VmAndSemantics", "CheckerBinary") and n["target_cone_id"] == empty_cone:
            rv64_boot = True
        cones.add(n["target_cone_id"])
        mods.update(ms)

        cert = n.get("certified_by_receipt")
        h.update(bytes([STEP_KIND_CODE[n["kind"]], 1 if cert else 0]))
        h.update(bytes.fromhex(n["artifact_sha256"]))
        h.update(bytes.fromhex(n["core_kernel_id"]))
        h.update(bytes.fromhex(n["target_cone_id"]))
        h.update(bytes.fromhex(n["grammar_epoch_digest"]))
        h.update(bytes.fromhex(n["olean_manifest_digest"]))
        h.update(struct.pack("<Q", int(n["executable_words"])))
        h.update(struct.pack("<Q", int(n["executable_bytes"])))
        h.update_len_prefixed(n["step_id"].encode("utf-8"))
        h.update_len_prefixed(n["cost_bound_csv"].encode("utf-8"))
        for xs in (ps, ms):
            h.update(struct.pack("<Q", len(xs)))
            for s in xs:
                h.update_len_prefixed(s.encode("utf-8"))
        if cert:
            h.update(bytes.fromhex(cert))
        ancs[nid] = a

    if by_id[root]["kind"] == "SourceEvidenceConsumer" and not any(
        by_id[s]["kind"] == "CheckerBinary" for s in ancs[root]
    ):
        raise BootstrapValidationError("MissingIntermediate", root)

    return {
        "chain_root_digest": h.hexdigest(),
        "core_kernel_id": k0,
        "target_cones": sorted(cones),
        "target_modules": sorted(mods),
        "topological_order": order,
        "rv64_bootstrap_provenance": rv64_boot,
        "_ancs": ancs,
        "_by_id": by_id,
    }


def validate_checker_source_binding_py(
    chain: Dict[str, Any],
    binding: Dict[str, Any],
    ctx: Dict[str, Any],
    expected_source: Dict[str, str],
) -> Dict[str, Any]:
    """Fail-closed Python mirror of `tcb/wrela-admit/src/bootstrap.rs::validate_checker_source_binding`."""
    cl = validate_bootstrap_chain_py(chain, ctx)
    by_id = cl["_by_id"]
    ancs = cl["_ancs"]
    root = chain["root_step_id"]
    empty_cone = empty_target_cone_id()
    k0 = ctx["core_kernel_id"]
    cs = binding["checker_step_id"]
    ct = binding["consumer_target_cone_id"]
    r = binding["checker_receipt_digest"]
    cr = binding["consumer_receipt_digest"]

    cmods = _check_cone_py(
        "consumer",
        ct,
        binding.get("consumer_modules", []),
        binding.get("consumer_olean_manifest_digest", ""),
        ctx,
        empty_cone,
    )
    if cs not in by_id:
        raise BootstrapValidationError("InvalidBootstrap", cs)
    if binding["core_kernel_id"] != k0:
        raise BootstrapValidationError("CoreKernelIdMismatch", cs)
    if binding["grammar_epoch_digest"] != ctx["grammar_epoch_digest"]:
        raise BootstrapValidationError("GrammarEpochMismatch", cs)

    src_keys = ("source_sha256", "behavior_id", "deploy_id", "deploy_tokens_digest")
    if any(not binding.get(k) or binding[k] == ZERO_HEX for k in src_keys) or any(
        binding[k] != expected_source[k] for k in src_keys
    ):
        raise BootstrapValidationError("DeployTokenMismatch", cs)

    if not r or r == ZERO_HEX or not cr or cr == ZERO_HEX:
        raise BootstrapValidationError("InvalidBootstrap", cs)
    if r == cr or any(
        by_id[i].get("certified_by_receipt") in (r, cr)
        or by_id[i]["artifact_sha256"] in (r, cr)
        for i in ({cs} | ancs[cs])
    ):
        raise BootstrapValidationError("CheckerSelfDependency", cs)

    cn = by_id[cs]
    rc_b = _verify_receipt_py(r, ctx, k0, cs, empty_cone)
    ra_b = _verify_receipt_py(cr, ctx, k0, cs, empty_cone)
    cn_mods = sorted(cn.get("target_modules", []))
    rc_mods = rc_b.get("target_modules", [])
    ra_mods = ra_b.get("target_modules", [])

    if (
        binding["chain_root_digest"] != cl["chain_root_digest"]
        or cn["kind"] != "CheckerBinary"
        or (cs != root and cs not in ancs[root])
        or rc_b.get("kind") != "checker_admission"
        or rc_b.get("artifact_sha256") != cn["artifact_sha256"]
        or int(rc_b.get("artifact_len", -1)) != int(cn["executable_bytes"])
        or rc_b.get("target_cone_id") != cn["target_cone_id"]
        or len(rc_mods) != len(cn_mods)
        or sorted(set(rc_mods)) != cn_mods
        or rc_b.get("cost_bound_csv") != cn["cost_bound_csv"]
        or ra_b.get("kind") != "app_admission"
        or ra_b.get("target_cone_id") != ct
        or len(ra_mods) != len(cmods)
        or sorted(set(ra_mods)) != cmods
    ):
        raise BootstrapValidationError("InvalidBootstrap", cs)

    if (
        ra_b.get("behavior_id") != binding["behavior_id"]
        or ra_b.get("deploy_id") != binding["deploy_id"]
        or ra_b.get("spec_digest") not in (None, binding["source_sha256"])
    ):
        raise BootstrapValidationError("DeployTokenMismatch", cs)

    cones = sorted(set(cl["target_cones"]) | {ct})
    mods = sorted(set(cl["target_modules"]) | set(cmods))
    return {
        "chain_root_digest": cl["chain_root_digest"],
        "core_kernel_id": cl["core_kernel_id"],
        "target_cones": cones,
        "target_modules": mods,
        "topological_order": cl["topological_order"],
        "rv64_bootstrap_provenance": cl["rv64_bootstrap_provenance"],
    }


def run_single_clean_k1_bootstrap(
    repo_root: Path,
    admit_bin: Path,
    run_label: str,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Rebuild K1.bin from scratch and 6-kernel-admit it into a brand-new empty temp `.cas/` store."""
    with tempfile.TemporaryDirectory(prefix=f"au_t3_clean_{run_label}_") as td:
        td_p = Path(td).resolve()
        gen_dir = td_p / "k1_gen"
        cas_dir = td_p / "empty_cas"
        assert not cas_dir.exists()

        # 1. Generate K1.bin + Solution.lean + run 8-family simulator self-test
        p_gen, gen_wall, gen_rss = _run_timed(
            [
                sys.executable,
                str(repo_root / "cas_seed/stage2/gen_k1_checker.py"),
                "--out",
                str(gen_dir),
                "--self-test",
            ],
            repo_root,
        )
        bin_path = gen_dir / "prog.bin"
        cost_path = gen_dir / "cost.txt"
        sol_path = gen_dir / "Solution.lean"
        bin_bytes = bin_path.read_bytes()
        cost_csv = cost_path.read_text(encoding="utf-8").strip()
        assert len(bin_bytes) > 0 and len(bin_bytes) % 4 == 0

        # 2. 6-kernel sandboxed admission via `wrela-admit admit-checker` into empty temp `.cas/`
        p_adm, adm_wall, adm_rss = _run_timed(
            [
                str(admit_bin),
                "admit-checker",
                "--bin",
                str(bin_path),
                "--cost",
                cost_csv,
                "--solution-lean",
                str(sol_path),
                "--cas",
                str(cas_dir),
                "--root",
                str(repo_root),
                "--json",
            ],
            repo_root,
        )
        adm_j = json.loads(p_adm.stdout)
        verdict = adm_j["verdict"]
        assert verdict["kernels_ok"] == 6 and verdict["sandboxed"] is True, (
            f"{run_label}: expected 6/6 sandboxed checker verdict, got {verdict}"
        )
        assert adm_j["checker_bin_digest"] == _sha256_bytes(bin_bytes)

        receipt_path = cas_dir / "receipts" / f"{adm_j['receipt_id']}.json"
        assert receipt_path.is_file(), f"{run_label}: missing checker receipt file {receipt_path}"
        receipt_obj = json.loads(receipt_path.read_text(encoding="utf-8"))
        assert receipt_obj["receipt_id"] == adm_j["receipt_id"]
        assert _receipt_body_digest_py(receipt_obj["canonical_body"]) == adm_j["receipt_id"], (
            f"{run_label}: Python canonical receipt_id mismatch vs Rust wrela-admit"
        )

        # Verify clean `.cas/` store contains only verified subdirectories (no drafts/logs)
        cas_top = sorted(os.listdir(cas_dir))
        extra = set(cas_top) - {"heads", "lock", "objects", "receipts"}
        assert not extra, f"{run_label}: unexpected top-level entries in clean .cas/: {extra}"

        peak_rss = max((x for x in (gen_rss, adm_rss) if x is not None), default=None)
        summary = {
            "run_label": run_label,
            "empty_cas_store_verified": True,
            "gen_wall_seconds": gen_wall,
            "gen_peak_rss_mib": gen_rss,
            "admit_wall_seconds": adm_wall,
            "admit_peak_rss_mib": adm_rss,
            "total_cold_wall_seconds": round(gen_wall + adm_wall, 3),
            "peak_rss_mib": peak_rss,
            "checker_bin_digest": adm_j["checker_bin_digest"],
            "solution_lean_sha256": _sha256_file(sol_path),
            "executable_words": len(bin_bytes) // 4,
            "executable_bytes": len(bin_bytes),
            "cost_bound_csv": cost_csv,
            "receipt_id": adm_j["receipt_id"],
            "install_record_digest": adm_j["install_record_digest"],
            "core_kernel_id": adm_j["core_kernel_id"],
            "target_cone_id": adm_j["target_cone_id"],
            "kernels_ok": verdict["kernels_ok"],
            "sandboxed": verdict["sandboxed"],
            "self_test_summary": p_gen.stdout.strip().splitlines()[-1] if p_gen.stdout.strip() else "",
        }
        return summary, receipt_obj


def run_live_wasm_consumer_admission(
    repo_root: Path,
    wrela_bin: Path,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Admit real `smoke_add_u64.wasm` into a clean temp `.cas/` store and capture exact receipt & digests."""
    spec_rel = "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela"
    bin_rel = "cas_seed/targets/wasm/smoke/smoke_add_u64.wasm"
    ch_rel = "cas_seed/targets/wasm/smoke/smoke_add_u64_challenge.lean"
    sol_rel = "cas_seed/targets/wasm/smoke/smoke_add_u64_solution.lean"
    cost_csv = "0,11,0,3,0,2,0,0"

    p_chk, chk_wall, _ = _run_timed(
        [str(wrela_bin), "check-spec", spec_rel, "--root", str(repo_root), "--json"],
        repo_root,
    )
    chk_j = json.loads(p_chk.stdout)
    source_sha = _sha256_file(repo_root / spec_rel)
    deploy_tokens_digest = compute_deploy_tokens_digest(
        checker_version=CANON_CHECKER_VERSION,
        target="wasm_int",
        source_sha256=source_sha,
        behavior_id=chk_j["behavior_id"],
        deploy_id=chk_j["deploy_id"],
    )

    with tempfile.TemporaryDirectory(prefix="au_t3_wasm_consumer_") as td:
        cas_dir = Path(td).resolve() / "wasm_cas"
        p_adm, adm_wall, adm_rss = _run_timed(
            [
                str(wrela_bin),
                "admit",
                "--spec",
                spec_rel,
                "--bin",
                bin_rel,
                "--target",
                "wasm_int",
                "--cost",
                cost_csv,
                "--challenge-lean",
                ch_rel,
                "--solution-lean",
                sol_rel,
                "--cas",
                str(cas_dir),
                "--root",
                str(repo_root),
                "--json",
            ],
            repo_root,
        )
        adm_j = json.loads(p_adm.stdout)
        verdict = adm_j["verdict"]
        assert verdict["kernels_ok"] == 6 and verdict["sandboxed"] is True, (
            f"expected 6/6 sandboxed Wasm admission, got {verdict}"
        )
        receipt_path = cas_dir / "receipts" / f"{adm_j['receipt_id']}.json"
        assert receipt_path.is_file(), f"missing consumer Wasm receipt file {receipt_path}"
        receipt_obj = json.loads(receipt_path.read_text(encoding="utf-8"))
        assert receipt_obj["receipt_id"] == adm_j["receipt_id"]
        assert _receipt_body_digest_py(receipt_obj["canonical_body"]) == adm_j["receipt_id"], (
            "Python canonical Wasm receipt_id mismatch vs Rust wrela-admit"
        )
        wasm_bytes = (repo_root / bin_rel).read_bytes()
        summary = {
            "spec_path": spec_rel,
            "bin_path": bin_rel,
            "challenge_lean_path": ch_rel,
            "solution_lean_path": sol_rel,
            "target": "wasm_int",
            "cost_csv": cost_csv,
            "source_sha256": source_sha,
            "behavior_id": adm_j["behavior_id"],
            "deploy_id": adm_j["deploy_id"],
            "deploy_tokens_digest": deploy_tokens_digest,
            "artifact_sha256": _sha256_bytes(wasm_bytes),
            "artifact_bytes": len(wasm_bytes),
            "receipt_id": adm_j["receipt_id"],
            "core_kernel_id": adm_j["core_kernel_id"],
            "target_cone_id": adm_j["target_cone_id"],
            "target_modules": sorted(
                adm_j.get("target_modules", ["WrelaTargets.Isa.Wasm", "WrelaTargets.Isa.WasmTarget"])
            ),
            "kernels_ok": verdict["kernels_ok"],
            "sandboxed": verdict["sandboxed"],
            "check_spec_wall_seconds": chk_wall,
            "admit_wall_seconds": adm_wall,
            "admit_peak_rss_mib": adm_rss,
        }
        return summary, receipt_obj


def run_five_negative_rejections(
    repo_root: Path,
    admit_bin: Path,
    wrela_bin: Path,
    chain: Dict[str, Any],
    binding: Dict[str, Any],
    ctx: Dict[str, Any],
    expected_source: Dict[str, str],
) -> List[Dict[str, Any]]:
    """Execute all 5 mandatory AU-T3 negative rejections plus adversarial hardening probes."""
    results: List[Dict[str, Any]] = []

    def expect_err(label: str, expected_code: str, fn) -> str:
        try:
            fn()
        except BootstrapValidationError as exc:
            if exc.code != expected_code:
                raise AssertionError(
                    f"{label}: expected error {expected_code}, got {exc.code} ({exc.detail})"
                ) from exc
            return str(exc)
        raise AssertionError(f"{label}: unexpectedly succeeded (expected {expected_code})")

    # 1. Missing intermediate (dangling parent AND spliced-around missing HelperProoflib)
    dangling = copy.deepcopy(chain)
    dangling["nodes"] = [n for n in dangling["nodes"] if n["step_id"] != "t3_rv64_vm_semantics"]
    d1 = expect_err(
        "neg1a_dangling",
        "MissingIntermediate",
        lambda: validate_checker_source_binding_py(dangling, binding, ctx, expected_source),
    )
    spliced = copy.deepcopy(chain)
    spliced["nodes"] = [n for n in spliced["nodes"] if n["step_id"] != "t2_helper_prooflib"]
    for n in spliced["nodes"]:
        if n["step_id"] == "t3_rv64_vm_semantics":
            n["parent_step_ids"] = ["t1_grammar_epoch"]
    d1b = expect_err(
        "neg1b_spliced",
        "MissingIntermediate",
        lambda: validate_bootstrap_chain_py(spliced, ctx),
    )
    results.append(
        {
            "id": "au_t3_neg1_missing_intermediate",
            "expected_first_rejection_boundary": "bootstrap_chain_validation",
            "observed_first_rejection_boundary": "bootstrap_chain_validation",
            "rejected": True,
            "diagnostic": f"dangling=({d1}); spliced=({d1b})",
        }
    )

    # 2. Altered deploy tokens (live `wrela check-spec` deploy_id shift + binding rejection)
    with tempfile.TemporaryDirectory(prefix="au_t3_neg2_deploy_") as td:
        orig_src = (repo_root / "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela").read_text(encoding="utf-8")
        altered_src = orig_src.replace("+ 64;", "+ 32;")
        assert altered_src != orig_src
        alt_p = Path(td) / "smoke_add_u64_altered_deploy.wrela"
        alt_p.write_text(altered_src, encoding="utf-8")
        p_alt, _, _ = _run_timed(
            [str(wrela_bin), "check-spec", str(alt_p), "--root", str(repo_root), "--json"],
            repo_root,
        )
        alt_j = json.loads(p_alt.stdout)
        assert alt_j["behavior_id"] == expected_source["behavior_id"]
        assert alt_j["deploy_id"] != expected_source["deploy_id"]
        bad_bind = copy.deepcopy(binding)
        bad_bind["deploy_id"] = alt_j["deploy_id"]
        bad_bind["deploy_tokens_digest"] = compute_deploy_tokens_digest(
            checker_version=CANON_CHECKER_VERSION,
            target="wasm_int",
            source_sha256=_sha256_file(alt_p),
            behavior_id=alt_j["behavior_id"],
            deploy_id=alt_j["deploy_id"],
        )
        d2 = expect_err(
            "neg2_deploy_tokens",
            "DeployTokenMismatch",
            lambda: validate_checker_source_binding_py(chain, bad_bind, ctx, expected_source),
        )
    results.append(
        {
            "id": "au_t3_neg2_altered_deploy_tokens",
            "expected_first_rejection_boundary": "checker_source_binding",
            "observed_first_rejection_boundary": "checker_source_binding",
            "rejected": True,
            "diagnostic": f"live check-spec deploy_id shifted ({expected_source['deploy_id'][:12]}-> {alt_j['deploy_id'][:12]}); {d2}",
        }
    )

    # 3. Checker self-dependency (direct cycle + self-receipt + consumer==checker + reverse consumer cert)
    self_loop = copy.deepcopy(chain)
    for n in self_loop["nodes"]:
        if n["step_id"] == "t4_k1_checker_binary":
            n["parent_step_ids"].append("t4_k1_checker_binary")
    d3a = expect_err(
        "neg3a_self_loop",
        "CheckerSelfDependency",
        lambda: validate_bootstrap_chain_py(self_loop, ctx),
    )
    self_cert = copy.deepcopy(chain)
    for n in self_cert["nodes"]:
        if n["step_id"] == "t3_rv64_vm_semantics":
            n["certified_by_receipt"] = binding["checker_receipt_digest"]
    sc_root = validate_bootstrap_chain_py(self_cert, ctx)["chain_root_digest"]
    sc_bind = copy.deepcopy(binding)
    sc_bind["chain_root_digest"] = sc_root
    d3b = expect_err(
        "neg3b_ancestor_self_cert",
        "CheckerSelfDependency",
        lambda: validate_checker_source_binding_py(self_cert, sc_bind, ctx, expected_source),
    )
    eq_bind = copy.deepcopy(binding)
    eq_bind["consumer_receipt_digest"] = eq_bind["checker_receipt_digest"]
    d3c = expect_err(
        "neg3c_consumer_eq_checker",
        "CheckerSelfDependency",
        lambda: validate_checker_source_binding_py(chain, eq_bind, ctx, expected_source),
    )
    rev_cert = copy.deepcopy(chain)
    for n in rev_cert["nodes"]:
        if n["step_id"] == "t4_k1_checker_binary":
            n["certified_by_receipt"] = binding["consumer_receipt_digest"]
    rc_root = validate_bootstrap_chain_py(rev_cert, ctx)["chain_root_digest"]
    rc_bind = copy.deepcopy(binding)
    rc_bind["chain_root_digest"] = rc_root
    d3d = expect_err(
        "neg3d_reverse_consumer_cert",
        "CheckerSelfDependency",
        lambda: validate_checker_source_binding_py(rev_cert, rc_bind, ctx, expected_source),
    )
    results.append(
        {
            "id": "au_t3_neg3_checker_self_dependency",
            "expected_first_rejection_boundary": "bootstrap_acyclic_self_dep_check",
            "observed_first_rejection_boundary": "bootstrap_acyclic_self_dep_check",
            "rejected": True,
            "diagnostic": f"loop=({d3a}); ancestor_cert=({d3b}); self_consumer=({d3c}); reverse_consumer_cert=({d3d})",
        }
    )

    # 4. Wrong grammar epoch (version bump + live `wrela check-spec` rejecting `checker_version 2;`)
    v2_epoch = compute_grammar_epoch_digest(repo_root, checker_version=2)
    v2_ctx = copy.deepcopy(ctx)
    v2_ctx["grammar_epoch_digest"] = v2_epoch
    d4a = expect_err(
        "neg4a_grammar_epoch",
        "GrammarEpochMismatch",
        lambda: validate_checker_source_binding_py(chain, binding, v2_ctx, expected_source),
    )
    with tempfile.TemporaryDirectory(prefix="au_t3_neg4_grammar_") as td:
        orig_src = (repo_root / "cas_seed/targets/wasm/smoke/smoke_add_u64.wrela").read_text(encoding="utf-8")
        v2_src = orig_src.replace("checker_version 1;", "checker_version 2;")
        assert v2_src != orig_src
        v2_p = Path(td) / "smoke_add_u64_v2_epoch.wrela"
        v2_p.write_text(v2_src, encoding="utf-8")
        p_v2, _, _ = _run_timed(
            [str(wrela_bin), "check-spec", str(v2_p), "--root", str(repo_root)],
            repo_root,
            expect_rc=None,
        )
        assert p_v2.returncode != 0, "live wrela check-spec MUST reject checker_version 2!"
        raw_diag = ((p_v2.stderr or p_v2.stdout).strip().splitlines() or ["rejected"])[0]
        cli_diag = (
            raw_diag.replace(str(Path(td).resolve()), "<tmp>")
            .replace(td, "<tmp>")
            .replace(str(repo_root), "<repo>")
        )
    results.append(
        {
            "id": "au_t3_neg4_wrong_grammar_epoch",
            "expected_first_rejection_boundary": "grammar_epoch_check",
            "observed_first_rejection_boundary": "grammar_epoch_check",
            "rejected": True,
            "diagnostic": f"validator=({d4a}); live_cli=({cli_diag})",
        }
    )

    # 5. Unauthenticated / tampered target `.olean` cache manifest (validator + live `wrela-admit`)
    unauth_ctx = copy.deepcopy(ctx)
    unauth_ctx["authenticated_olean_manifests"].pop(binding["consumer_target_cone_id"])
    d5a = expect_err(
        "neg5a_missing_wasm_manifest",
        "UnauthenticatedTargetCache",
        lambda: validate_checker_source_binding_py(chain, binding, unauth_ctx, expected_source),
    )
    tampered_bind = copy.deepcopy(binding)
    tampered_bind["consumer_olean_manifest_digest"] = _flip_first_byte(
        tampered_bind["consumer_olean_manifest_digest"]
    )
    d5b = expect_err(
        "neg5b_tampered_manifest_digest",
        "UnauthenticatedTargetCache",
        lambda: validate_checker_source_binding_py(chain, tampered_bind, ctx, expected_source),
    )
    evil_env = dict(os.environ)
    evil_env["WRELA_TCB_OLEAN_CACHE_DIR"] = str(repo_root / ".lake" / "unauthenticated_au_t3_cache")
    p_evil, _, _ = _run_timed(
        [str(admit_bin), "sync-oleans", "--root", str(repo_root)],
        repo_root,
        env=evil_env,
        expect_rc=None,
    )
    assert p_evil.returncode != 0 and "refusing TCB .olean cache inside .lake/" in p_evil.stderr, (
        f"live wrela-admit MUST refuse .olean cache inside .lake/, got rc={p_evil.returncode}, stderr={p_evil.stderr}"
    )
    live_cache_diag = p_evil.stderr.strip().splitlines()[0].replace(str(repo_root), "<repo>")
    results.append(
        {
            "id": "au_t3_neg5_unauthenticated_target_cache",
            "expected_first_rejection_boundary": "tcb_olean_cache_auth",
            "observed_first_rejection_boundary": "tcb_olean_cache_auth",
            "rejected": True,
            "diagnostic": f"missing=({d5a}); tampered=({d5b}); live_admit=({live_cache_diag})",
        }
    )

    # Hardening self-checks in Python mirror (receipt attestation, stage order, unreachable nodes, spoofed cone)
    fake_bind = copy.deepcopy(binding)
    fake_bind["checker_receipt_digest"] = "aa" * 32
    expect_err(
        "harden_opaque_receipt",
        "InvalidBootstrap",
        lambda: validate_checker_source_binding_py(chain, fake_bind, ctx, expected_source),
    )
    spoof_chain = copy.deepcopy(chain)
    for n in spoof_chain["nodes"]:
        if n["step_id"] in ("t3_rv64_vm_semantics", "t4_k1_checker_binary"):
            n["target_cone_id"] = binding["consumer_target_cone_id"]
            n["target_modules"] = list(binding["consumer_modules"])
            n["olean_manifest_digest"] = binding["consumer_olean_manifest_digest"]
    spoof_root = validate_bootstrap_chain_py(spoof_chain, ctx)["chain_root_digest"]
    spoof_bind = copy.deepcopy(binding)
    spoof_bind["chain_root_digest"] = spoof_root
    expect_err(
        "harden_wasm_spoofs_t3_t4_cone",
        "InvalidBootstrap",
        lambda: validate_checker_source_binding_py(spoof_chain, spoof_bind, ctx, expected_source),
    )
    perm_chain = copy.deepcopy(chain)
    for n in perm_chain["nodes"]:
        if n["step_id"] == "t3_rv64_vm_semantics":
            n["parent_step_ids"] = list(reversed(n["parent_step_ids"]))
    perm_cl = validate_bootstrap_chain_py(perm_chain, ctx)
    assert perm_cl["chain_root_digest"] == binding["chain_root_digest"], (
        "Python mirror violated parent_step_ids permutation invariance"
    )

    return results


def _inventory_files(repo_root: Path, rels: Sequence[str]) -> List[Dict[str, Any]]:
    out = []
    for rel in rels:
        p = repo_root / rel
        raw = p.read_bytes()
        out.append({"path": rel, "sha256": _sha256_bytes(raw), "bytes": len(raw)})
    return out


def _compute_runtime_id(repo_root: Path) -> str:
    scripts_dir = repo_root / "scripts"
    if str(scripts_dir) not in sys.path:
        sys.path.insert(0, str(scripts_dir))
    import generate_hub_handoff as ghh  # type: ignore

    rt_id, _ = ghh.compute_runtime_identity(repo_root)
    return rt_id


def build_bootstrap_document(
    repo_root: Path,
    admit_bin: Path,
    wrela_bin: Path,
    run1: Dict[str, Any],
    checker_receipt_1: Dict[str, Any],
    run2: Optional[Dict[str, Any]],
    checker_receipt_2: Optional[Dict[str, Any]],
    wasm_consumer: Dict[str, Any],
    consumer_receipt: Dict[str, Any],
) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    """Assemble the complete acyclic provenance chain, binding, full Wasm-via-RV64 cone, and run negatives."""
    runs_identical = False
    if run2 is not None and checker_receipt_2 is not None:
        for field in (
            "checker_bin_digest",
            "solution_lean_sha256",
            "executable_words",
            "executable_bytes",
            "cost_bound_csv",
            "core_kernel_id",
            "target_cone_id",
            "receipt_id",
        ):
            assert run1[field] == run2[field], (
                f"CLEAN BOOTSTRAP REPRODUCIBILITY FAILURE on '{field}': run1={run1[field]} != run2={run2[field]}"
            )
        assert checker_receipt_1["receipt_id"] == checker_receipt_2["receipt_id"]
        assert checker_receipt_1["canonical_body"] == checker_receipt_2["canonical_body"], (
            "CLEAN BOOTSTRAP REPRODUCIBILITY FAILURE: canonical_body diverged across run1 vs run2"
        )
        runs_identical = True

    p_kid, _, _ = _run_timed([str(admit_bin), "kernel-id", "--root", str(repo_root), "--json"], repo_root)
    kid_j = json.loads(p_kid.stdout)
    core_kid = kid_j["core_kernel_id"]
    assert core_kid == run1["core_kernel_id"] == wasm_consumer["core_kernel_id"]
    runtime_id = _compute_runtime_id(repo_root)
    empty_cone = empty_target_cone_id()
    assert run1["target_cone_id"] == empty_cone

    grammar_epoch = compute_grammar_epoch_digest(repo_root)
    core_manifest = verify_live_olean_manifest(repo_root, core_kid, empty_cone, [])
    wasm_manifest = verify_live_olean_manifest(
        repo_root, core_kid, wasm_consumer["target_cone_id"], wasm_consumer["target_modules"]
    )

    helper_files = _inventory_files(
        repo_root,
        [
            "lean/core/WrelaCore/Semantics.lean",
            "lean/core/WrelaCore/Constitution/Defaults.lean",
            "lean/core/WrelaCore/Constitution/Bridge.lean",
            "cas_seed/stage2/stage2_common.py",
            "cas_seed/stage2/roundtrip/CoreFWire.lean",
            "cas_seed/stage2/roundtrip/CoreFComb.lean",
            "cas_seed/stage2/roundtrip/CoreFSlice.lean",
            "cas_seed/stage2/roundtrip/CoreF.lean",
        ],
    )
    vm_files = _inventory_files(
        repo_root,
        [
            "lean/core/WrelaCore/Isa/Rv64.lean",
            "lean/core/WrelaCore/TargetInterface.lean",
            "lean/core/WrelaCore/TargetMachine.lean",
            "tcb/wrela-admit/src/elf.rs",
            "cas_seed/stage2/roundtrip/MiniImpCompiler.lean",
            "cas_seed/stage2/roundtrip/CoreFVM.lean",
        ],
    )
    grammar_files = _inventory_files(
        repo_root,
        [
            "wrela/GRAMMAR.md",
            "wrela/defaults.wrela",
            "tcb/wrela-admit/src/canon_roundtrip.rs",
            "lean/core/WrelaCore/Grammar.lean",
            "lean/core/WrelaCore/Core/Canonical.lean",
        ],
    )
    stage2_tool_files = _inventory_files(
        repo_root,
        [
            "cas_seed/stage2/gen_k1_checker.py",
            "cas_seed/stage2/k1_checker.wrela.spec",
            "cas_seed/stage2/gen_c_compiler.py",
            "cas_seed/stage2/c_compiler.wrela.spec",
        ],
    )

    helper_bundle_sha = domain_digest(
        "wrela.bootstrap.helper_bundle", [f["sha256"].encode() for f in helper_files]
    )
    vm_bundle_sha = domain_digest(
        "wrela.bootstrap.vm_bundle", [f["sha256"].encode() for f in vm_files]
    )
    unit_cost = "0,1,0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0,1"

    chain = {
        "root_step_id": "t4_k1_checker_binary",
        "nodes": [
            {
                "step_id": "t0_initial_trusted_basis",
                "kind": "InitialTrustedBasis",
                "parent_step_ids": [],
                "artifact_sha256": core_kid,
                "core_kernel_id": core_kid,
                "target_cone_id": empty_cone,
                "target_modules": [],
                "grammar_epoch_digest": grammar_epoch,
                "olean_manifest_digest": core_manifest["manifest_content_digest"],
                "cost_bound_csv": unit_cost,
                "executable_words": 0,
                "executable_bytes": 0,
                "certified_by_receipt": None,
                "description": "Pinned Tier 0A trusted basis: Lean 4.37.1 toolchain, WrelaCore, and 6-kernel sandboxed wrela-admit comparator.",
            },
            {
                "step_id": "t1_grammar_epoch",
                "kind": "GrammarEpoch",
                "parent_step_ids": ["t0_initial_trusted_basis"],
                "artifact_sha256": grammar_epoch,
                "core_kernel_id": core_kid,
                "target_cone_id": empty_cone,
                "target_modules": [],
                "grammar_epoch_digest": grammar_epoch,
                "olean_manifest_digest": core_manifest["manifest_content_digest"],
                "cost_bound_csv": unit_cost,
                "executable_words": 0,
                "executable_bytes": 0,
                "certified_by_receipt": None,
                "description": "Frozen canonical language epoch: wrela/GRAMMAR.md + wrela/defaults.wrela + CANON_TLV_VERSION=1 + CANON_CHECKER_VERSION=1.",
                "files": grammar_files,
            },
            {
                "step_id": "t2_helper_prooflib",
                "kind": "HelperProoflib",
                "parent_step_ids": ["t1_grammar_epoch"],
                "artifact_sha256": helper_bundle_sha,
                "core_kernel_id": core_kid,
                "target_cone_id": empty_cone,
                "target_modules": [],
                "grammar_epoch_digest": grammar_epoch,
                "olean_manifest_digest": core_manifest["manifest_content_digest"],
                "cost_bound_csv": unit_cost,
                "executable_words": 0,
                "executable_bytes": 0,
                "certified_by_receipt": None,
                "description": "Helper libraries & wire-encoding proof combinators (Semantics, Constitution, stage2_common.py, CoreF*).",
                "files": helper_files,
            },
            {
                "step_id": "t3_rv64_vm_semantics",
                "kind": "VmAndSemantics",
                "parent_step_ids": ["t0_initial_trusted_basis", "t2_helper_prooflib"],
                "artifact_sha256": vm_bundle_sha,
                "core_kernel_id": core_kid,
                "target_cone_id": empty_cone,
                "target_modules": [],
                "grammar_epoch_digest": grammar_epoch,
                "olean_manifest_digest": core_manifest["manifest_content_digest"],
                "cost_bound_csv": unit_cost,
                "executable_words": 0,
                "executable_bytes": 0,
                "certified_by_receipt": None,
                "description": "RV64IM reference-machine ISA, TargetMachine/TargetInterface, elf.rs loader, and MiniImpCompiler/CoreFVM soundness.",
                "files": vm_files,
            },
            {
                "step_id": "t4_k1_checker_binary",
                "kind": "CheckerBinary",
                "parent_step_ids": ["t3_rv64_vm_semantics"],
                "artifact_sha256": run1["checker_bin_digest"],
                "core_kernel_id": core_kid,
                "target_cone_id": empty_cone,
                "target_modules": [],
                "grammar_epoch_digest": grammar_epoch,
                "olean_manifest_digest": core_manifest["manifest_content_digest"],
                "cost_bound_csv": run1["cost_bound_csv"],
                "executable_words": run1["executable_words"],
                "executable_bytes": run1["executable_bytes"],
                "certified_by_receipt": None,
                "description": "Stage-2 RV64IM K1.bin proof checker rebuilt from scratch via gen_k1_checker.py and admitted by 6-kernel sandboxed CheckerSound proof.",
                "receipt_id": run1["receipt_id"],
                "solution_lean_sha256": run1["solution_lean_sha256"],
                "generator_files": stage2_tool_files,
            },
        ],
    }

    ctx = {
        "core_kernel_id": core_kid,
        "grammar_epoch_digest": grammar_epoch,
        "authenticated_olean_manifests": {
            empty_cone: core_manifest["manifest_content_digest"],
            wasm_consumer["target_cone_id"]: wasm_manifest["manifest_content_digest"],
        },
        "authenticated_target_cones": {
            wasm_consumer["target_cone_id"]: sorted(wasm_consumer["target_modules"]),
        },
        "authenticated_receipts": {
            checker_receipt_1["receipt_id"]: checker_receipt_1,
            consumer_receipt["receipt_id"]: consumer_receipt,
        },
    }
    chain_closure = validate_bootstrap_chain_py(chain, ctx)

    expected_source = {
        "source_sha256": wasm_consumer["source_sha256"],
        "behavior_id": wasm_consumer["behavior_id"],
        "deploy_id": wasm_consumer["deploy_id"],
        "deploy_tokens_digest": wasm_consumer["deploy_tokens_digest"],
    }
    binding = {
        "chain_root_digest": chain_closure["chain_root_digest"],
        "checker_step_id": "t4_k1_checker_binary",
        "checker_receipt_digest": run1["receipt_id"],
        "consumer_receipt_digest": wasm_consumer["receipt_id"],
        "source_sha256": wasm_consumer["source_sha256"],
        "behavior_id": wasm_consumer["behavior_id"],
        "deploy_id": wasm_consumer["deploy_id"],
        "deploy_tokens_digest": wasm_consumer["deploy_tokens_digest"],
        "core_kernel_id": core_kid,
        "grammar_epoch_digest": grammar_epoch,
        "consumer_target_cone_id": wasm_consumer["target_cone_id"],
        "consumer_modules": sorted(wasm_consumer["target_modules"]),
        "consumer_olean_manifest_digest": wasm_manifest["manifest_content_digest"],
    }
    bound_closure = validate_checker_source_binding_py(chain, binding, ctx, expected_source)

    negatives = run_five_negative_rejections(
        repo_root, admit_bin, wrela_bin, chain, binding, ctx, expected_source
    )

    wasm_via_rv64_cone = {
        "application": "smoke_add_u64.wasm",
        "wasm_execution_semantics_cone": {
            "target": wasm_consumer["target"],
            "target_cone_id": wasm_consumer["target_cone_id"],
            "target_modules": sorted(wasm_consumer["target_modules"]),
            "authenticated_olean_manifest": wasm_manifest,
            "honest_transitive_note": (
                "Wasm execution semantics live in WrelaTargets.Isa.{Wasm,WasmTarget}; "
                "per AU-T1 audit, WasmTarget still has 15 tracked transitive Lean paths to "
                "WrelaCore.Isa.Rv64 via Canonical/TargetMachine until AU-T2/AU-X1 cutover."
            ),
        },
        "rv64_bootstrap_checker_cone": {
            "checker_step_id": "t4_k1_checker_binary",
            "checker_isa": "rv64im",
            "checker_bin_digest": run1["checker_bin_digest"],
            "checker_receipt_id": run1["receipt_id"],
            "checker_executable_words": run1["executable_words"],
            "checker_executable_bytes": run1["executable_bytes"],
            "checker_cost_bound_csv": run1["cost_bound_csv"],
            "checker_target_cone_id": empty_cone,
            "rv64_bootstrap_provenance": bound_closure["rv64_bootstrap_provenance"],
            "authenticated_core_olean_manifest": core_manifest,
            "honest_bootstrap_edge": (
                "Stage-2 K1.bin executes on RV64IM and is proved sound against WrelaCore.Constitution.CheckerSound "
                "by the 6-kernel Lean quorum (never self-certified); production Wasm application admission runs "
                "the 6-kernel Lean quorum directly, while binding K1.bin exposes the RV64 bootstrap lineage explicitly."
            ),
        },
        "shared_tier_0a_core_kernel_hash_boundary": {
            "core_kernel_id": core_kid,
            "core_kernel_file_count": kid_j.get("file_count", len(kid_j.get("files", []))),
            "runtime_id_separate": runtime_id,
            "rv64_files_hashed_in_core_kernel_id": [
                "lean/core/WrelaCore/Isa/Rv64.lean",
                "lean/core/WrelaCore/TargetMachine.lean",
                "lean/core/WrelaCore/Constitution/Defaults.lean",
                "lean/core/WrelaCore/Constitution/Bridge.lean",
                "tcb/wrela-admit/src/elf.rs",
            ],
            "note": (
                "Per Design Contract A, editing RV64 definitions in Tier 0A changes core_kernel_id globally "
                "and requires re-admission even for semantically disjoint Wasm applications."
            ),
        },
        "merged_target_cones": bound_closure["target_cones"],
        "merged_target_modules": bound_closure["target_modules"],
        "topological_step_order": bound_closure["topological_order"],
    }

    doc = {
        "schema_version": "wrela.au.t3_bootstrap_chain.v1",
        "package_id": "AU-T3",
        "design_contract": "Design Contract A (RV64 is a reference machine; explicit bootstrap provenance)",
        "identities": {
            "core_kernel_id": core_kid,
            "runtime_id": runtime_id,
            "grammar_epoch_digest": grammar_epoch,
            "canon_tlv_version": CANON_TLV_VERSION,
            "canon_checker_version": CANON_CHECKER_VERSION,
            "chain_root_digest": bound_closure["chain_root_digest"],
        },
        "bootstrap_chain": chain,
        "checker_source_binding": binding,
        "authenticated_receipts": {
            "checker_receipt": checker_receipt_1,
            "consumer_receipt": consumer_receipt,
        },
        "reproducibility_dual_clean_bootstrap": {
            "runs_identical": runs_identical,
            "compared_fields": [
                "checker_bin_digest",
                "solution_lean_sha256",
                "executable_words",
                "executable_bytes",
                "cost_bound_csv",
                "core_kernel_id",
                "target_cone_id",
                "receipt_id",
                "canonical_body",
            ],
            "run_1": run1,
            "run_2": run2,
        },
        "consuming_wasm_application": wasm_consumer,
        "wasm_via_rv64_full_trusted_cone": wasm_via_rv64_cone,
        "negative_rejections": negatives,
        "host_summary": {
            "host": platform.node(),
            "arch": platform.machine(),
            "lean_toolchain": (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        },
    }
    return doc, negatives


def verify_against_committed_chain(live_doc: Dict[str, Any], committed_path: Path) -> None:
    if not committed_path.is_file():
        raise AssertionError(f"committed bootstrap chain manifest not found: {committed_path}")
    committed = json.loads(committed_path.read_text(encoding="utf-8"))
    for k in (
        "core_kernel_id",
        "runtime_id",
        "grammar_epoch_digest",
        "canon_tlv_version",
        "canon_checker_version",
        "chain_root_digest",
    ):
        assert live_doc["identities"][k] == committed["identities"][k], (
            f"identity mismatch on '{k}': live={live_doc['identities'][k]} != committed={committed['identities'][k]}"
        )
    lr1 = live_doc["reproducibility_dual_clean_bootstrap"]["run_1"]
    cr1 = committed["reproducibility_dual_clean_bootstrap"]["run_1"]
    for k in (
        "checker_bin_digest",
        "solution_lean_sha256",
        "executable_words",
        "executable_bytes",
        "cost_bound_csv",
        "core_kernel_id",
        "target_cone_id",
        "receipt_id",
    ):
        assert lr1[k] == cr1[k], f"checker bootstrap drift on '{k}': live={lr1[k]} != committed={cr1[k]}"
    lw = live_doc["consuming_wasm_application"]
    cw = committed["consuming_wasm_application"]
    for k in (
        "source_sha256",
        "behavior_id",
        "deploy_id",
        "deploy_tokens_digest",
        "artifact_sha256",
        "receipt_id",
        "target_cone_id",
        "target_modules",
    ):
        assert lw[k] == cw[k], f"consuming Wasm drift on '{k}': live={lw[k]} != committed={cw[k]}"
    for rkey in ("checker_receipt", "consumer_receipt"):
        lr = live_doc["authenticated_receipts"][rkey]
        cr = committed["authenticated_receipts"][rkey]
        assert lr["receipt_id"] == cr["receipt_id"], (
            f"authenticated_receipts.{rkey}.receipt_id drift: live={lr['receipt_id']} != committed={cr['receipt_id']}"
        )
        assert lr["canonical_body"] == cr["canonical_body"], (
            f"authenticated_receipts.{rkey}.canonical_body drifted from committed manifest"
        )
    assert live_doc["wasm_via_rv64_full_trusted_cone"]["topological_step_order"] == (
        committed["wasm_via_rv64_full_trusted_cone"]["topological_step_order"]
    )
    assert len(live_doc["negative_rejections"]) == 5 and all(
        n["rejected"] for n in live_doc["negative_rejections"]
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="AU-T3 Explicit Bootstrap Provenance & Reproducibility Harness.")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    ap.add_argument("--bin-dir", type=Path, default=None, help="Directory holding wrela-admit and wrela binaries.")
    ap.add_argument("--chain-out", type=Path, default=DEFAULT_CHAIN_PATH)
    ap.add_argument("--run-twice", action="store_true", help="Run full clean-store K1.bin bootstrap twice from empty .cas/ stores.")
    ap.add_argument("--write-chain", action="store_true", help="Write verified bootstrap_chain.json (requires --run-twice).")
    ap.add_argument("--verify", action="store_true", help="Verify live bootstrap & 5 negative rejections against committed bootstrap_chain.json.")
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)

    repo_root = args.repo_root.resolve()
    admit_bin, wrela_bin = _resolve_bins(repo_root, args.bin_dir)

    if not args.run_twice and not args.verify and not args.write_chain:
        ap.error("specify --run-twice and/or --write-chain and/or --verify")
    if args.write_chain and not args.run_twice:
        ap.error("--write-chain requires --run-twice (refusing to copy run1 into run2)")

    run1, checker_receipt_1 = run_single_clean_k1_bootstrap(repo_root, admit_bin, "run1")
    run2: Optional[Dict[str, Any]] = None
    checker_receipt_2: Optional[Dict[str, Any]] = None
    if args.run_twice:
        run2, checker_receipt_2 = run_single_clean_k1_bootstrap(repo_root, admit_bin, "run2")
    wasm_consumer, consumer_receipt = run_live_wasm_consumer_admission(repo_root, wrela_bin)

    doc, negatives = build_bootstrap_document(
        repo_root,
        admit_bin,
        wrela_bin,
        run1,
        checker_receipt_1,
        run2,
        checker_receipt_2,
        wasm_consumer,
        consumer_receipt,
    )

    if args.write_chain:
        args.chain_out.parent.mkdir(parents=True, exist_ok=True)
        args.chain_out.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")

    if args.verify:
        verify_against_committed_chain(doc, args.chain_out)

    summary = {
        "ok": True,
        "package_id": "AU-T3",
        "run_twice": args.run_twice,
        "core_kernel_id": doc["identities"]["core_kernel_id"],
        "runtime_id": doc["identities"]["runtime_id"],
        "grammar_epoch_digest": doc["identities"]["grammar_epoch_digest"],
        "chain_root_digest": doc["identities"]["chain_root_digest"],
        "checker_bin_digest": run1["checker_bin_digest"],
        "checker_executable_words": run1["executable_words"],
        "checker_executable_bytes": run1["executable_bytes"],
        "checker_cost_bound": run1["cost_bound_csv"],
        "checker_receipt_id": run1["receipt_id"],
        "run1_cold_wall_s": run1["total_cold_wall_seconds"],
        "run1_peak_rss_mib": run1["peak_rss_mib"],
        "run2_cold_wall_s": run2["total_cold_wall_seconds"] if run2 else None,
        "run2_peak_rss_mib": run2["peak_rss_mib"] if run2 else None,
        "wasm_receipt_id": wasm_consumer["receipt_id"],
        "wasm_target_cone_id": wasm_consumer["target_cone_id"],
        "wasm_target_modules": wasm_consumer["target_modules"],
        "negative_rejections_passed": len(negatives),
        "chain_json": str(args.chain_out.relative_to(repo_root)),
    }
    if args.as_json:
        print(json.dumps(summary, indent=2))
    else:
        r2_str = (
            f"{run2['total_cold_wall_seconds']}s/{run2['peak_rss_mib']}MiB"
            if run2 is not None
            else "skipped"
        )
        print(
            f"bootstrap_provenance [PASS] | K1={run1['checker_bin_digest'][:12]} ({run1['executable_words']} words) | "
            f"run1={run1['total_cold_wall_seconds']}s/{run1['peak_rss_mib']}MiB | "
            f"run2={r2_str} | "
            f"wasm_cone={wasm_consumer['target_cone_id'][:12]} | negatives=5/5"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
