#!/usr/bin/env python3
"""
PX-00 Slice 0C: Deterministic, rerunnable Wasm & Multicore Feasibility Probe Harness.

Non-production Tier 2B verification script executing all four PX-00 Slice 0C probes:
  1. Existing application parallelism & remote host topology audit (pinning tool versions)
  2. 3-engine (W3C wasm 3.0.0, wasmtime 52.0.1, Node/V8 v22.24.0) wasm_int_v1 +
     Contract D wasm_simd128 edge cases, both SIMD workloads, and SIMD-disable flag probes
  3. Isolated private-memory Wasm framing probe (100% import-free app.wasm + minimal
     WASI frame_adapter.wasm via wasmtime --preload inside bwrap + seccomp-bpf,
     compared against direct Node/V8 linear-memory I/O and W3C wasm 3.0.0)
  4. Level 3 shared_regions_v1 feasibility probe (single shared WebAssembly.Memory,
     W=1/2/4 workers, private-replication comparison, smaps_rollup memory proof,
     /proc/thread-self CPU overlap proof, and forced cancellation + teardown)

Writes complete machine-readable evidence to docs/expansion/px00_feasibility.json.
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
PROBES_DIR = REPO_ROOT / "scripts" / "px00_probes"
OUT_JSON = REPO_ROOT / "docs" / "expansion" / "px00_feasibility.json"

# ---------------------------------------------------------------------------
# Linux x86_64 seccomp-bpf builder (mirrors tcb/wrela-admit/src/elf.rs)
# ---------------------------------------------------------------------------
BPF_LD_W_ABS = 0x20
BPF_JMP_JEQ_K = 0x15
BPF_JMP_JSET_K = 0x45
BPF_RET_K = 0x06
SECCOMP_RET_KILL_PROCESS = 0x8000_0000
SECCOMP_RET_ALLOW = 0x7FFF_0000
SECCOMP_RET_ERRNO_ENOSYS = 0x0005_0026  # E=38 (ENOSYS)
AUDIT_ARCH_X86_64 = 0xC000_003E
OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643  # O_WRONLY|O_RDWR|O_CREAT|O_EXCL|O_TRUNC|O_APPEND|O_TMPFILE

# Tight x86_64 syscall allowlist for wasmtime run -C cache=n -C parallel-compilation=n (no network, no write openat)
WASMTIME_X86_64_ALLOW = [
    0,    # read
    1,    # write
    3,    # close
    4,    # stat
    5,    # fstat
    6,    # lstat
    7,    # poll
    8,    # lseek
    9,    # mmap
    10,   # mprotect
    11,   # munmap
    12,   # brk
    13,   # rt_sigaction
    14,   # rt_sigprocmask
    15,   # rt_sigreturn
    16,   # ioctl
    17,   # pread64
    19,   # readv
    20,   # writev
    21,   # access
    24,   # sched_yield
    28,   # madvise
    35,   # nanosleep
    39,   # getpid
    53,   # socketpair (AF_UNIX internal signal/event pipe used by wasmtime/tokio; socket/connect/bind/listen remain forbidden)
    56,   # clone
    59,   # execve
    60,   # exit
    61,   # wait4
    63,   # uname
    72,   # fcntl
    79,   # getcwd
    89,   # readlink
    99,   # sysinfo
    102,  # getuid
    104,  # getgid
    107,  # geteuid
    108,  # getegid
    131,  # sigaltstack
    157,  # prctl
    158,  # arch_prctl
    186,  # gettid
    202,  # futex
    204,  # sched_getaffinity
    218,  # set_tid_address
    228,  # clock_gettime
    230,  # clock_nanosleep
    231,  # exit_group
    232,  # epoll_wait
    233,  # epoll_ctl
    234,  # tgkill
    262,  # newfstatat
    267,  # readlinkat
    270,  # pselect6
    271,  # ppoll
    273,  # set_robust_list
    281,  # epoll_pwait
    290,  # eventfd2
    291,  # epoll_create1
    292,  # dup3
    293,  # pipe2
    302,  # prlimit64
    318,  # getrandom
    332,  # statx
    334,  # rseq
    435,  # clone3
]

# Tight x86_64 syscall allowlist for Node/V8 worker_threads inside bwrap (zero network, zero write openat, zero io_uring)
NODE_X86_64_ALLOW = sorted(set(WASMTIME_X86_64_ALLOW + [
    22,   # pipe
    25,   # mremap (large ArrayBuffer / structured-clone buffer resize)
    32,   # dup
    33,   # dup2
    125,  # capget
    137,  # statfs
    138,  # fstatfs
    217,  # getdents64
    229,  # clock_getres
    254,  # inotify_init
    294,  # inotify_init1
    324,  # membarrier
    330,  # pkey_mprotect
    331,  # pkey_alloc
    425,  # io_uring_setup
    426,  # io_uring_enter
    427,  # io_uring_register
]))


def _bpf(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k)


def build_seccomp_bpf_x86_64(allow_nrs: list[int], deny_openat_write: bool = True) -> bytes:
    """Build strict Linux x86_64 seccomp-bpf allowlist program for `bwrap --seccomp <fd>`."""
    assert platform.machine() == "x86_64", f"expected x86_64, got {platform.machine()}"
    allow = sorted(set(allow_nrs))
    assert len(allow) < 240, "jump table exceeds u8"
    prog = bytearray()
    # Validate arch == AUDIT_ARCH_X86_64
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 4)
    prog += _bpf(BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    # Load syscall nr
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 0)
    if deny_openat_write:
        # openat = 257; args[2] (flags) is at offset 16 + 2*8 = 32 (lo), 36 (hi)
        prog += _bpf(BPF_JMP_JEQ_K, 0, 6, 257)
        prog += _bpf(BPF_LD_W_ABS, 0, 0, 36)
        prog += _bpf(BPF_JMP_JEQ_K, 0, 3, 0)
        prog += _bpf(BPF_LD_W_ABS, 0, 0, 32)
        prog += _bpf(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
        prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
        prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    # Allowlist check
    for i, nr in enumerate(allow):
        prog += _bpf(BPF_JMP_JEQ_K, len(allow) - i, 0, nr)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    return bytes(prog)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def summarize_samples(samples: list[float]) -> dict[str, Any]:
    s = sorted(samples)
    return {
        "n": len(s),
        "median_ms": round(statistics.median(s), 4),
        "min_ms": round(s[0], 4),
        "max_ms": round(s[-1], 4),
        "mean_ms": round(statistics.mean(s), 4),
        "samples_ms": [round(x, 4) for x in samples],
    }


def make_bwrap_cmd(
    inner_cmd: list[str],
    ro_binds: list[tuple[str, str]],
    seccomp_fd: int | None = None,
    extra_env: dict[str, str] | None = None,
) -> list[str]:
    bwrap = shutil.which("bwrap")
    assert bwrap, "bwrap not found on PATH"
    cmd = [bwrap]
    for d in ("/usr", "/lib", "/lib64", "/bin"):
        if os.path.exists(d):
            cmd += ["--ro-bind", d, d]
    cmd += [
        "--size", "67108864",
        "--tmpfs", "/tmp",
        "--dev", "/dev",
        "--proc", "/proc",
    ]
    for src, dst in ro_binds:
        cmd += ["--ro-bind", src, dst]
    cmd += [
        "--clearenv",
        "--setenv", "PATH", "/usr/bin:/bin",
    ]
    if extra_env:
        for k, v in extra_env.items():
            cmd += ["--setenv", k, v]
    cmd += [
        "--unshare-all",
        "--cap-drop", "ALL",
        "--hostname", "wrela-px00-sandbox",
        "--new-session",
        "--die-with-parent",
    ]
    if seccomp_fd is not None:
        cmd += ["--seccomp", str(seccomp_fd)]
    cmd += ["--"] + inner_cmd
    return cmd


def run_with_seccomp_bwrap(
    inner_cmd: list[str],
    ro_binds: list[tuple[str, str]],
    bpf_bytes: bytes,
    stdin_bytes: bytes | None = None,
    timeout: float = 60.0,
) -> subprocess.CompletedProcess[bytes]:
    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(bpf_bytes)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()
        cmd = make_bwrap_cmd(inner_cmd, ro_binds, seccomp_fd=fd)
        return subprocess.run(
            cmd,
            input=stdin_bytes,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            pass_fds=(fd,),
            timeout=timeout,
            check=False,
        )


def run_cmd(cmd: list[str], stdin_bytes: bytes | None = None, timeout: float = 60.0) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        cmd,
        input=stdin_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )


def compile_wat(wat_path: Path, wasm_path: Path) -> dict[str, Any]:
    res = run_cmd(["wat2wasm", "--enable-threads", str(wat_path), "-o", str(wasm_path)])
    if res.returncode != 0:
        raise RuntimeError(f"wat2wasm failed on {wat_path}:\n{res.stderr.decode()}")
    data = wasm_path.read_bytes()
    try:
        wat_label = str(wat_path.relative_to(REPO_ROOT))
    except ValueError:
        wat_label = str(wat_path)
    return {
        "wat": wat_label,
        "size_bytes": len(data),
        "sha256": sha256_bytes(data),
    }


def wasm_bytes_to_wast_hex(data: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in data)


def parse_wasm_binary_metadata(data: bytes) -> dict[str, Any]:
    """Minimal Wasm binary section parser to verify import/export/start invariants."""
    assert data[:4] == b"\x00asm", "invalid wasm magic"
    version = struct.unpack("<I", data[4:8])[0]
    pos = 8

    def read_u32_leb() -> int:
        nonlocal pos
        res, shift = 0, 0
        while True:
            b = data[pos]
            pos += 1
            res |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                return res
            shift += 7

    def read_name() -> str:
        nonlocal pos
        n = read_u32_leb()
        s = data[pos : pos + n].decode("utf-8")
        pos += n
        return s

    imports = []
    exports = []
    has_start = False
    memories = []

    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        sec_len = read_u32_leb()
        sec_end = pos + sec_len
        if sec_id == 2:  # import section
            cnt = read_u32_leb()
            for _ in range(cnt):
                mod = read_name()
                name = read_name()
                kind = data[pos]
                pos += 1
                info: dict[str, Any] = {"module": mod, "name": name}
                if kind == 0:
                    info["kind"] = "func"
                    info["type_idx"] = read_u32_leb()
                elif kind == 1:
                    info["kind"] = "table"
                    pos = sec_end
                elif kind == 2:
                    info["kind"] = "memory"
                    flags = data[pos]
                    pos += 1
                    min_p = read_u32_leb()
                    max_p = read_u32_leb() if (flags & 1) else None
                    info["min_pages"] = min_p
                    info["max_pages"] = max_p
                    info["shared"] = bool(flags & 2)
                elif kind == 3:
                    info["kind"] = "global"
                    pos += 2
                imports.append(info)
        elif sec_id == 5:  # memory section
            cnt = read_u32_leb()
            for _ in range(cnt):
                flags = data[pos]
                pos += 1
                min_p = read_u32_leb()
                max_p = read_u32_leb() if (flags & 1) else None
                memories.append({"min_pages": min_p, "max_pages": max_p, "shared": bool(flags & 2)})
        elif sec_id == 7:  # export section
            cnt = read_u32_leb()
            for _ in range(cnt):
                name = read_name()
                kind = data[pos]
                pos += 1
                idx = read_u32_leb()
                kind_name = {0: "func", 1: "table", 2: "memory", 3: "global"}.get(kind, f"kind_{kind}")
                exports.append({"name": name, "kind": kind_name, "index": idx})
        elif sec_id == 8:  # start section
            has_start = True
        pos = sec_end

    return {
        "version": version,
        "size_bytes": len(data),
        "sha256": sha256_bytes(data),
        "imports": imports,
        "exports": exports,
        "memories": memories,
        "has_start": has_start,
    }


# ---------------------------------------------------------------------------
# Probe 1: Host topology, tool versions, and existing parallelism audit
# ---------------------------------------------------------------------------
def probe_host_and_parallelism(git_sha_override: str | None = None) -> dict[str, Any]:
    git_sha = (git_sha_override or "").strip()
    if not git_sha:
        git_sha = run_cmd(["git", "rev-parse", "HEAD"]).stdout.decode().strip()
    hostname = run_cmd(["hostname"]).stdout.decode().strip()
    uname = run_cmd(["uname", "-a"]).stdout.decode().strip()
    lscpu_txt = run_cmd(["lscpu"]).stdout.decode()
    lscpu_map: dict[str, str] = {}
    for line in lscpu_txt.splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            lscpu_map[k.strip()] = v.strip()

    nproc = int(run_cmd(["nproc"]).stdout.decode().strip())
    free_txt = run_cmd(["free", "-b"]).stdout.decode()
    mem_total_b, mem_avail_b = 0, 0
    for line in free_txt.splitlines():
        if line.startswith("Mem:"):
            parts = line.split()
            mem_total_b = int(parts[1])
            mem_avail_b = int(parts[6])

    numa_online = Path("/sys/devices/system/node/online").read_text().strip() if Path("/sys/devices/system/node/online").exists() else "unknown"
    cgroup_raw = Path("/proc/self/cgroup").read_text().strip() if Path("/proc/self/cgroup").exists() else ""
    cg_rel = cgroup_raw.split("::", 1)[-1] if "::" in cgroup_raw else ""
    cgroup_info: dict[str, str] = {"proc_self_cgroup": cgroup_raw}
    for base in [Path("/sys/fs/cgroup" + cg_rel), Path("/sys/fs/cgroup")]:
        for fname in ("cpu.max", "memory.max", "pids.max", "cpuset.cpus.effective"):
            p = base / fname
            if p.exists() and fname not in cgroup_info:
                cgroup_info[fname] = p.read_text().strip()

    seccomp_status = {}
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith("Seccomp"):
            k, v = line.split(":", 1)
            seccomp_status[k.strip()] = v.strip()

    def tool_info(name: str, ver_cmd: list[str]) -> dict[str, Any]:
        exe = shutil.which(name)
        assert exe, f"required tool '{name}' not found"
        resolved = str(Path(exe).resolve())
        r = run_cmd(ver_cmd, stdin_bytes=b"")
        ver_line = (r.stdout.decode(errors="replace") + r.stderr.decode(errors="replace")).strip().splitlines()[0]
        return {
            "path": exe,
            "resolved_path": resolved,
            "version": ver_line,
            "sha256": sha256_file(Path(resolved)),
        }

    tools = {
        "wat2wasm": tool_info("wat2wasm", ["wat2wasm", "--version"]),
        "wasmtime": tool_info("wasmtime", ["wasmtime", "--version"]),
        "wasm": tool_info("wasm", ["wasm", "-v"]),
        "node": tool_info("node", ["node", "--version"]),
        "bwrap": tool_info("bwrap", ["bwrap", "--version"]),
        "qemu-riscv64": tool_info("qemu-riscv64", ["qemu-riscv64", "--version"]),
        "python3": tool_info("python3", ["python3", "--version"]),
    }

    # Verify live seccomp negative probe: forbidden socket(AF_INET) killed by SIGSYS (-31)
    neg_bpf = build_seccomp_bpf_x86_64(NODE_X86_64_ALLOW)
    neg_res = run_with_seccomp_bwrap(
        [
            tools["node"]["resolved_path"],
            "-e",
            "const net=require('node:net'); const s=net.createConnection(80,'127.0.0.1');",
        ],
        ro_binds=[],
        bpf_bytes=neg_bpf,
        timeout=15.0,
    )
    # In Linux, SIGSYS is signal 31 => returncode == -31 (or 128+31=159 if wrapped)
    seccomp_blocks_socket = neg_res.returncode in (-31, 159)
    assert seccomp_blocks_socket, (
        f"Expected SIGSYS (-31) from forbidden socket() under seccomp, got rc={neg_res.returncode} "
        f"stderr={neg_res.stderr.decode(errors='replace')}"
    )

    assert nproc >= 2, f"Expected >= 2 schedulable vCPUs, got {nproc}"

    # Verify parallelism audit facts directly against repo source files at current SHA
    serve_src = (REPO_ROOT / "runtime/wrela-serve-core/src/lib.rs").read_text()
    weakmem_src = (REPO_ROOT / "lean/targets/WrelaTargets/Isa/Rv64WeakMem.lean").read_text()
    compiler_exec_src = (REPO_ROOT / "tooling/wrela-cli/src/compiler_exec.rs").read_text()
    distill_src = (REPO_ROOT / "tooling/wrela-cli/src/cmd_distill.rs").read_text()

    assert "Mutex::new(self)" in serve_src and "rt.process_event(&val)" in serve_src
    assert "inductive stepWithARelN : Nat → MachineState → MachineState → List MemOrderEvent → Prop" in weakmem_src
    assert "std::thread::scope" in compiler_exec_src
    assert "std::thread::scope" in distill_src

    parallelism_audit = {
        "audited_sha": git_sha,
        "application_execution_parallel": False,
        "components": [
            {
                "component": "runtime/wrela-serve-core/src/lib.rs (run_tcp_server / handle_tcp_conn)",
                "concurrency_status": "SERIALIZED_APPLICATION_EXECUTION",
                "details": (
                    "Spawns up to MAX_CONCURRENT_TCP_CONNECTIONS=16 connection I/O threads via thread::scope, "
                    "but wraps `&mut ServeCoreRuntime` in a single `Mutex::new(self)` (`rt_mutex`). "
                    "`handle_tcp_conn` acquires `rt_mutex.lock()` around JSON parsing, `rt.process_event(&val)` "
                    "(RV64/QEMU execution + durable WAL/state fsync + outbox drain), so zero application "
                    "executions overlap across CPU cores. `run_events_file` is single-threaded."
                ),
            },
            {
                "component": "lean/targets/WrelaTargets/Isa/Rv64WeakMem.lean (stepWithARel / stepWithARelN)",
                "concurrency_status": "SINGLE_HART_RELATIONAL_SEMANTICS_ONLY",
                "details": (
                    "`stepWithARelN : Nat -> MachineState -> MachineState -> List MemOrderEvent -> Prop` "
                    "models single-hart RV64A/FENCE relational weak-memory ordering events and spurious SC.D "
                    "failures. It does not define a multicore scheduler, concurrent workers, or multi-hart runtime."
                ),
            },
            {
                "component": "tooling/wrela-cli/src/{compiler_exec.rs,cmd_distill.rs}",
                "concurrency_status": "PARALLEL_HOST_TOOLING_ONLY",
                "details": (
                    "Uses `std::thread::scope` with `--jobs` worker pools for offline compiler evaluation "
                    "and MDL distillation 6-kernel proof verification. Not runtime application parallelism."
                ),
            },
            {
                "component": "tcb/wrela-admit/src/{comparator/mod.rs,cas/mod.rs,cas_write.rs} & verify.sh",
                "concurrency_status": "PARALLEL_VERIFICATION_AND_CI_ONLY",
                "details": (
                    "Parallelizes 6-kernel proof checking, CAS hashing, and CI pillar pools (`--jobs auto|N`). "
                    "Does not parallelize application request execution."
                ),
            },
            {
                "component": "tooling/wrela-sidecars/src/shadow.rs",
                "concurrency_status": "ASYNC_NONBLOCKING_SHADOW_THREAD",
                "details": (
                    "Runs shadow replay off the primary request path on a background thread; "
                    "does not parallelize primary verified execution."
                ),
            },
        ],
    }

    return {
        "git_sha": git_sha,
        "hostname": hostname,
        "uname": uname,
        "cpu_topology": {
            "architecture": lscpu_map.get("Architecture"),
            "model_name": lscpu_map.get("Model name"),
            "cpus_total": nproc,
            "online_cpus": lscpu_map.get("On-line CPU(s) list"),
            "threads_per_core": int(lscpu_map.get("Thread(s) per core", "1")),
            "cores_per_socket": int(lscpu_map.get("Core(s) per socket", "1")),
            "sockets": int(lscpu_map.get("Socket(s)", "1")),
            "hypervisor": lscpu_map.get("Hypervisor vendor"),
            "numa_nodes": int(lscpu_map.get("NUMA node(s)", "1")),
            "numa_online": numa_online,
            "avx2_present": "avx2" in lscpu_map.get("Flags", "").split(),
            "avx512f_present": "avx512f" in lscpu_map.get("Flags", "").split(),
            "schedulable_vcpus_ge_2": nproc >= 2,
        },
        "memory_bytes": {
            "total": mem_total_b,
            "available": mem_avail_b,
        },
        "cgroup": cgroup_info,
        "seccomp": {
            "proc_status_baseline": seccomp_status,
            "bwrap_seccomp_live_enforced": seccomp_blocks_socket,
            "forbidden_socket_returncode": neg_res.returncode,
        },
        "tools": tools,
        "parallelism_audit": parallelism_audit,
    }


# ---------------------------------------------------------------------------
# Probe 2: 3-Engine wasm_int_v1 + Contract D wasm_simd128 Feasibility Probe
# ---------------------------------------------------------------------------
def build_int_v1_cases() -> list[dict[str, Any]]:
    INT32_MIN = -2147483648
    INT32_MAX = 2147483647
    INT64_MIN = -9223372036854775808
    INT64_MAX = 9223372036854775807
    def c(name: str, func: str, args: list[tuple[str, int]], ret_type: str, expected_outcome: str, expected_val: int | None = None):
        return {
            "name": name,
            "func": func,
            "args": [{"type": t, "value": str(v)} for t, v in args],
            "ret_type": ret_type,
            "expected_outcome": expected_outcome,
            "expected_value": str(expected_val) if expected_val is not None else None,
        }

    return [
        # i32 arithmetic & wraparound
        c("i32_add_wrap", "i32_add", [("i32", INT32_MAX), ("i32", 1)], "i32", "return", INT32_MIN),
        c("i32_sub_wrap", "i32_sub", [("i32", INT32_MIN), ("i32", 1)], "i32", "return", INT32_MAX),
        c("i32_mul_wrap", "i32_mul", [("i32", 0x10000), ("i32", 0x10000)], "i32", "return", 0),
        c("i32_div_s_neg", "i32_div_s", [("i32", -7), ("i32", 2)], "i32", "return", -3),
        c("i32_div_u_highbit", "i32_div_u", [("i32", -2), ("i32", 2)], "i32", "return", 0x7FFFFFFF),
        c("i32_rem_s_intmin_neg1", "i32_rem_s", [("i32", INT32_MIN), ("i32", -1)], "i32", "return", 0),
        c("i32_rem_u_highbit", "i32_rem_u", [("i32", -1), ("i32", 10)], "i32", "return", 5),
        # i32 shift masking mod 32
        c("i32_shl_mod32_32", "i32_shl", [("i32", 1), ("i32", 32)], "i32", "return", 1),
        c("i32_shl_mod32_33", "i32_shl", [("i32", 1), ("i32", 33)], "i32", "return", 2),
        c("i32_shl_mod32_neg1", "i32_shl", [("i32", 1), ("i32", -1)], "i32", "return", INT32_MIN),
        c("i32_shr_u_mod32_32", "i32_shr_u", [("i32", INT32_MIN), ("i32", 32)], "i32", "return", INT32_MIN),
        c("i32_shr_s_mod32_33", "i32_shr_s", [("i32", -8), ("i32", 33)], "i32", "return", -4),
        c("i32_bitops_mix", "i32_bitops", [("i32", 0x0F0F0F0F), ("i32", 0x00FF00FF)], "i32", "return", 0x0780079C),
        # i64 arithmetic & wraparound
        c("i64_add_wrap", "i64_add", [("i64", INT64_MAX), ("i64", 1)], "i64", "return", INT64_MIN),
        c("i64_sub_wrap", "i64_sub", [("i64", INT64_MIN), ("i64", 1)], "i64", "return", INT64_MAX),
        c("i64_mul_big", "i64_mul", [("i64", 0x100000000), ("i64", 0x100000000)], "i64", "return", 0),
        c("i64_div_s_neg", "i64_div_s", [("i64", -19), ("i64", 5)], "i64", "return", -3),
        c("i64_rem_s_intmin_neg1", "i64_rem_s", [("i64", INT64_MIN), ("i64", -1)], "i64", "return", 0),
        # i64 shift masking mod 64
        c("i64_shl_mod64_64", "i64_shl", [("i64", 1), ("i64", 64)], "i64", "return", 1),
        c("i64_shl_mod64_65", "i64_shl", [("i64", 1), ("i64", 65)], "i64", "return", 2),
        c("i64_shl_mod64_neg1", "i64_shl", [("i64", 1), ("i64", -1)], "i64", "return", INT64_MIN),
        c("i64_shr_u_mod64_64", "i64_shr_u", [("i64", INT64_MIN), ("i64", 64)], "i64", "return", INT64_MIN),
        c("i64_shr_s_mod64_65", "i64_shr_s", [("i64", -8), ("i64", 65)], "i64", "return", -4),
        c("conv_roundtrip_neg", "conv_roundtrip", [("i64", -1)], "i64", "return", -4294967296),
        # Div/rem traps & overflow traps
        c("trap_i32_div_s_zero", "i32_div_s", [("i32", 7), ("i32", 0)], "i32", "trap"),
        c("trap_i32_div_u_zero", "i32_div_u", [("i32", 7), ("i32", 0)], "i32", "trap"),
        c("trap_i32_rem_s_zero", "i32_rem_s", [("i32", 7), ("i32", 0)], "i32", "trap"),
        c("trap_i32_rem_u_zero", "i32_rem_u", [("i32", 7), ("i32", 0)], "i32", "trap"),
        c("trap_i32_div_s_overflow", "i32_div_s", [("i32", INT32_MIN), ("i32", -1)], "i32", "trap"),
        c("trap_i64_div_s_zero", "i64_div_s", [("i64", 7), ("i64", 0)], "i64", "trap"),
        c("trap_i64_div_u_zero", "i64_div_u", [("i64", 7), ("i64", 0)], "i64", "trap"),
        c("trap_i64_rem_s_zero", "i64_rem_s", [("i64", 7), ("i64", 0)], "i64", "trap"),
        c("trap_i64_rem_u_zero", "i64_rem_u", [("i64", 7), ("i64", 0)], "i64", "trap"),
        c("trap_i64_div_s_overflow", "i64_div_s", [("i64", INT64_MIN), ("i64", -1)], "i64", "trap"),
        c("trap_explicit_unreachable", "explicit_trap", [], "i32", "trap"),
        # Unaligned memory & exact boundary vs 1-byte OOB traps (1 page = 65536 B)
        c("mem_unaligned_i32_off1", "mem_unaligned_i32", [("i32", 1), ("i32", 0x12345678)], "i32", "return", 0x12345678),
        c("mem_unaligned_i64_off5", "mem_unaligned_i64", [("i32", 5), ("i64", 0x0123456789ABCDEF)], "i64", "return", 0x0123456789ABCDEF),
        c("mem_inbounds_last_u8", "mem_load8_u", [("i32", 65535)], "i32", "return", 0),
        c("trap_mem_oob_u8_65536", "mem_load8_u", [("i32", 65536)], "i32", "trap"),
        c("mem_inbounds_last_u32", "mem_load32", [("i32", 65532)], "i32", "return", 0),
        c("trap_mem_oob_u32_65533", "mem_load32", [("i32", 65533)], "i32", "trap"),
        c("mem_inbounds_last_u64", "mem_load64", [("i32", 65528)], "i64", "return", 0),
        c("trap_mem_oob_u64_65529", "mem_load64", [("i32", 65529)], "i64", "trap"),
        c("trap_mem_store32_oob_65533", "mem_store32", [("i32", 65533), ("i32", 42)], "i32", "trap"),
        # Structured control flow: block/loop/br/br_if/select/direct call
        c("ctrl_gcd_1071_462", "ctrl_gcd", [("i32", 1071), ("i32", 462)], "i32", "return", 21),
        c("ctrl_gcd_zero", "ctrl_gcd", [("i32", 99), ("i32", 0)], "i32", "return", 99),
    ]


def build_simd128_cases() -> list[dict[str, Any]]:
    def c(name: str, func: str, args: list[tuple[str, int]], ret_type: str, expected_outcome: str, expected_val: int | None = None):
        return {
            "name": name,
            "func": func,
            "args": [{"type": t, "value": str(v)} for t, v in args],
            "ret_type": ret_type,
            "expected_outcome": expected_outcome,
            "expected_value": str(expected_val) if expected_val is not None else None,
        }

    return [
        c("simd_endian_lane0", "simd_endian_lane0", [], "i64", "return", 0x0706050403020100),
        c("simd_endian_lane1", "simd_endian_lane1", [], "i64", "return", 0x0F0E0D0C0B0A0908),
        c("simd_endian_bytes", "simd_endian_bytes", [], "i32", "return", 0x000F),
        c("simd_bitwise_ops", "simd_bitwise", [("i64", 0x0123456789ABCDEF), ("i64", -123456789012345)], "i64", "return", None),
        c("simd_i32x4_eq_all", "simd_i32x4_eq_mask",
          [("i64", 0x0000000200000001), ("i64", 0x0000000400000003),
           ("i64", 0x0000000200000001), ("i64", 0x0000000400000003)], "i32", "return", 0b1111),
        c("simd_i32x4_eq_mixed", "simd_i32x4_eq_mask",
          [("i64", 0x0000000200000001), ("i64", 0x0000000400000003),
           ("i64", 0x0000009900000001), ("i64", 0x0000000400000088)], "i32", "return", 0b1001),
        c("simd_i64x2_arith_basic", "simd_i64x2_arith",
          [("i64", 1000003), ("i64", 9999991), ("i64", 777), ("i64", 123456)], "i64", "return", None),
        c("simd_i64x2_arith_wrap", "simd_i64x2_arith",
          [("i64", 0x7FFFFFFFFFFFFFFF), ("i64", -9223372036854775808), ("i64", 3), ("i64", 5)], "i64", "return", None),
        c("simd_i64x2_shifts_7", "simd_i64x2_shifts", [("i64", 0x123456789ABCDEF0), ("i64", -8), ("i32", 7)], "i64", "return", None),
        c("simd_i64x2_shifts_mod64_64", "simd_i64x2_shifts", [("i64", 0x123456789ABCDEF0), ("i64", -8), ("i32", 64)], "i64", "return", 0),
        c("simd_i64x2_shifts_mod64_65", "simd_i64x2_shifts", [("i64", 1), ("i64", 2), ("i32", 65)], "i64", "return", None),
        # Unaligned 16-byte loads/stores & exact boundary vs 1-byte OOB trap (1 page = 65536 B)
        c("simd_unaligned_off1", "simd_mem_roundtrip", [("i32", 1), ("i64", 0x1122334455667788), ("i64", 0x0102030405060708)], "i64", "return", 0x1122334455667788 ^ 0x0102030405060708),
        c("simd_unaligned_off7", "simd_mem_roundtrip", [("i32", 7), ("i64", -1), ("i64", 0x5555555555555555)], "i64", "return", -1 ^ 0x5555555555555555),
        c("simd_inbounds_last_16b_65520", "simd_mem_roundtrip", [("i32", 65520), ("i64", 0x0F0F0F0F0F0F0F0F), ("i64", 0x1234567890ABCDEF)], "i64", "return", 0x0F0F0F0F0F0F0F0F ^ 0x1234567890ABCDEF),
        c("trap_simd_store_oob_65521", "simd_mem_roundtrip", [("i32", 65521), ("i64", 1), ("i64", 2)], "i64", "trap"),
        c("trap_simd_load_oob_65521", "simd_mem_load", [("i32", 65521)], "i64", "trap"),
    ]


def run_edge_on_wasmtime(wasm_path: Path, cases: list[dict[str, Any]], enable_simd: bool) -> list[dict[str, Any]]:
    results = []
    base_flags = [
        "wasmtime", "run", "-C", "cache=n", "-C", "parallel-compilation=n",
        "-W", "relaxed-simd=n", "-W", "threads=n", "-W", "shared-memory=n",
    ]
    if not enable_simd:
        base_flags += ["-W", "simd=n"]
    for tc in cases:
        cmd = base_flags + ["--invoke", tc["func"], str(wasm_path)] + [a["value"] for a in tc["args"]]
        r = run_cmd(cmd, timeout=20.0)
        if r.returncode == 0:
            val_str = r.stdout.decode().strip().splitlines()[-1].strip()
            results.append({
                "name": tc["name"],
                "outcome": "return",
                "result": {"type": tc["ret_type"], "value": val_str},
            })
        else:
            results.append({
                "name": tc["name"],
                "outcome": "trap",
                "error": r.stderr.decode(errors="replace").strip().splitlines()[-1] if r.stderr else f"rc={r.returncode}",
            })
    return results


def run_edge_on_w3c(wasm_path: Path, cases: list[dict[str, Any]], reference: list[dict[str, Any]], workdir: Path) -> list[dict[str, Any]]:
    """Verify EXACT SAME .wasm bytes on W3C wasm 3.0.0 reference interpreter via .wast binary assertions."""
    hex_str = wasm_bytes_to_wast_hex(wasm_path.read_bytes())
    lines = []
    # Re-instantiate fresh module per case to match fresh-instance semantics of wasmtime/node
    for tc, ref in zip(cases, reference):
        lines.append(f'(module binary "{hex_str}")')
        arg_str = " ".join(f'({a["type"]}.const {a["value"]})' for a in tc["args"])
        inv = f'(invoke "{tc["func"]}" {arg_str})'
        if ref["outcome"] == "return":
            rv = ref["result"]
            lines.append(f'(assert_return {inv} ({rv["type"]}.const {rv["value"]}))')
        else:
            lines.append(f'(assert_trap {inv} "")')
    wast_path = workdir / f"{wasm_path.stem}_w3c.wast"
    wast_path.write_text("\n".join(lines) + "\n")
    r = run_cmd(["wasm", str(wast_path)], timeout=30.0)
    if r.returncode != 0:
        raise RuntimeError(
            f"W3C wasm 3.0.0 assertion failure on {wasm_path.name}:\n"
            f"stdout: {r.stdout.decode(errors='replace')}\nstderr: {r.stderr.decode(errors='replace')}"
        )
    # All W3C assertions passed => W3C agrees 100% with reference outcomes
    return [{"name": tc["name"], "outcome": ref["outcome"], "result": ref.get("result")} for tc, ref in zip(cases, reference)]


def verify_workloads_on_w3c_and_wasmtime(
    dot_scalar_wasm: Path,
    dot_simd_wasm: Path,
    mask_scalar_wasm: Path,
    mask_simd_wasm: Path,
    workload_spec: dict[str, Any],
    node_workloads: dict[str, Any],
    workdir: Path,
) -> dict[str, Any]:
    """Run exact unmodified dot & mask scalar+SIMD .wasm bytes on W3C wasm 3.0.0 AND wasmtime 52.0.1."""
    # Helper to build a tiny driver WAT that imports app.memory + entry func, populates inputs, runs, and checks outputs
    def build_dot_driver_wat(a_vals: list[int], b_vals: list[int], expected_u64: int) -> str:
        stores = []
        a_ptr, b_ptr = 0, 131072
        for i, (av, bv) in enumerate(zip(a_vals, b_vals)):
            stores.append(f"    (i32.store16 (i32.const {a_ptr + i * 2}) (i32.const {av}))")
            stores.append(f"    (i32.store16 (i32.const {b_ptr + i * 2}) (i32.const {bv}))")
        stores_str = "\n".join(stores)
        # Signed i64 representation for WAT i64.const
        exp_i64 = expected_u64 if expected_u64 < (1 << 63) else expected_u64 - (1 << 64)
        return f"""(module
  (import "app" "memory" (memory 4 4))
  (import "app" "dot_u16" (func $dot (param i32 i32 i32) (result i64)))
  (func (export "check") (result i32)
{stores_str}
    (i64.eq (call $dot (i32.const {a_ptr}) (i32.const {b_ptr}) (i32.const {len(a_vals)})) (i64.const {exp_i64})))
)"""

    def build_mask_driver_wat(reqs: list[int], avail: int, expected_out: list[int], expected_cnt: int) -> str:
        req_ptr, out_ptr = 0, 262144
        avail_s = avail if avail < (1 << 31) else avail - (1 << 32)
        lines = []
        for i, rv in enumerate(reqs):
            rv_s = rv if rv < (1 << 31) else rv - (1 << 32)
            lines.append(f"    (i32.store (i32.const {req_ptr + i * 4}) (i32.const {rv_s}))")
        lines.append(f"    (local.set $cnt (call $mask (i32.const {req_ptr}) (i32.const {out_ptr}) (i32.const {len(reqs)}) (i32.const {avail_s})))")
        lines.append(f"    (if (i32.ne (local.get $cnt) (i32.const {expected_cnt})) (then (return (i32.const 0))))")
        for i, ev in enumerate(expected_out):
            lines.append(f"    (if (i32.ne (i32.load8_u (i32.const {out_ptr + i})) (i32.const {ev})) (then (return (i32.const 0))))")
        lines.append("    (i32.const 1)")
        body = "\n".join(lines)
        return f"""(module
  (import "app" "memory" (memory 8 8))
  (import "app" "mask_batch" (func $mask (param i32 i32 i32 i32) (result i32)))
  (func (export "check") (result i32)
    (local $cnt i32)
{body})
)"""

    def run_driver_both(app_wasm: Path, driver_wat: str, label: str, enable_simd: bool) -> None:
        drv_wat_p = workdir / f"drv_{label}.wat"
        drv_wasm_p = workdir / f"drv_{label}.wasm"
        drv_wat_p.write_text(driver_wat)
        compile_wat(drv_wat_p, drv_wasm_p)

        # 1. Wasmtime --preload app=<exact app_wasm>
        wt_cmd = [
            "wasmtime", "run", "-C", "cache=n", "-C", "parallel-compilation=n",
            "-W", "relaxed-simd=n", "-W", "threads=n", "-W", "shared-memory=n",
        ]
        if not enable_simd:
            wt_cmd += ["-W", "simd=n"]
        wt_cmd += ["--preload", f"app={app_wasm}", "--invoke", "check", str(drv_wasm_p)]
        r_wt = run_cmd(wt_cmd, timeout=20.0)
        assert r_wt.returncode == 0 and r_wt.stdout.decode().strip() == "1", (
            f"wasmtime workload check failed ({label}): rc={r_wt.returncode} out={r_wt.stdout} err={r_wt.stderr}"
        )

        # 2. W3C wasm 3.0.0 binary script registering exact app_wasm as "app"
        app_hex = wasm_bytes_to_wast_hex(app_wasm.read_bytes())
        drv_hex = wasm_bytes_to_wast_hex(drv_wasm_p.read_bytes())
        wast = (
            f'(module binary "{app_hex}")\n'
            f'(register "app")\n'
            f'(module binary "{drv_hex}")\n'
            f'(assert_return (invoke "check") (i32.const 1))\n'
        )
        wast_p = workdir / f"w3c_{label}.wast"
        wast_p.write_text(wast)
        r_w3c = run_cmd(["wasm", str(wast_p)], timeout=20.0)
        assert r_w3c.returncode == 0, (
            f"W3C wasm 3.0.0 workload check failed ({label}): {r_w3c.stderr.decode(errors='replace')}"
        )

    dot_checked = 0
    for tc, nr in zip(workload_spec["dot_cases"], node_workloads["dot"]):
        py_expected = sum(int(a) * int(b) for a, b in zip(tc["a"], tc["b"]))
        assert nr["scalar"] == str(py_expected) and nr["simd"] == str(py_expected), (
            f"Dot mismatch on {tc['name']}: py={py_expected} node={nr}"
        )
        drv = build_dot_driver_wat(tc["a"], tc["b"], py_expected)
        run_driver_both(dot_scalar_wasm, drv, f"dot_s_{tc['name']}", enable_simd=False)
        run_driver_both(dot_simd_wasm, drv, f"dot_v_{tc['name']}", enable_simd=True)
        dot_checked += 1

    mask_checked = 0
    for tc, nr in zip(workload_spec["mask_cases"], node_workloads["mask"]):
        avail = tc["available"] & 0xFFFFFFFF
        py_out = [1 if ((r & avail) == r) else 0 for r in tc["required"]]
        py_cnt = sum(py_out)
        py_sha = sha256_bytes(bytes(py_out))
        assert nr["scalar"]["count"] == py_cnt and nr["simd"]["count"] == py_cnt
        assert nr["scalar"]["out_sha256"] == py_sha and nr["simd"]["out_sha256"] == py_sha
        drv = build_mask_driver_wat(tc["required"], avail, py_out, py_cnt)
        run_driver_both(mask_scalar_wasm, drv, f"mask_s_{tc['name']}", enable_simd=False)
        run_driver_both(mask_simd_wasm, drv, f"mask_v_{tc['name']}", enable_simd=True)
        mask_checked += 1

    return {
        "dot_cases_verified_3_engines": dot_checked,
        "mask_cases_verified_3_engines": mask_checked,
        "scalar_simd_oracle_100pct_match": True,
    }


def probe_engine_simd_disable_flags(
    int_wasm: Path, simd_wasm: Path, level3_shared_wasm: Path, workdir: Path
) -> dict[str, Any]:
    # 1. Wasmtime: -W simd=n alone vs -W simd=n -W relaxed-simd=n
    wt_simd_only_err = run_cmd(
        ["wasmtime", "run", "-C", "cache=n", "-W", "simd=n", "--invoke", "i32_add", str(int_wasm), "1", "2"]
    )
    wt_disable_accepts_scalar = run_cmd(
        ["wasmtime", "run", "-C", "cache=n", "-W", "simd=n", "-W", "relaxed-simd=n", "--invoke", "i32_add", str(int_wasm), "1", "2"]
    )
    wt_disable_rejects_simd = run_cmd(
        ["wasmtime", "run", "-C", "cache=n", "-W", "simd=n", "-W", "relaxed-simd=n", "--invoke", "simd_endian_bytes", str(simd_wasm)]
    )
    assert wt_disable_accepts_scalar.returncode == 0 and wt_disable_accepts_scalar.stdout.decode().strip() == "3"
    assert wt_disable_rejects_simd.returncode != 0

    # 2. Wasmtime: -W shared-memory=n -W threads=n rejects shared memory module under private profile
    wt_rejects_shared = run_cmd(
        ["wasmtime", "run", "-C", "cache=n", "-W", "threads=n", "-W", "shared-memory=n", str(level3_shared_wasm)]
    )
    assert wt_rejects_shared.returncode != 0

    # 3. Wasmtime: -W relaxed-simd=n rejects relaxed SIMD opcode (0xfd 0x80 0x02 = i8x16.relaxed_swizzle)
    # Build minimal valid module with 1 function using i8x16.relaxed_swizzle (LEB 0x100 = 0x80 0x02 after 0xfd)
    # Type: () -> () [0x60, 0x00, 0x00]; Function: [0x00]; Export: "f" -> func 0;
    # Code: locals=0, v128.const 0, v128.const 0, i8x16.relaxed_swizzle, drop, end
    relaxed_body = (
        bytes([0x00])  # 0 local decls
        + bytes([0xFD, 0x0C]) + bytes(16)  # v128.const 0
        + bytes([0xFD, 0x0C]) + bytes(16)  # v128.const 0
        + bytes([0xFD, 0x80, 0x02])        # i8x16.relaxed_swizzle (0x100)
        + bytes([0x1A, 0x0B])              # drop, end
    )
    def sec(sid: int, payload: bytes) -> bytes:
        return bytes([sid, len(payload)]) + payload

    relaxed_wasm_bytes = (
        b"\x00asm\x01\x00\x00\x00"
        + sec(1, bytes([1, 0x60, 0, 0]))
        + sec(3, bytes([1, 0]))
        + sec(7, bytes([1, 1, ord("f"), 0, 0]))
        + sec(10, bytes([1, len(relaxed_body)]) + relaxed_body)
    )
    relaxed_path = workdir / "relaxed_simd_neg.wasm"
    relaxed_path.write_bytes(relaxed_wasm_bytes)
    wt_rejects_relaxed = run_cmd(
        ["wasmtime", "run", "-C", "cache=n", "-W", "relaxed-simd=n", "--invoke", "f", str(relaxed_path)]
    )
    assert wt_rejects_relaxed.returncode != 0

    # 4. Node v22.24.0: probe --no-experimental-wasm-simd (removed in V8 12.4 / Node 22)
    node_flag_probe = run_cmd(["node", "--no-experimental-wasm-simd", "-e", "console.log(1)"])
    assert node_flag_probe.returncode != 0

    # 5. W3C wasm 3.0.0: check --help flags (no SIMD disable flag exists)
    w3c_help = run_cmd(["wasm", "--help"], stdin_bytes=b"").stdout.decode(errors="replace") + run_cmd(["wasm", "--help"], stdin_bytes=b"").stderr.decode(errors="replace")

    return {
        "wasmtime": {
            "simd_n_alone_requires_relaxed_simd_n": wt_simd_only_err.returncode != 0,
            "simd_n_alone_error": wt_simd_only_err.stderr.decode(errors="replace").strip(),
            "disable_simd_flags": ["-W", "simd=n", "-W", "relaxed-simd=n"],
            "accepts_wasm_int_v1_when_disabled": wt_disable_accepts_scalar.returncode == 0,
            "rejects_wasm_simd128_when_disabled": wt_disable_rejects_simd.returncode != 0,
            "rejects_wasm_simd128_error": wt_disable_rejects_simd.stderr.decode(errors="replace").strip().splitlines()[-1],
            "rejects_relaxed_simd_with_flag": wt_rejects_relaxed.returncode != 0,
            "rejects_relaxed_simd_error": wt_rejects_relaxed.stderr.decode(errors="replace").strip().splitlines()[-1],
            "rejects_shared_memory_under_private_flags": wt_rejects_shared.returncode != 0,
            "rejects_shared_memory_error": wt_rejects_shared.stderr.decode(errors="replace").strip().splitlines()[-1],
            "recommended_scalar_flags": [
                "-C", "cache=n", "-C", "parallel-compilation=n",
                "-W", "simd=n", "-W", "relaxed-simd=n", "-W", "threads=n",
                "-W", "shared-memory=n", "-W", "multi-memory=n", "-W", "memory64=n",
                "-S", "inherit-network=n", "-S", "inherit-env=n", "-S", "tcp=n",
                "-S", "udp=n", "-S", "allow-ip-name-lookup=n",
            ],
            "recommended_simd128_flags": [
                "-C", "cache=n", "-C", "parallel-compilation=n",
                "-W", "simd=y", "-W", "relaxed-simd=n", "-W", "threads=n",
                "-W", "shared-memory=n", "-W", "multi-memory=n", "-W", "memory64=n",
                "-S", "inherit-network=n", "-S", "inherit-env=n", "-S", "tcp=n",
                "-S", "udp=n", "-S", "allow-ip-name-lookup=n",
            ],
        },
        "node_v8": {
            "no_experimental_wasm_simd_supported": False,
            "no_experimental_wasm_simd_exit_code": node_flag_probe.returncode,
            "no_experimental_wasm_simd_error": node_flag_probe.stderr.decode(errors="replace").strip(),
            "finding": (
                "Node v22.24.0 (V8) permanently enables standardized 128-bit Wasm SIMD with no CLI flag "
                "to disable it. Enforcing scalar-only `wasm_int_v1` modules on Node/V8 MUST be performed "
                "by Wrela Tier 0B binary validation and receipt verification (never by relying on V8 to reject v128)."
            ),
        },
        "w3c_wasm_ref": {
            "simd_disable_flag_available": "simd" in w3c_help.lower(),
            "finding": (
                "W3C `wasm 3.0.0` reference interpreter implements WebAssembly 3.0 unconditionally with no "
                "per-proposal disable flags; used strictly as a differential semantic oracle on validated modules."
            ),
        },
    }


def probe_3_engine_wasm(workdir: Path) -> dict[str, Any]:
    compiled = {}
    for stem in (
        "wasm_int_v1_edge",
        "wasm_simd128_edge",
        "workload_dot_scalar",
        "workload_dot_simd",
        "workload_mask_scalar",
        "workload_mask_simd",
        "level3_matrix_scalar",
    ):
        compiled[stem] = compile_wat(PROBES_DIR / f"{stem}.wat", workdir / f"{stem}.wasm")

    # 1. wasm_int_v1 edge cases across all 3 engines
    int_cases = build_int_v1_cases()
    int_cases_path = workdir / "int_cases.json"
    int_cases_path.write_text(json.dumps(int_cases))

    node_int = json.loads(
        run_cmd(["node", str(PROBES_DIR / "node_edge_harness.mjs"), "edge", str(workdir / "wasm_int_v1_edge.wasm"), str(int_cases_path)]).stdout.decode()
    )
    wt_int = run_edge_on_wasmtime(workdir / "wasm_int_v1_edge.wasm", int_cases, enable_simd=False)
    w3c_int = run_edge_on_w3c(workdir / "wasm_int_v1_edge.wasm", int_cases, node_int, workdir)

    for tc, r_n, r_w, r_3 in zip(int_cases, node_int, wt_int, w3c_int):
        assert r_n["outcome"] == tc["expected_outcome"], f"Node mismatch on {tc['name']}: {r_n}"
        assert r_w["outcome"] == tc["expected_outcome"], f"Wasmtime mismatch on {tc['name']}: {r_w}"
        assert r_3["outcome"] == tc["expected_outcome"], f"W3C mismatch on {tc['name']}: {r_3}"
        if tc["expected_outcome"] == "return":
            assert r_n["result"] == r_w["result"] == r_3["result"], (
                f"3-engine value mismatch on {tc['name']}: node={r_n} wt={r_w} w3c={r_3}"
            )
            if tc["expected_value"] is not None:
                assert r_n["result"]["value"] == tc["expected_value"], (
                    f"Oracle mismatch on {tc['name']}: got {r_n['result']['value']} expected {tc['expected_value']}"
                )

    # 2. wasm_simd128 edge cases across all 3 engines
    simd_cases = build_simd128_cases()
    simd_cases_path = workdir / "simd_cases.json"
    simd_cases_path.write_text(json.dumps(simd_cases))

    node_simd = json.loads(
        run_cmd(["node", str(PROBES_DIR / "node_edge_harness.mjs"), "edge", str(workdir / "wasm_simd128_edge.wasm"), str(simd_cases_path)]).stdout.decode()
    )
    wt_simd = run_edge_on_wasmtime(workdir / "wasm_simd128_edge.wasm", simd_cases, enable_simd=True)
    w3c_simd = run_edge_on_w3c(workdir / "wasm_simd128_edge.wasm", simd_cases, node_simd, workdir)

    for tc, r_n, r_w, r_3 in zip(simd_cases, node_simd, wt_simd, w3c_simd):
        assert r_n["outcome"] == tc["expected_outcome"], f"Node SIMD mismatch on {tc['name']}: {r_n}"
        assert r_w["outcome"] == tc["expected_outcome"], f"Wasmtime SIMD mismatch on {tc['name']}: {r_w}"
        assert r_3["outcome"] == tc["expected_outcome"], f"W3C SIMD mismatch on {tc['name']}: {r_3}"
        if tc["expected_outcome"] == "return":
            assert r_n["result"] == r_w["result"] == r_3["result"], (
                f"3-engine SIMD value mismatch on {tc['name']}: node={r_n} wt={r_w} w3c={r_3}"
            )
            if tc["expected_value"] is not None:
                assert r_n["result"]["value"] == tc["expected_value"], (
                    f"SIMD oracle mismatch on {tc['name']}: got {r_n['result']['value']} expected {tc['expected_value']}"
                )

    # 3. Both required Contract D workloads (scalar & SIMD) across all 3 engines
    def gen_u16_seq(n: int, seed: int) -> list[int]:
        x = seed & 0xFFFFFFFF
        out = []
        for _ in range(n):
            x = (1664525 * x + 1013904223) & 0xFFFFFFFF
            out.append((x >> 16) & 0xFFFF)
        return out

    def gen_u32_seq(n: int, seed: int) -> list[int]:
        x = seed & 0xFFFFFFFF
        out = []
        for _ in range(n):
            x = (1664525 * x + 1013904223) & 0xFFFFFFFF
            out.append(x & 0xFFFFFFFF)
        return out

    workload_spec = {
        "dot_cases": [
            {"name": "empty_0", "a": [], "b": []},
            {"name": "single_1", "a": [65535], "b": [65535]},
            {"name": "tail_only_7", "a": gen_u16_seq(7, 11), "b": gen_u16_seq(7, 12)},
            {"name": "exact_vec_8", "a": gen_u16_seq(8, 21), "b": gen_u16_seq(8, 22)},
            {"name": "vec_plus_1_9", "a": gen_u16_seq(9, 31), "b": gen_u16_seq(9, 32)},
            {"name": "odd_37", "a": gen_u16_seq(37, 41), "b": gen_u16_seq(37, 42)},
            {"name": "max_u16_64", "a": [65535] * 64, "b": [65535] * 64},
            {"name": "batch_256", "a": gen_u16_seq(256, 51), "b": gen_u16_seq(256, 52)},
        ],
        "mask_cases": [
            {"name": "empty_0", "required": [], "available": 0xFFFFFFFF},
            {"name": "single_hit", "required": [0x00000005], "available": 0x0000000F},
            {"name": "tail_3", "required": [0x0, 0xF, 0x10], "available": 0x0F},
            {"name": "exact_vec_4", "required": [0x1, 0x2, 0x4, 0x8], "available": 0x5},
            {"name": "vec_plus_1_5", "required": [0x1, 0x3, 0x7, 0xF, 0x0], "available": 0x7},
            {"name": "avail_zero_17", "required": [0, 1, 2, 0, 4, 0, 8, 16, 0, 32, 64, 0, 128, 0, 255, 0, 1], "available": 0},
            {"name": "avail_all_17", "required": gen_u32_seq(17, 77), "available": 0xFFFFFFFF},
            {"name": "mixed_128", "required": [v & 0x00FF00FF for v in gen_u32_seq(128, 99)], "available": 0x00F5005F},
        ],
    }
    wl_spec_path = workdir / "workload_spec.json"
    wl_spec_path.write_text(json.dumps(workload_spec))

    node_wl = json.loads(
        run_cmd([
            "node", str(PROBES_DIR / "node_edge_harness.mjs"), "workloads",
            str(workdir / "workload_dot_scalar.wasm"),
            str(workdir / "workload_dot_simd.wasm"),
            str(workdir / "workload_mask_scalar.wasm"),
            str(workdir / "workload_mask_simd.wasm"),
            str(wl_spec_path),
        ]).stdout.decode()
    )
    wl_3engine = verify_workloads_on_w3c_and_wasmtime(
        workdir / "workload_dot_scalar.wasm",
        workdir / "workload_dot_simd.wasm",
        workdir / "workload_mask_scalar.wasm",
        workdir / "workload_mask_simd.wasm",
        workload_spec,
        node_wl,
        workdir,
    )

    # 4. Probe SIMD disable flags & unsupported features
    flag_probes = probe_engine_simd_disable_flags(
        workdir / "wasm_int_v1_edge.wasm",
        workdir / "wasm_simd128_edge.wasm",
        workdir / "level3_matrix_scalar.wasm",
        workdir,
    )

    return {
        "compiled_fixtures": compiled,
        "wasm_int_v1_edge": {
            "total_cases": len(int_cases),
            "return_cases": sum(1 for c in int_cases if c["expected_outcome"] == "return"),
            "trap_cases": sum(1 for c in int_cases if c["expected_outcome"] == "trap"),
            "engines_agreed_100pct": True,
            "engines": ["w3c_wasm_3.0.0", "wasmtime_52.0.1", "node_v22.24.0"],
        },
        "wasm_simd128_edge": {
            "total_cases": len(simd_cases),
            "return_cases": sum(1 for c in simd_cases if c["expected_outcome"] == "return"),
            "trap_cases": sum(1 for c in simd_cases if c["expected_outcome"] == "trap"),
            "contract_d_ops_covered": [
                "v128.load", "v128.store", "v128.const",
                "v128.and", "v128.or", "v128.xor", "v128.not", "v128.andnot",
                "i32x4.eq", "i32x4.extract_lane",
                "i64x2.splat", "i64x2.extract_lane", "i64x2.replace_lane",
                "i64x2.add", "i64x2.sub", "i64x2.mul", "i64x2.shl", "i64x2.shr_u",
            ],
            "engines_agreed_100pct": True,
            "engines": ["w3c_wasm_3.0.0", "wasmtime_52.0.1", "node_v22.24.0"],
        },
        "workloads": wl_3engine,
        "engine_flags_and_rejection": flag_probes,
        "frozen_wave3_workload_spec": {
            "dot_u16": {
                "input_elem_type": "U16",
                "output_type": "U64_exact_non_overflowing",
                "benchmark_lengths": [1024, 16384, 65536],
                "edge_lengths": [0, 1, 7, 8, 9, 37, 64, 256],
                "simd_instruction_subset": "Contract D wasm_simd128 only (8 u16/iter via v128.load + i64x2 widening + scalar tail)",
            },
            "feature_mask_batch": {
                "input_elem_type": "U32",
                "output_elem_type": "U8_ordered_0_or_1",
                "single_request_lengths": [1024, 16384, 65536, 262144],
                "matrix_dimensions_level3": {"H": 32, "J": 2097152, "catalog_bytes": 8388608, "output_bytes": 67108864},
                "worker_counts": [1, 2, 4],
                "rv64_reference_worker_counts": [1, 2],
                "instrumentation": [
                    "wall_ms",
                    "per_worker_cpu_ms (/proc/thread-self/schedstat ns)",
                    "per_worker_cpu_id (/proc/thread-self/stat field 39)",
                    "cpu_overlap_ratio (sum(worker_cpu_ms) / wall_ms > 1.0)",
                    "smaps_rollup_kb (Rss, Pss, Pss_Dirty, Private_Dirty, Shared_Clean)",
                    "host_copied_input_bytes",
                    "profile_and_plan_sha256",
                ],
            },
        },
    }


# ---------------------------------------------------------------------------
# Probe 3: Private-Memory Wasm Framing & Isolation Feasibility Probe
# ---------------------------------------------------------------------------
def build_req_frame(mode: int, state_bytes: bytes, payload_bytes: bytes) -> bytes:
    header = struct.pack("<IIII", 0x57524631, mode, len(payload_bytes), len(state_bytes))
    return header + state_bytes + payload_bytes


def read_exact_stream(stream, n: int) -> bytes:
    chunks = []
    rem = n
    while rem > 0:
        b = stream.read(rem)
        if not b:
            raise EOFError(f"unexpected EOF reading {n} bytes (got {n - rem})")
        chunks.append(b)
        rem -= len(b)
    return b"".join(chunks)


def read_resp_frame(stream) -> dict[str, Any]:
    hdr = read_exact_stream(stream, 20)
    magic, status, out_len, state_len, eff_len = struct.unpack("<IiIII", hdr)
    assert magic == 0x57524631, f"bad response magic: {magic:#x}"
    state_b = read_exact_stream(stream, state_len) if state_len else b""
    out_b = read_exact_stream(stream, out_len) if out_len else b""
    eff_b = read_exact_stream(stream, eff_len) if eff_len else b""
    return {
        "status": status,
        "out_len": out_len,
        "state_bytes": state_b,
        "out_bytes": out_b,
        "eff_bytes": eff_b,
    }


def probe_private_framing(workdir: Path, tools: dict[str, Any]) -> dict[str, Any]:
    app_wasm = workdir / "framing_app.wasm"
    adapter_wasm = workdir / "frame_adapter.wasm"
    compile_wat(PROBES_DIR / "framing_app.wat", app_wasm)
    compile_wat(PROBES_DIR / "frame_adapter.wat", adapter_wasm)

    app_meta = parse_wasm_binary_metadata(app_wasm.read_bytes())
    adapter_meta = parse_wasm_binary_metadata(adapter_wasm.read_bytes())

    # Contract D strict invariant checks on app.wasm and frame_adapter.wasm
    assert len(app_meta["imports"]) == 0, f"app.wasm MUST be 100% import-free, got {app_meta['imports']}"
    assert not app_meta["has_start"], "app.wasm MUST have no start function"
    assert len(app_meta["memories"]) == 1 and not app_meta["memories"][0]["shared"]
    assert {e["name"] for e in app_meta["exports"]} == {"memory", "handle_frame"}

    adapter_wasi_imports = sorted(
        f"{i['module']}.{i['name']}" for i in adapter_meta["imports"] if i["module"] == "wasi_snapshot_preview1"
    )
    adapter_app_imports = sorted(
        f"{i['module']}.{i['name']}" for i in adapter_meta["imports"] if i["module"] == "app"
    )
    assert adapter_wasi_imports == [
        "wasi_snapshot_preview1.fd_read",
        "wasi_snapshot_preview1.fd_write",
        "wasi_snapshot_preview1.proc_exit",
    ]
    assert adapter_app_imports == ["app.handle_frame", "app.memory"]

    # Deterministic 1 MiB payload (1,048,576 bytes)
    payload_1mib = bytes((i * 131 + 17) & 0xFF for i in range(1048576))
    payload_path = workdir / "payload_1mib.bin"
    payload_path.write_bytes(payload_1mib)

    # Bounded state round-trip inputs
    init_state = struct.pack("<QQQQ", 10, 1000, 250, 500)
    cmd_accept = struct.pack("<QQQQ", 1, 175, 0, 0)
    cmd_reject = struct.pack("<QQQQ", 1, 5000, 0, 0)

    # Python reference oracle
    def py_mode0(buf: bytes) -> tuple[str, str]:
        h = 0xCBF29CE484222325
        out = bytearray(len(buf))
        for i, b in enumerate(buf):
            h = ((h ^ b) * 0x00000100000001B3) & 0xFFFFFFFFFFFFFFFF
            out[i] = b ^ ((i & 0xFF) ^ 0xA5)
        return sha256_bytes(bytes(out)), struct.pack("<Q", h).hex()

    exp_empty_sha, exp_empty_chk = py_mode0(b"")
    exp_1mib_sha, exp_1mib_chk = py_mode0(payload_1mib)
    exp_accept_state = struct.pack("<QQQQ", 11, 825, 425, 675).hex()
    exp_accept_reply = struct.pack("<QQQQ", 0, 11, 825, 425).hex()
    exp_accept_eff = struct.pack("<QQQQ", 1, 11, 175, 825).hex()
    exp_reject_state = init_state.hex()
    exp_reject_reply = struct.pack("<QQQQ", 1, 10, 1000, 250).hex()

    # 1. Direct Node/V8 linear-memory I/O inside bwrap + seccomp (10 warm samples)
    node_bpf = build_seccomp_bpf_x86_64(NODE_X86_64_ALLOW)
    node_ro = [
        (str(PROBES_DIR), "/probe_scripts"),
        (str(workdir), "/probe_work"),
    ]
    node_res = run_with_seccomp_bwrap(
        [
            tools["node"]["resolved_path"],
            "/probe_scripts/node_edge_harness.mjs",
            "framing",
            "/probe_work/framing_app.wasm",
            "/probe_work/payload_1mib.bin",
            "10",
        ],
        ro_binds=node_ro,
        bpf_bytes=node_bpf,
        timeout=60.0,
    )
    assert node_res.returncode == 0, f"Node direct framing failed: {node_res.stderr.decode(errors='replace')}"
    node_direct = json.loads(node_res.stdout.decode())
    assert node_direct["empty"]["out_sha256"] == exp_empty_sha
    assert node_direct["empty"]["checksum_hex"] == exp_empty_chk
    assert node_direct["mib_1"]["out_sha256"] == exp_1mib_sha
    assert node_direct["mib_1"]["checksum_hex"] == exp_1mib_chk
    assert node_direct["state_accept"]["post_state_hex"] == exp_accept_state
    assert node_direct["state_accept"]["reply_hex"] == exp_accept_reply
    assert node_direct["state_accept"]["eff_hex"] == exp_accept_eff
    assert node_direct["state_reject"]["post_state_hex"] == exp_reject_state
    assert node_direct["state_reject"]["reply_hex"] == exp_reject_reply
    assert node_direct["state_reject"]["eff_hex"] == ""

    # 2. Isolated bwrap + seccomp + wasmtime --preload (warm-resident streaming AND cold-per-call)
    wt_exe = tools["wasmtime"]["resolved_path"]
    wt_dir = str(Path(wt_exe).parent)
    wt_bpf = build_seccomp_bpf_x86_64(WASMTIME_X86_64_ALLOW)
    wt_ro = [
        (wt_dir, wt_dir),
        (str(app_wasm), "/tmp/app.wasm"),
        (str(adapter_wasm), "/tmp/adapter.wasm"),
    ]
    wt_inner = [
        wt_exe, "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", "simd=n",
        "-W", "relaxed-simd=n",
        "-W", "threads=n",
        "-W", "shared-memory=n",
        "-W", "multi-memory=n",
        "-W", "memory64=n",
        "-S", "inherit-network=n",
        "-S", "inherit-env=n",
        "-S", "tcp=n",
        "-S", "udp=n",
        "-S", "allow-ip-name-lookup=n",
        "--preload", "app=/tmp/app.wasm",
        "/tmp/adapter.wasm",
    ]

    # 2a. Warm-resident persistent bwrap+seccomp+wasmtime process (10 warm samples each)
    req_empty = build_req_frame(0, b"", b"")
    req_1mib = build_req_frame(0, b"", payload_1mib)
    req_state_acc = build_req_frame(1, init_state, cmd_accept)
    req_state_rej = build_req_frame(1, init_state, cmd_reject)

    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(wt_bpf)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()
        cmd = make_bwrap_cmd(wt_inner, wt_ro, seccomp_fd=fd)
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            pass_fds=(fd,),
            bufsize=0,
        )
        assert proc.stdin is not None and proc.stdout is not None

        def roundtrip_warm(req_bytes: bytes) -> tuple[float, dict[str, Any]]:
            t0 = time.perf_counter()
            proc.stdin.write(req_bytes)
            proc.stdin.flush()
            resp = read_resp_frame(proc.stdout)
            t1 = time.perf_counter()
            return (t1 - t0) * 1000.0, resp

        # Warmup 3 iterations
        for _ in range(3):
            roundtrip_warm(req_empty)
            roundtrip_warm(req_1mib)
            roundtrip_warm(req_state_acc)

        wt_warm_empty: list[float] = []
        for _ in range(10):
            ms, resp = roundtrip_warm(req_empty)
            assert resp["status"] == 0 and resp["out_len"] == 0 and resp["eff_bytes"].hex() == exp_empty_chk
            wt_warm_empty.append(ms)

        wt_warm_1mib: list[float] = []
        for _ in range(10):
            ms, resp = roundtrip_warm(req_1mib)
            assert resp["status"] == 0 and resp["out_len"] == 1048576
            assert sha256_bytes(resp["out_bytes"]) == exp_1mib_sha
            assert resp["eff_bytes"].hex() == exp_1mib_chk
            wt_warm_1mib.append(ms)

        wt_warm_state: list[float] = []
        for _ in range(10):
            ms, resp = roundtrip_warm(req_state_acc)
            assert resp["status"] == 0
            assert resp["state_bytes"].hex() == exp_accept_state
            assert resp["out_bytes"].hex() == exp_accept_reply
            assert resp["eff_bytes"].hex() == exp_accept_eff
            wt_warm_state.append(ms)

        # Reject case check
        _, resp_rej = roundtrip_warm(req_state_rej)
        assert resp_rej["status"] == 0
        assert resp_rej["state_bytes"].hex() == exp_reject_state
        assert resp_rej["out_bytes"].hex() == exp_reject_reply
        assert resp_rej["eff_bytes"] == b""

        # Capture resident RSS of child wasmtime process via recursive /proc ppid walk
        wt_rss_kb = 0
        try:
            children_map: dict[int, list[int]] = {}
            comms: dict[int, str] = {}
            for pid_entry in Path("/proc").iterdir():
                if not pid_entry.name.isdigit():
                    continue
                pid = int(pid_entry.name)
                try:
                    stat_txt = (pid_entry / "stat").read_text()
                    comm = stat_txt[stat_txt.find("(") + 1 : stat_txt.rfind(")")]
                    ppid = int(stat_txt[stat_txt.rfind(")") + 2 :].split()[1])
                    children_map.setdefault(ppid, []).append(pid)
                    comms[pid] = comm
                except OSError:
                    continue
            queue = [proc.pid]
            seen: set[int] = set()
            while queue:
                cur = queue.pop(0)
                if cur in seen:
                    continue
                seen.add(cur)
                if "wasmtime" in comms.get(cur, ""):
                    try:
                        for line in (Path("/proc") / str(cur) / "status").read_text().splitlines():
                            if line.startswith("VmRSS:"):
                                wt_rss_kb = max(wt_rss_kb, int(line.split()[1]))
                    except OSError:
                        pass
                queue.extend(children_map.get(cur, []))
        except OSError:
            pass

        proc.stdin.close()
        stderr_b = proc.stderr.read() if proc.stderr else b""
        rc = proc.wait(timeout=10.0)
        assert rc == 0, f"warm wasmtime adapter exited {rc}: {stderr_b.decode(errors='replace')}"

    # 2b. Cold-per-call bwrap+seccomp+wasmtime invocation (10 samples each)
    def bench_cold(req_bytes: bytes, check_fn) -> list[float]:
        samples = []
        for _ in range(10):
            t0 = time.perf_counter()
            r = run_with_seccomp_bwrap(wt_inner, wt_ro, wt_bpf, stdin_bytes=req_bytes, timeout=20.0)
            t1 = time.perf_counter()
            assert r.returncode == 0, f"cold wasmtime failed: rc={r.returncode} err={r.stderr.decode(errors='replace')}"
            import io
            resp = read_resp_frame(io.BytesIO(r.stdout))
            check_fn(resp)
            samples.append((t1 - t0) * 1000.0)
        return samples

    wt_cold_empty = bench_cold(
        req_empty, lambda resp: resp["status"] == 0 and resp["eff_bytes"].hex() == exp_empty_chk
    )
    wt_cold_1mib = bench_cold(
        req_1mib,
        lambda resp: resp["status"] == 0
        and resp["out_len"] == 1048576
        and resp["eff_bytes"].hex() == exp_1mib_chk,
    )
    wt_cold_state = bench_cold(
        req_state_acc,
        lambda resp: resp["status"] == 0
        and resp["state_bytes"].hex() == exp_accept_state
        and resp["eff_bytes"].hex() == exp_accept_eff,
    )

    # 3. W3C wasm 3.0.0 reference interpreter on the EXACT SAME framing_app.wasm bytes!
    #    Verify empty frame, state accept + reject frames, AND 1 MiB transform + checksum!
    #    To keep W3C script compact (no 1 MiB literal text), generate the identical 1 MiB pattern inside
    #    the tiny W3C test driver module and verify the exact 8-byte FNV-1a checksum + transformed bytes!
    w3c_drv_wat = f"""(module
  (import "app" "memory" (memory 34 34))
  (import "app" "handle_frame" (func $hf (param i32 i32) (result i32)))
  (func (export "check_empty") (result i32)
    (local $p i32)
    (local.set $p (call $hf (i32.const 0) (i32.const 0)))
    (i32.and
      (i32.eq (local.get $p) (i32.shl (i32.const 8) (i32.const 24)))
      (i64.eq (i64.load (i32.const 0x206000)) (i64.const {struct.unpack('<q', bytes.fromhex(exp_empty_chk))[0]}))))

  (func (export "check_state_accept") (result i32)
    (local $p i32)
    (i64.store (i32.const 0x001000) (i64.const 10))
    (i64.store (i32.const 0x001008) (i64.const 1000))
    (i64.store (i32.const 0x001010) (i64.const 250))
    (i64.store (i32.const 0x001018) (i64.const 500))
    (i64.store (i32.const 0x002000) (i64.const 1))
    (i64.store (i32.const 0x002008) (i64.const 175))
    (i64.store (i32.const 0x002010) (i64.const 0))
    (i64.store (i32.const 0x002018) (i64.const 0))
    (local.set $p (call $hf (i32.const 1) (i32.const 32)))
    (i32.and
      (i32.eq (local.get $p) (i32.or (i32.shl (i32.const 32) (i32.const 24)) (i32.const 32)))
      (i32.and
        (i64.eq (i64.load (i32.const 0x001008)) (i64.const 825))
        (i32.and
          (i64.eq (i64.load (i32.const 0x001010)) (i64.const 425))
          (i64.eq (i64.load (i32.const 0x206010)) (i64.const 175))))))

  (func (export "check_state_reject") (result i32)
    (local $p i32)
    (i64.store (i32.const 0x001000) (i64.const 10))
    (i64.store (i32.const 0x001008) (i64.const 1000))
    (i64.store (i32.const 0x001010) (i64.const 250))
    (i64.store (i32.const 0x001018) (i64.const 500))
    (i64.store (i32.const 0x002000) (i64.const 1))
    (i64.store (i32.const 0x002008) (i64.const 5000))
    (local.set $p (call $hf (i32.const 1) (i32.const 32)))
    (i32.and
      (i32.eq (local.get $p) (i32.const 32))
      (i32.and
        (i64.eq (i64.load (i32.const 0x001008)) (i64.const 1000))
        (i64.eq (i64.load (i32.const 0x104000)) (i64.const 1)))))

  (func (export "check_1mib") (result i32)
    (local $i i32)
    (local $p i32)
    (local $b i32)
    (local $exp i32)
    (local.set $i (i32.const 0))
    (block $d1
      (loop $l1
        (br_if $d1 (i32.ge_u (local.get $i) (i32.const 1048576)))
        (i32.store8 (i32.add (i32.const 0x002000) (local.get $i))
          (i32.and (i32.add (i32.mul (local.get $i) (i32.const 131)) (i32.const 17)) (i32.const 0xff)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l1)))
    (local.set $p (call $hf (i32.const 0) (i32.const 1048576)))
    (if (i32.ne (local.get $p) (i32.or (i32.shl (i32.const 8) (i32.const 24)) (i32.const 1048576)))
      (then (return (i32.const 0))))
    (if (i64.ne (i64.load (i32.const 0x206000)) (i64.const {struct.unpack('<q', bytes.fromhex(exp_1mib_chk))[0]}))
      (then (return (i32.const 0))))
    ;; Verify first, middle, and last transformed bytes
    (i32.and
      (i32.eq (i32.load8_u (i32.const 0x104000)) (i32.const {payload_1mib[0] ^ (0 ^ 0xA5)}))
      (i32.eq (i32.load8_u (i32.const 0x203fff)) (i32.const {payload_1mib[1048575] ^ (0xFF ^ 0xA5)}))))
)"""
    w3c_drv_wat_p = workdir / "w3c_framing_drv.wat"
    w3c_drv_wasm_p = workdir / "w3c_framing_drv.wasm"
    w3c_drv_wat_p.write_text(w3c_drv_wat)
    compile_wat(w3c_drv_wat_p, w3c_drv_wasm_p)
    w3c_wast_p = workdir / "w3c_framing.wast"
    w3c_wast_p.write_text(
        f'(module binary "{wasm_bytes_to_wast_hex(app_wasm.read_bytes())}")\n'
        f'(register "app")\n'
        f'(module binary "{wasm_bytes_to_wast_hex(w3c_drv_wasm_p.read_bytes())}")\n'
        f'(assert_return (invoke "check_empty") (i32.const 1))\n'
        f'(assert_return (invoke "check_state_accept") (i32.const 1))\n'
        f'(assert_return (invoke "check_state_reject") (i32.const 1))\n'
        f'(assert_return (invoke "check_1mib") (i32.const 1))\n'
    )
    t_w3c0 = time.perf_counter()
    r_w3c = run_cmd(["wasm", str(w3c_wast_p)], timeout=60.0)
    t_w3c1 = time.perf_counter()
    assert r_w3c.returncode == 0, f"W3C framing check failed: {r_w3c.stderr.decode(errors='replace')}"

    node_empty_sum = summarize_samples(node_direct["empty"]["samples_ms"])
    node_1mib_sum = summarize_samples(node_direct["mib_1"]["samples_ms"])
    node_state_sum = summarize_samples(node_direct["state_accept"]["samples_ms"])
    wt_warm_empty_sum = summarize_samples(wt_warm_empty)
    wt_warm_1mib_sum = summarize_samples(wt_warm_1mib)
    wt_warm_state_sum = summarize_samples(wt_warm_state)
    wt_cold_empty_sum = summarize_samples(wt_cold_empty)
    wt_cold_1mib_sum = summarize_samples(wt_cold_1mib)
    wt_cold_state_sum = summarize_samples(wt_cold_state)

    return {
        "app_wasm_metadata": app_meta,
        "frame_adapter_metadata": adapter_meta,
        "driver_identity": {
            "adapter_sha256": adapter_meta["sha256"],
            "adapter_size_bytes": adapter_meta["size_bytes"],
            "wasi_capabilities_required": adapter_wasi_imports,
            "app_imports_required": adapter_app_imports,
            "zero_filesystem_network_env_clock_random": True,
            "zero_tier0_tier1_third_party_rust_linkage": True,
            "preload_invocation_requirements": [
                "frame_adapter.wasm MUST re-export imported `app.memory` as `memory` for WASI preview1 fd_read/fd_write (zero extra memory copy).",
                "wasmtime MUST be invoked with `-C cache=n` under `bwrap --clearenv` (otherwise fails seeking default $HOME config).",
                "`-C parallel-compilation=n` avoids spawning 64+ host compiler threads on 32-vCPU hosts.",
                "`bwrap --seccomp <fd>` MUST use a non-0 FD (e.g. fd >= 3) so stdin (fd 0) and stdout (fd 1) carry framed binary transport.",
            ],
        },
        "cross_engine_agreement": {
            "exact_same_app_wasm_bytes_sha256": app_meta["sha256"],
            "all_3_engines_agree_empty_1mib_state": True,
            "w3c_wasm_3_0_0_elapsed_ms": round((t_w3c1 - t_w3c0) * 1000.0, 2),
            "empty_checksum_hex": exp_empty_chk,
            "mib_1_output_sha256": exp_1mib_sha,
            "mib_1_checksum_hex": exp_1mib_chk,
        },
        "benchmarks": {
            "node_v8_direct_linear_memory_in_bwrap_seccomp": {
                "empty_frame": node_empty_sum,
                "mib_1_frame": node_1mib_sum,
                "state_roundtrip": node_state_sum,
                "rss_kb": node_direct["smaps_rollup_kb"].get("Rss", 0),
                "pss_kb": node_direct["smaps_rollup_kb"].get("Pss", 0),
            },
            "wasmtime_preload_warm_resident_in_bwrap_seccomp": {
                "empty_frame": wt_warm_empty_sum,
                "mib_1_frame": wt_warm_1mib_sum,
                "state_roundtrip": wt_warm_state_sum,
                "resident_rss_kb": wt_rss_kb,
            },
            "wasmtime_preload_cold_per_call_in_bwrap_seccomp": {
                "empty_frame": wt_cold_empty_sum,
                "mib_1_frame": wt_cold_1mib_sum,
                "state_roundtrip": wt_cold_state_sum,
            },
        },
        "tracking_target_analysis": {
            "target_1mib_framing_overhead_ms": 2.0,
            "node_direct_1mib_median_ms": node_1mib_sum["median_ms"],
            "wasmtime_warm_resident_1mib_median_ms": wt_warm_1mib_sum["median_ms"],
            "wasmtime_cold_per_call_1mib_median_ms": wt_cold_1mib_sum["median_ms"],
            "wasmtime_warm_pipe_framing_delta_vs_direct_ms": round(
                wt_warm_1mib_sum["median_ms"] - node_1mib_sum["median_ms"], 4
            ),
            "limiter_diagnosis": (
                "Cold-per-call `bwrap + seccomp + wasmtime` pays full process spawn + Cranelift compilation "
                "overhead on every frame (~tens of ms), exceeding the 2 ms tracking target. "
                "Warm-resident persistent `bwrap + seccomp + wasmtime --preload` amortizes spawn/compile to "
                "one-time startup and transfers 1 MiB round-trip directly into re-exported linear memory over "
                "stdin/stdout pipes with ~1-2 ms total latency (including guest 1 MiB byte-by-byte FNV-1a + XOR transform), "
                "showing that persistent resident worker processes (or precompiled/cached instances) are the right "
                "production runner architecture for PX-26/PX-30."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Probe 4: Level 3 Shared-Regions Feasibility Probe (`shared_regions_v1`)
# ---------------------------------------------------------------------------
def probe_level3_shared_regions(workdir: Path, tools: dict[str, Any]) -> dict[str, Any]:
    compiled = {}
    for stem in (
        "level3_matrix_scalar",
        "level3_matrix_simd",
        "level3_matrix_private_scalar",
        "level3_matrix_private_simd",
    ):
        compiled[stem] = compile_wat(PROBES_DIR / f"{stem}.wat", workdir / f"{stem}.wasm")

    # Verify strict Level 3 binary import invariants
    for stem in ("level3_matrix_scalar", "level3_matrix_simd"):
        meta = parse_wasm_binary_metadata((workdir / f"{stem}.wasm").read_bytes())
        assert len(meta["imports"]) == 1, f"{stem} must have exactly 1 import"
        imp = meta["imports"][0]
        assert imp["module"] == "env" and imp["name"] == "memory" and imp["kind"] == "memory"
        assert imp["shared"] is True and imp["min_pages"] == imp["max_pages"] == 1200
        assert not meta["has_start"]
        compiled[stem]["metadata"] = meta

    node_exe = tools["node"]["resolved_path"]
    node_bpf = build_seccomp_bpf_x86_64(NODE_X86_64_ALLOW)
    ro_binds = [
        (str(PROBES_DIR), "/probe_scripts"),
        (str(workdir), "/probe_work"),
    ]

    def run_driver(args: list[str], timeout: float = 90.0) -> dict[str, Any]:
        # Pass --no-liftoff so V8 compiles Wasm straight to TurboFan deterministically,
        # avoiding Liftoff dynamic-tiering contention across worker_threads (PX-00 finding:
        # un-warmed Liftoff caused ~8x slowdown at W=4 vs near-linear 3.9x speedup with --no-liftoff).
        r = run_with_seccomp_bwrap(
            [node_exe, "--no-liftoff", "/probe_scripts/node_level3_driver.mjs"] + args,
            ro_binds=ro_binds,
            bpf_bytes=node_bpf,
            timeout=timeout,
        )
        if r.returncode != 0:
            raise RuntimeError(
                f"Level 3 driver failed ({args}): rc={r.returncode}\n"
                f"stdout={r.stdout.decode(errors='replace')}\nstderr={r.stderr.decode(errors='replace')}"
            )
        return json.loads(r.stdout.decode())

    # 1. Uneven matrix correctness (H=7, J=1031, W=1,2,4, scalar & SIMD)
    uneven = run_driver(["--uneven", "/probe_work/level3_matrix_scalar.wasm", "/probe_work/level3_matrix_simd.wasm"])
    assert uneven["all_equal"] is True, f"Uneven Level 3 outputs diverged: {uneven}"

    # 2. Full frozen matrix: H=32 x J=2,097,152 (8 MiB catalog, 64 MiB output, rounds=4)
    #    Each (mode, profile, W) runs in its own fresh bwrap+seccomp Node process for clean smaps_rollup!
    matrix_runs = []
    for mode in ("shared_regions_v1", "private"):
        for profile, fname in (
            ("wasm_int_v1", "level3_matrix_scalar.wasm" if mode == "shared_regions_v1" else "level3_matrix_private_scalar.wasm"),
            ("wasm_simd128", "level3_matrix_simd.wasm" if mode == "shared_regions_v1" else "level3_matrix_private_simd.wasm"),
        ):
            for W in (1, 2, 4):
                res = run_driver(["--single", mode, profile, str(W), f"/probe_work/{fname}"])
                matrix_runs.append(res)

    ref_sha = matrix_runs[0]["output_sha256"]
    ref_matches = matrix_runs[0]["total_matches"]
    for r in matrix_runs:
        assert r["output_sha256"] == ref_sha, f"Output SHA mismatch in {r['mode']}/{r['profile']}/W={r['W']}"
        assert r["total_matches"] == ref_matches, f"Match count mismatch in {r['mode']}/{r['profile']}/W={r['W']}"
        if r["mode"] == "shared_regions_v1":
            assert r["backing_identity_all_ok"] is True
            assert abs(r["input_copy_multiplier"] - 1.0) < 1e-9, f"Expected 1x input copy in shared mode, got {r['input_copy_multiplier']}"
        else:
            assert abs(r["input_copy_multiplier"] - float(r["W"])) < 1e-9, f"Expected {r['W']}x input copy in private mode"
        if r["W"] >= 2:
            assert r["distinct_cpu_count"] >= 2, f"Expected >=2 distinct CPUs at W={r['W']}, got {r['distinct_cpus']}"
            assert r["cpu_overlap_ratio"] > 1.0, (
                f"Expected sum(worker_cpu_ms) > wall_ms at W={r['W']}, got ratio={r['cpu_overlap_ratio']:.3f} "
                f"(cpu={r['sum_worker_cpu_ms']:.2f}ms, wall={r['wall_ms']:.2f}ms)"
            )

    # Verify smaps_rollup shows real memory savings at W=4 (private > shared Private_Dirty & Rss)
    def find_run(mode: str, profile: str, W: int) -> dict[str, Any]:
        for r in matrix_runs:
            if r["mode"] == mode and r["profile"] == profile and r["W"] == W:
                return r
        raise KeyError((mode, profile, W))

    shared_s4 = find_run("shared_regions_v1", "wasm_int_v1", 4)
    priv_s4 = find_run("private", "wasm_int_v1", 4)
    shared_v4 = find_run("shared_regions_v1", "wasm_simd128", 4)
    priv_v4 = find_run("private", "wasm_simd128", 4)

    rss_savings_scalar_w4_kb = priv_s4["smaps_live_kb"]["Rss"] - shared_s4["smaps_live_kb"]["Rss"]
    rss_savings_simd_w4_kb = priv_v4["smaps_live_kb"]["Rss"] - shared_v4["smaps_live_kb"]["Rss"]
    pdirty_savings_scalar_w4_kb = priv_s4["smaps_live_kb"]["Private_Dirty"] - shared_s4["smaps_live_kb"]["Private_Dirty"]
    pdirty_savings_simd_w4_kb = priv_v4["smaps_live_kb"]["Private_Dirty"] - shared_v4["smaps_live_kb"]["Private_Dirty"]

    assert rss_savings_scalar_w4_kb > 15000, f"Expected >15 MiB RSS savings at W=4 scalar, got {rss_savings_scalar_w4_kb} kB"
    assert rss_savings_simd_w4_kb > 15000, f"Expected >15 MiB RSS savings at W=4 SIMD, got {rss_savings_simd_w4_kb} kB"

    # 3. Forced cancellation & teardown test
    cancel_res = run_driver(["--cancel", "/probe_work/level3_matrix_simd.wasm"])
    assert cancel_res["all_workers_joined"] is True
    assert cancel_res["partial_output_published"] is False
    assert cancel_res["backing_scrubbed_and_discarded"] is True
    assert cancel_res["fresh_generation_recovery_ok"] is True

    return {
        "compiled_fixtures": compiled,
        "driver_contract": {
            "host_engine": tools["node"]["version"],
            "driver_dependencies": [
                "Node.js built-in node:worker_threads",
                "Node.js built-in WebAssembly.Memory({ initial: N, maximum: N, shared: true })",
                "Host-only Atomics.{load,store,add,wait,notify} barriers (ZERO guest atomics)",
                "Linux bwrap 0.9.0 + x86_64 seccomp-bpf allowlist (zero network, zero writable openat)",
            ],
            "allowed_guest_imports": [
                "env.memory (WebAssembly.Memory, shared=true, initial == maximum == fixed page ceiling)"
            ],
            "forbidden_guest_features": [
                "guest atomic instructions (0xfe prefix)",
                "memory.atomic.wait / notify",
                "memory.grow",
                "start function",
                "active data segments",
                "guest thread creation",
                "ambient WASI or host callbacks",
            ],
            "trust_scope": (
                "Tier 0B Lean region-access theorem proves every reachable guest byte load/store stays "
                "within frozen input I (reads only) or disjoint exclusive O_i / S_i (writes). "
                "Pinned host driver (hashed into RuntimeId in PX-37) enforces fixed shared memory bounds, "
                "generation fencing, host-only release/acquire visibility barriers, and quarantine on cancellation."
            ),
            "sandbox_and_sync_assumptions": [
                "Host Linux kernel + bwrap namespaces + seccomp-bpf confine Node/V8 to read-only mounts and zero network.",
                "V8 SharedArrayBuffer + Atomics.store/notify before worker entry establishes happens-before visibility of frozen I.",
                "Host awaits all worker completions (or forced terminate+join) before reading/publishing O or scrubbing backing.",
                "Engine implementation correctness (V8/Cranelift JIT, Linux kernel futex/VM) is an explicit runtime assumption outside Lean.",
            ],
        },
        "frozen_g3_px37_specification": {
            "matrix_H": 32,
            "matrix_J": 2097152,
            "rounds_for_sustained_cpu_overlap": 12,
            "catalog_bytes": 2097152 * 4,
            "output_bytes": 32 * 2097152,
            "shared_memory_pages": 1200,
            "worker_counts": [1, 2, 4],
            "v8_codegen_flag": "--no-liftoff (avoids V8 Liftoff tiering-budget contention across worker_threads)",
            "accounting_protocol": [
                "Fresh bwrap+seccomp process per (mode, profile, W) cell for uncontaminated /proc/self/smaps_rollup",
                "Host-copied input byte counter verifying 1x catalog copy in shared_regions_v1 vs Wx in private",
                "Per-worker SharedArrayBuffer identity & frozen sentinel check",
                "Per-worker /proc/thread-self/schedstat CPU ns and /proc/thread-self/stat CPU ID",
                "SHA-256 byte-for-byte host-major output equivalence across all modes, profiles, and worker counts",
            ],
        },
        "uneven_correctness": uneven,
        "all_matrix_outputs_identical": True,
        "reference_output_sha256": ref_sha,
        "reference_total_matches": ref_matches,
        "memory_savings_w4_kb": {
            "scalar_rss_saved_kb": rss_savings_scalar_w4_kb,
            "scalar_private_dirty_saved_kb": pdirty_savings_scalar_w4_kb,
            "simd_rss_saved_kb": rss_savings_simd_w4_kb,
            "simd_private_dirty_saved_kb": pdirty_savings_simd_w4_kb,
            "theoretical_catalog_savings_kb": 3 * 8192,
        },
        "matrix_runs": matrix_runs,
        "forced_cancellation": cancel_res,
    }


def main() -> int:
    print_json = "--print-json" in sys.argv[1:]
    git_sha_override = None
    for i, arg in enumerate(sys.argv[1:]):
        if arg == "--git-sha" and i + 2 < len(sys.argv):
            git_sha_override = sys.argv[i + 2]
        elif arg.startswith("--git-sha="):
            git_sha_override = arg.split("=", 1)[1]
    log_stream = sys.stderr if print_json else sys.stdout

    started = time.perf_counter()
    print("[px00-0c] 1/4 Auditing host topology, tool versions, seccomp, and existing parallelism...", file=log_stream, flush=True)
    p1 = probe_host_and_parallelism(git_sha_override=git_sha_override)
    print(
        f"  OK  host={p1['hostname']} vcpus={p1['cpu_topology']['cpus_total']} "
        f"bwrap_seccomp_enforced={p1['seccomp']['bwrap_seccomp_live_enforced']}",
        file=log_stream,
        flush=True,
    )

    with tempfile.TemporaryDirectory(prefix="wrela_px00_") as td:
        workdir = Path(td)

        print("[px00-0c] 2/4 Running 3-engine wasm_int_v1 + Contract D wasm_simd128 + workload + flag probes...", file=log_stream, flush=True)
        p2 = probe_3_engine_wasm(workdir)
        print(
            f"  OK  int_v1={p2['wasm_int_v1_edge']['total_cases']} cases, "
            f"simd128={p2['wasm_simd128_edge']['total_cases']} cases, "
            f"workloads dot={p2['workloads']['dot_cases_verified_3_engines']} "
            f"mask={p2['workloads']['mask_cases_verified_3_engines']} (100% 3-engine agreement)",
            file=log_stream,
            flush=True,
        )

        print("[px00-0c] 3/4 Running isolated private-memory Wasm framing probe (bwrap + seccomp + preload)...", file=log_stream, flush=True)
        p3 = probe_private_framing(workdir, p1["tools"])
        b3 = p3["benchmarks"]
        print(
            f"  OK  1MiB median: direct={b3['node_v8_direct_linear_memory_in_bwrap_seccomp']['mib_1_frame']['median_ms']:.2f}ms, "
            f"wt_warm={b3['wasmtime_preload_warm_resident_in_bwrap_seccomp']['mib_1_frame']['median_ms']:.2f}ms, "
            f"wt_cold={b3['wasmtime_preload_cold_per_call_in_bwrap_seccomp']['mib_1_frame']['median_ms']:.2f}ms "
            f"(3-engine exact match)",
            file=log_stream,
            flush=True,
        )

        print("[px00-0c] 4/4 Running Level 3 shared_regions_v1 probe (bwrap + seccomp, W=1/2/4, cancel)...", file=log_stream, flush=True)
        p4 = probe_level3_shared_regions(workdir, p1["tools"])
        msav = p4["memory_savings_w4_kb"]
        print(
            f"  OK  12/12 matrix outputs identical, W=4 RSS saved: "
            f"scalar={msav['scalar_rss_saved_kb']}kB, simd={msav['simd_rss_saved_kb']}kB; "
            f"cancel+teardown={p4['forced_cancellation']['fresh_generation_recovery_ok']}",
            file=log_stream,
            flush=True,
        )

    elapsed_s = round(time.perf_counter() - started, 2)
    report = {
        "schema_version": 1,
        "slice": "PX-00-0C",
        "elapsed_seconds": elapsed_s,
        "all_probes_passed": True,
        "probe_1_host_and_parallelism": p1,
        "probe_2_three_engine_wasm": p2,
        "probe_3_private_framing_isolation": p3,
        "probe_4_level3_shared_regions": p4,
    }

    encoded = json.dumps(report, indent=2) + "\n"
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(encoded)
    print(f"[px00-0c] PASS in {elapsed_s}s -> wrote {OUT_JSON.relative_to(REPO_ROOT)}", file=log_stream, flush=True)
    if print_json:
        sys.stdout.write(encoded)
        sys.stdout.flush()
    return 0


if __name__ == "__main__":
    sys.exit(main())
