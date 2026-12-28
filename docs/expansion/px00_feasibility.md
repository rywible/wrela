# PX-00 Slice 0C: Parallelism Audit, 3-Engine Wasm Scalar+SIMD, Isolated Framing, and Level 3 Shared-Regions Feasibility

- **Base SHA:** `2dd4871021adbc8fc5b4faf0b33864ea3182c7fdf14c94c5067033368e5e27aa` (`px/00-baseline-feasibility`)
- **Execution Host:** `wrela-aws-heavy` (`ip-172-31-56-119`, `Linux ip-172-31-56-119 7.0.0-1021-aws #22~24.04.1-Ubuntu SMP PREEMPT Wed Dec  2 14:32:18 UTC 2026 x86_64 x86_64 x86_64 GNU/Linux`)
- **Probe Harness:** `scripts/px00_wasm_probes.py` with non-production Tier 2B fixtures under `scripts/px00_probes/`
- **Machine-Readable Evidence:** `docs/expansion/px00_feasibility.json` (`all_probes_passed: true`, elapsed `17.11s`)
- **Reproduction Command:**
  ```sh
  SHA=$(git rev-parse HEAD)
  wrela-gcp-exec --cwd "$PWD" --name px-00-c --pull docs/expansion/px00_feasibility.json --pull docs/expansion/px00_feasibility.md -- python3 scripts/px00_wasm_probes.py --git-sha="$SHA"
  ```

---

## Executive Verdict (G0 Feasibility Sign-Off)

All four PX-00 Slice 0C feasibility probes **PASSED** live on `wrela-aws-heavy` under `bubblewrap 0.9.0` + strict Linux x86_64 `seccomp-bpf` allowlists (verified live with forbidden `socket()` killed by kernel `SIGSYS`, exit code `159`, AND `io_uring_setup` returning `ENOSYS` errno `38` with zero `io_uring` syscalls in the allowlist):

1. **Application Parallelism Baseline:** Confirmed **zero** overlapping application execution exists at `2dd4871`. `wrela-serve-core` serializes all `process_event` calls behind a single `Mutex<&mut ServeCoreRuntime>`; `Rv64WeakMem.lean` models single-hart relational weak-memory events only; existing thread pools are confined to offline compiler evaluation, MDL distillation, 6-kernel admission, CI, and async shadow replay. Host topology confirms **32 schedulable vCPUs** (`0-31`) with uncapped cgroup v2 CPU/RAM quotas and 61.44 GiB RAM.
2. **3-Engine `wasm_int_v1` + Contract D `wasm_simd128` Parity:** **100% agreement** across W3C `wasm 3.0.0`, `wasmtime 52.0.1`, and `node v22.24.0` (V8) on the **exact same `.wasm` bytes** across **46** `wasm_int_v1` cases (31 values + 15 traps), **16** `wasm_simd128` cases covering every Contract D instruction + unaligned/1-byte OOB traps, and **16** workload cases (8 `U16->U64` dot-product + 8 ordered `U32` feature-mask batch cases, scalar == SIMD == Python oracle).
3. **Isolated Private-Memory Framing (`wasmtime --preload`):** Proven viable with a **100% import-free** `framing_app.wasm` (636 B, zero WASI, zero start, zero active data segments, zero atomics/`memory.grow`) and a **842 B fixed `frame_adapter.wasm`** importing only `wasi_snapshot_preview1.{fd_read,fd_write,proc_exit}` + `app.{memory,handle_frame}` and re-exporting `app.memory` for zero-extra-copy WASI I/O. Warm-resident `bwrap + seccomp + wasmtime --preload` achieves **2.17 ms** median for a 1 MiB transform+checksum round-trip (**+0.48 ms** pipe framing delta over Node/V8 direct linear memory's **1.69 ms** — well inside the **2 ms** framing overhead target) at **25.5 MiB** RSS.
4. **Level 3 Shared Regions (`shared_regions_v1`):** Proven viable inside `bwrap + seccomp` on `node v22.24.0` (zero `io_uring` allowlist; `io_uring_*` returns `ENOSYS` so libuv falls back cleanly to `epoll`) with a single 75.0 MiB shared `WebAssembly.Memory` (`initial == maximum == 1200`), zero guest atomics, zero `memory.grow`, zero active data segments, zero guest threads, and `W = 1, 2, 4` workers over a frozen **32 × 2,097,152** feature-mask matrix (**8.00 MiB** catalog `I`, **64.00 MiB** output `O`). All **12/12** matrix runs (`{shared, private} × {scalar, simd} × {1, 2, 4}`) plus 6 uneven-dimension runs (`7 × 1031`) match byte-for-byte. At `W = 4`, `shared_regions_v1` achieves **3.98× CPU overlap** (scalar, **3.96× wall speedup**) and **3.96× CPU overlap** (SIMD, **3.93× wall speedup**, **5.96× combined vs 1-worker scalar**), copies input **1×** (vs `4×`), saves **`254,784 kB` (~248.8 MiB) live RSS** (`254,720 kB` `Private_Dirty`) over private worker replication, and completes forced `worker.terminate()` cancellation + generation invalidation + real `publishIfCommitted` gate rejection + full **75.0 MiB** zero-verified backing scrub in **5.83 ms**.

### Critical Operational Discoveries Caught by PX-00 (Actionable for Waves 2–3)

| Finding | Engine / Component | Concrete Requirement for Wave 2 / Wave 3 |
|---|---|---|
| WASI preview1 requires main module to export `"memory"` | `wasmtime 52.0.1` (`--preload`) | `frame_adapter.wasm` MUST re-export imported `app.memory` as `(export "memory" (memory 0))`. This satisfies WASI AND avoids a secondary memory copy. |
| `wasmtime` fails under `bwrap --clearenv` seeking `$HOME` cache config | `wasmtime 52.0.1` | Always pass `-C cache=n` in sandboxed invocations (zero ambient cache files, works under `--clearenv`). |
| `wasmtime` spawns 64+ host compiler/runtime threads on 32-vCPU hosts | `wasmtime 52.0.1` | Always pass `-C parallel-compilation=n` so parallel Wasm workers do not trigger nested thread explosions. |
| `-W simd=n` alone fails in `wasmtime 52.0.1` | `wasmtime 52.0.1` | Disabling SIMD requires `-W simd=n -W relaxed-simd=n` together (`cannot disable the simd proposal but enable the relaxed simd proposal`). |
| `bwrap --seccomp 0` conflicts with stdin framed transport | `bwrap 0.9.0` | Pass the seccomp-bpf FD on a non-0 descriptor (`--seccomp <fd>` with `fd >= 3`) so stdin/stdout remain clean for framed binary I/O. |
| Node/libuv probes `io_uring_setup` on startup | `node v22.24.0` + `seccomp-bpf` | Never allow `io_uring_*` (`425..427`) in seccomp allowlists; return `SECCOMP_RET_ERRNO_ENOSYS` so libuv falls back cleanly to `epoll` with zero `io_uring` bypass surface. |
| Node `v22.24.0` cannot disable fixed-width SIMD128 via CLI | `node v22.24.0` (V8) | `--no-experimental-wasm-simd` fails with exit code 9 (`bad option`). Scalar-only `wasm_int_v1` enforcement MUST live in Wrela Tier 0B binary validation & receipt checks. |
| Un-warmed V8 Liftoff tiering causes ~8× multicore slowdown across `worker_threads` | `node v22.24.0` (V8) | Default cold Liftoff suffered severe tiering contention across `worker_threads`. Passing `--no-liftoff` (direct TurboFan codegen) eliminated contention completely (`W=1: 697.3 ms -> W=4: 176.2 ms`, **3.96× speedup**). |

---

## 1. Existing Application Parallelism Audit & Remote Host Topology

### 1.1 Parallelism Audit at `2dd4871`

| Component | Status | Verified Code Evidence (`2dd4871`) |
|---|---|---|
| `runtime/wrela-serve-core/src/lib.rs` (`run_tcp_server`, `handle_tcp_conn`, `run_events_file`) | **Serialized application execution** | `run_tcp_server` spawns up to `MAX_CONCURRENT_TCP_CONNECTIONS = 16` connection threads via `thread::scope`, but wraps `&mut self` in a single `Mutex::new(self)` (`rt_mutex`). Every `handle_tcp_conn` thread holds `rt_mutex.lock()` across JSON parsing, `rt.process_event(&val)`, RV64/QEMU execution, durable WAL/state `fsync`, and outbox draining. `run_events_file` is single-threaded. Zero application executions overlap. |
| `lean/targets/WrelaTargets/Isa/Rv64WeakMem.lean` (`stepWithARel`, `stepWithARelN`) | **Single-hart relational semantics only** | `stepWithARelN : Nat → MachineState → MachineState → List MemOrderEvent → Prop` captures spurious `SC.D` failures and `(aq, rl, fencePred, fenceSucc)` ordering events on a single `MachineState`. It is not a multicore scheduler or multi-hart runtime. |
| `tooling/wrela-cli/src/{compiler_exec.rs,cmd_distill.rs}` | **Parallel host tooling only** | Uses `std::thread::scope` with `--jobs` worker pools for offline compiler evaluation and MDL distillation 6-kernel verification. |
| `tcb/wrela-admit/src/{comparator/mod.rs,cas/mod.rs,cas_write.rs}` & `verify.sh` | **Parallel verification & CI only** | Runs 6-kernel verification, CAS hashing, and CI pillars in bounded parallel pools. |
| `tooling/wrela-sidecars/src/shadow.rs` | **Async non-blocking shadow thread** | Offloads shadow replay onto a background thread off the primary request path; does not parallelize primary verified execution. |

### 1.2 Remote Host Topology (`wrela-aws-heavy`)

| Property | Measured Value |
|---|---|
| Hostname / Kernel | `ip-172-31-56-119` / `Linux ip-172-31-56-119 7.0.0-1021-aws #22~24.04.1-Ubuntu SMP PREEMPT Wed Dec  2 14:32:18 UTC 2026 x86_64 x86_64 x86_64 GNU/Linux` |
| CPU Model & Topology | `AMD EPYC 9R14`, **32 CPUs** (`0-31`), 1 thread/core, 32 cores/socket, 1 socket, KVM |
| NUMA & ISA Extensions | 1 NUMA node (`node0`), `AVX2, AVX-512F` present |
| RAM | `65,965,846,528 B` (61.44 GiB) total, `64,680,693,760 B` (60.24 GiB) available |
| Cgroup v2 Quotas | `0::/user.slice/user-1000.slice/session-27.scope`; `cpu.max = max 100000`, `memory.max = max`, `pids.max = max`, `cpuset.cpus.effective = 0-31` |
| Sandbox & Seccomp | `bubblewrap 0.9.0`; kernel `Seccomp` active via `bwrap --seccomp <fd>` (verified: forbidden `socket()` killed with `SIGSYS` / rc `159`; `io_uring_setup` returns `ENOSYS` errno `38`, `io_uring_in_allowlist: false`) |

### 1.3 Pinned Toolchain & Engine Versions

| Tool | Path | Exact Version | SHA-256 |
|---|---|---|---|
| `wat2wasm` | `/usr/bin/wat2wasm` | `1.0.34` | `6fb8c99ecd6e15467d669c7ce78e17595e1c08b6d474b5143f804403ba4f9132` |
| `wasmtime` | `/home/ubuntu/.local/bin/wasmtime` | `wasmtime 52.0.1 (f2806c6e8 2026-12-22)` | `7faa47e52e2d9e97b2856e7246e49256a7e683a9f633f82a56041329207b9750` |
| `wasm (W3C ref)` | `/home/ubuntu/.local/bin/wasm` | `wasm 3.0.0 reference interpreter` | `00f1ec5c8ea468b2fbbdee173ae9754defcbf8b8d44bf0617723f67840c7a94d` |
| `node (V8)` | `/usr/bin/node` | `v22.24.0` | `72e21d4997cdf1d1b4046a02d2d8556a5efae6d1d734d077674bc6b1e83a117e` |
| `bwrap` | `/usr/bin/bwrap` | `bubblewrap 0.9.0` | `e318903862396f96de3df57264e0158682b952fd3fb53ac23d876413e7b30f71` |
| `qemu-riscv64` | `/usr/bin/qemu-riscv64` | `qemu-riscv64 version 8.2.2 (Debian 1:8.2.2+ds-0ubuntu1.20)` | `47b25c13fbfa35feae27b2b24fa19500511d05ae5ce05fcba6a67c0242da48b1` |
| `python3` | `/usr/bin/python3.12` | `Python 3.12.3` | `665275d9e92ca17f6d04903b20c235ff1071d121c0a920ce1e08b6f234c7091a` |

---

## 2. 3-Engine `wasm_int_v1` + Contract D `wasm_simd128` Feasibility Probe

The **exact same `.wasm` binaries** compiled via `wat2wasm 1.0.34` were executed across W3C `wasm 3.0.0`, `wasmtime 52.0.1`, and `node v22.24.0`:

| Fixture | Profile | Size (B) | SHA-256 (prefix) | Cases | 3-Engine Agreement |
|---|---|---:|---|---:|---|
| `wasm_int_v1_edge.wat` | `wasm_int_v1` | 820 | `d54c2e5928b4` | 46 (31 return, 15 trap) | **100% (46/46)** |
| `wasm_simd128_edge.wat` | `wasm_simd128` | 724 | `86e596748674` | 16 (14 return, 2 trap) | **100% (16/16)** |
| `workload_dot_scalar.wat` / `workload_dot_simd.wat` | scalar / SIMD | 121 / 324 | `459d21036c6b` / `571c9747cf99` | 8 lengths (`0..256`, max `65535^2`) | **100% (scalar == SIMD == oracle)** |
| `workload_mask_scalar.wat` / `workload_mask_simd.wat` | scalar / SIMD | 134 / 316 | `415bd43c6f3c` / `f6d207c87558` | 8 cases (`0..128`, `0` & `0xFFFFFFFF` masks) | **100% (scalar == SIMD == oracle)** |

### 2.1 Verified Edge-Case Coverage

- **`wasm_int_v1`:** `i32`/`i64` wrapping arithmetic (`INT32_MAX + 1`, `INT64_MIN - 1`, `mul`), shift-count masking mod 32 and mod 64 (`shl`/`shr_u`/`shr_s` at `32, 33, -1, 64, 65`), all 8 zero-divisor traps (`{i32,i64}.{div_s,div_u,rem_s,rem_u}`), signed overflow traps (`INT32_MIN / -1`, `INT64_MIN / -1`), non-trapping signed remainder (`INT32_MIN % -1 == 0`, `INT64_MIN % -1 == 0`), bitops (`clz`/`ctz`/`popcnt`/`rotl`), conversions (`i32.wrap_i64`, `i64.extend_i32_{s,u}`), unaligned loads/stores (`align=1` at offsets 1 & 5), exact 1-page boundaries (`65535` u8, `65532` u32, `65528` u64 succeed; `65536`, `65533`, `65529` trap OOB), structured `block`/`loop`/`br`/`br_if`/`select`/direct `call` (Euclidean GCD), and explicit `unreachable`.
- **`wasm_simd128` (100% Contract D subset):** `v128.load`, `v128.store`, `v128.const`, `v128.and`, `v128.or`, `v128.xor`, `v128.not`, `v128.andnot`, `i32x4.eq`, `i32x4.extract_lane` (lanes 0–3), `i64x2.{splat, extract_lane, replace_lane, add, sub, mul, shl, shr_u}` (including shift-count masking mod 64 at `s = 64, 65`), little-endian lane/byte ordering, unaligned 16-byte loads/stores (offsets 1 & 7), last valid 16-byte address `65520` vs 1-byte OOB `65521` load & store traps.
- **Both SIMD Workloads Use Strictly Contract D Opcodes:**
  - `workload_dot_simd.wat` processes 8 `U16` elements per 16-byte `v128.load` by widening lanes via `v128.and` + `i64x2.shr_u` before `i64x2.mul` + `i64x2.add` (no `extend_*` opcodes required), followed by an in-bounds scalar remainder tail.
  - `workload_mask_simd.wat` broadcasts `available : U32` via `i64x2.splat((u64(avail) << 32) | u64(avail))` and evaluates 4 `U32` masks per `v128.load` + `v128.and` + `i32x4.eq` + `i32x4.extract_lane`, with an in-bounds scalar tail.

### 2.2 SIMD Disable Flags & Unsupported Feature Rejection

| Engine | Disable SIMD Flag | Behavior Verified | Unsupported / Rejected Features |
|---|---|---|---|
| `wasmtime 52.0.1` | `-W simd=n -W relaxed-simd=n` | Accepts `wasm_int_v1`; rejects `wasm_simd128` (`SIMD support is not enabled`). `-W simd=n` alone errors because `relaxed-simd` defaults to enabled. | `-W relaxed-simd=n` rejects `i8x16.relaxed_swizzle` (`relaxed SIMD support is not enabled`); `-W threads=n -W shared-memory=n` rejects shared memory (`threads must be enabled for shared memories`). |
| `node v22.24.0` (V8) | **None available** | `--no-experimental-wasm-simd` rejected (`node: bad option`, exit 9). V8 ships SIMD128 unconditionally. | Tier 0B validator & receipt checks MUST reject `v128` opcodes under scalar `wasm_int_v1` receipts on Node/V8. |
| `wasm 3.0.0` (W3C) | **None available** | Implements WebAssembly 3.0 unconditionally; used strictly as a differential semantic oracle. | Does not enforce Wrela subset boundaries. |

### 2.3 Frozen Wave 3 Workload & Instrumentation Specification

- **`dot_u16` (`U16 × U16 -> U64` exact):** Benchmark lengths `[1024, 16384, 65536]`, edge lengths `[0, 1, 7, 8, 9, 37, 64, 256]`, Contract D SIMD subset only.
- **`feature_mask_batch` (`(required[j] & available) == required[j]`):** Single-request lengths `[1024, 16384, 65536, 262144]`; Level 3 matrix `H = 32` hosts × `J = 2,097,152` catalog rows (`8.00 MiB` catalog, `64.00 MiB` output); Wasm worker counts `[1, 2, 4]`, RV64 reference worker counts `[1, 2]`.
- **Mandatory Instrumentation:** `wall_ms`, per-worker CPU time via `/proc/thread-self/schedstat` (ns), per-worker scheduled CPU ID via `/proc/thread-self/stat` field 39, `cpu_overlap_ratio = sum(worker_cpu_ms) / wall_ms`, `/proc/self/smaps_rollup` (`Rss`, `Pss`, `Pss_Dirty`, `Private_Dirty`, `Shared_Clean`), `host_copied_input_bytes`, and exact profile/plan/artifact SHA-256 digests.

---

## 3. Private-Memory Wasm Framing & Isolation Feasibility Probe

### 3.1 Contract D Module & Driver Identity

- **Application (`framing_app.wasm`):**
  - Size: `636 B`, SHA-256: `f3d8e109352dc2f79ddda63abbef57531d989b7991cfc591ab357ac7a3357795`.
  - **100% import-free** (`imports: []`), no start function (`has_start: false`), zero active data segments (`active_data_segment_count: 0`), zero atomics (`atomic_opcode_count: 0`), zero `memory.grow` (`memory_grow_count: 0`), fixed bounded non-shared memory (`34` pages = `2,228,224 B`), exports **only** `memory` and `handle_frame(mode, in_len) -> i32`.
- **Fixed Frame Adapter (`frame_adapter.wasm`):**
  - Size: `842 B`, SHA-256: `465f1cca62fe909376c98deca1f92538a2d05486c24b533da5e5616e34c2673e`.
  - Imports **only** `wasi_snapshot_preview1.{fd_read, fd_write, proc_exit}` + `app.{memory, handle_frame}`; re-exports `app.memory` as `"memory"` for zero-extra-copy WASI I/O.
  - **Zero** filesystem, network, env, clock, or RNG capabilities; **zero** third-party Rust linkage into Tier 0/1.
- **Sandbox Launch:** `bwrap --unshare-all --cap-drop ALL --new-session --die-with-parent --clearenv --seccomp <fd>=3` + strict x86_64 seccomp-bpf allowlist (blocking `openat` write flags and all network syscalls `socket`/`connect`/`bind`/`listen`/`accept`) + `wasmtime run -C cache=n -C parallel-compilation=n -W simd=n -W relaxed-simd=n -W threads=n -W shared-memory=n -W multi-memory=n -W memory64=n -S inherit-network=n -S inherit-env=n -S tcp=n -S udp=n -S allow-ip-name-lookup=n --preload app=/tmp/app.wasm /tmp/adapter.wasm`.

### 3.2 Cross-Engine Parity & Latency Benchmarks (10 Warm Samples Each)

The **exact same `framing_app.wasm` bytes** matched byte-for-byte across Node/V8 (`bwrap + seccomp`), `wasmtime --preload` (`bwrap + seccomp`, both warm-resident and cold-per-call with every cold sample asserting full status, output length, SHA-256, state, and effect outputs), and W3C `wasm 3.0.0` (total W3C verification including full 1 MiB transform+checksum: `7115.20 ms`) on:
- Empty frame (`0 B`, FNV-1a checksum `25232284e49cf2cb`)
- 1 MiB frame (`1,048,576 B`, output SHA-256 `64e73750f6d6b9ba...`, checksum `252382bcf90d5e1f`)
- Bounded state round-trip (accepted transfer: state updated + 32 B reply + 32 B effect; rejected transfer: state untouched + 0 effects)

| Execution Path (all in `bwrap + seccomp`) | Empty Frame median (min–max) | 1 MiB Frame median (min–max) | State Round-Trip median (min–max) | Resident RSS |
|---|---:|---:|---:|---:|
| Node/V8 direct linear memory | **0.0009 ms** (0.0005–0.0029) | **1.6896 ms** (1.6768–1.8181) | **0.0010 ms** (0.0004–0.0073) | `69,904 kB` (68.3 MiB) |
| `wasmtime --preload` **warm-resident** | **0.0135 ms** (0.0124–0.0159) | **2.1688 ms** (2.1357–2.6952) | **0.0171 ms** (0.0152–0.0241) | **`26,112 kB`** (25.5 MiB) |
| `wasmtime --preload` **cold-per-call** | **12.9913 ms** (12.1758–13.6468) | **17.3737 ms** (15.9898–18.5385) | **12.6838 ms** (12.2648–13.2149) | — |

**Tracking-Target Analysis (2.0 ms 1 MiB framing overhead):**
- **Warm-resident `wasmtime --preload` passes the 2.0 ms framing overhead target cleanly:** total 1 MiB round-trip including guest byte-by-byte FNV-1a + XOR transform is **2.1688 ms**, of which **1.6896 ms** is guest execution + linear-memory copy (measured directly in Node/V8) and only **+0.4792 ms** is framed stdin/stdout pipe + WASI adapter overhead. Warm empty/state round-trips take **13.5–17.1 µs**.
- **Cold-per-call `bwrap + seccomp + wasmtime`** takes **12.99 ms** (empty) and **17.37 ms** (1 MiB) — dominated by process spawn + namespace setup + Cranelift compilation. Therefore, **PX-26 / PX-30 MUST use warm-resident persistent sandboxed `wasmtime --preload` worker processes** (one persistent process per isolated worker slot, cleanly torn down on trap/timeout/generation retire) rather than cold spawn-per-request.

---

## 4. Level 3 Shared-Regions Feasibility Probe (`shared_regions_v1`)

### 4.1 Driver Contract, Allowed Imports & Trust Scope

- **Host Driver:** Pinned `node v22.24.0` (`--no-liftoff`) running inside `bubblewrap 0.9.0` + strict x86_64 `seccomp-bpf` allowlist (zero network, zero writable `openat`, `io_uring_*` returning `ENOSYS` for clean libuv `epoll` fallback), using built-in `node:worker_threads`, one `WebAssembly.Memory({ initial: 1200, maximum: 1200, shared: true })` (75.0 MiB), and host-only `Atomics` start/completion barriers.
- **Allowed Guest Import (verified via binary section & instruction-stream parser):** Strictly **one** import: `env.memory` (`shared = true`, `initial == maximum == 1200`).
- **Forbidden Guest Features (verified via structural binary decoder):** Zero guest atomics (`0xfe` prefix), zero `memory.atomic.wait`/`notify`, zero `memory.grow` (`0x40` opcode, distinguished structurally from `0x40` void blocktypes), zero start function, zero active data segments (section 11), zero guest thread creation, zero ambient WASI/host callbacks.
- **Trust Scope & Assumptions:** In PX-37, Tier 0B Lean proves byte-level noninterference (every guest load stays in frozen `I` or local `S_i`, every guest store stays in exclusive disjoint `O_i` or `S_i`). The pinned host driver (hashed into `RuntimeId`) enforces fixed memory size, half-open region disjointness, generation fencing, host happens-before release/acquire barriers, and full writer quiescence/quarantine on failure. V8 JIT, Linux VM/futex, and `bwrap`/`seccomp` are explicit runtime assumptions outside Lean.

### 4.2 Frozen G3 / PX-37 Matrix Dimensions & Live Measurements

- **Frozen Matrix:** `H = 32` hosts × `J = 2,097,152` catalog rows, **8.00 MiB** frozen catalog `I` (`8,388,608 B` required masks + `128 B` host masks = `8,388,736 B`), **64.00 MiB** host-major output `O`, `rounds = 12` (805,306,368 total mask evaluations per run for sustained CPU overlap), `W ∈ {1, 2, 4}`.
- **Correctness:**
  - All **12/12** full-matrix runs (`{shared_regions_v1, private} × {wasm_int_v1, wasm_simd128} × {W=1,2,4}`) produced the **exact same 64 MiB output SHA-256** (`125c213e46847139cd09edd28544a22cd3e594d5700986425d038c1a268bbf7b`) and match count (`23,492,282`).
  - All **6/6** uneven-dimension runs (`H = 7`, `J = 1,031`, `W ∈ {1, 2, 4}`, scalar & SIMD) produced the **exact same output SHA-256** (`093b0600fbaa18e1...`, `2,595` matches).
- **Fresh Process per Cell:** Every row below ran in its own fresh `bwrap + seccomp` Node process so `/proc/self/smaps_rollup` has zero cross-run allocator carryover.

| Mode | Profile | `W` | Wall (ms) | Sum Worker CPU (ms) | Overlap (`CPU/Wall`) | Speedup vs `W=1` | Distinct CPUs | Input Copy | Live `Rss` (kB) | Live `Private_Dirty` (kB) | Backing Identity |
|---|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---|
| `shared_regions_v1` | `wasm_int_v1` | 1 | 697.3 | 696.0 | 1.00× | 1.00× | `[13]` (1) | **1× (8.0 MiB)** | 155,644 | 102,192 | Single SAB ✓ |
| `shared_regions_v1` | `wasm_int_v1` | 2 | **350.7** | 699.6 | **1.99×** | **1.99×** | `[0, 14]` (2) | **1× (8.0 MiB)** | 166,528 | 111,188 | Single SAB ✓ |
| `shared_regions_v1` | `wasm_int_v1` | 4 | **176.2** | 701.4 | **3.98×** | **3.96×** | `[0, 8, 19, 24]` (4) | **1× (8.0 MiB)** | **188,332** | **129,120** | Single SAB ✓ |
| `shared_regions_v1` | `wasm_simd128` | 1 | 459.3 | 458.3 | 1.00× | 1.00× (1.52× SIMD) | `[19]` (1) | **1× (8.0 MiB)** | 155,732 | 102,308 | Single SAB ✓ |
| `shared_regions_v1` | `wasm_simd128` | 2 | **231.9** | 462.2 | **1.99×** | **1.98×** | `[10, 27]` (2) | **1× (8.0 MiB)** | 166,780 | 111,408 | Single SAB ✓ |
| `shared_regions_v1` | `wasm_simd128` | 4 | **116.9** | 463.0 | **3.96×** | **3.93× (5.96× total)** | `[2, 10, 18, 27]` (4) | **1× (8.0 MiB)** | **188,820** | **129,608** | Single SAB ✓ |
| `private` | `wasm_int_v1` | 1 | 821.9 | 689.9 | 0.84× | 1.00× | `[10]` (1) | 1× (8.0 MiB) | 295,460 | 241,944 | Private |
| `private` | `wasm_int_v1` | 2 | 433.1 | 689.9 | 1.59× | 1.90× | `[4, 19]` (2) | 2× (16.0 MiB) | 323,248 | 267,860 | Private |
| `private` | `wasm_int_v1` | 4 | 226.9 | 692.6 | 3.05× | 3.62× | `[4, 11, 18, 27]` (4) | **4× (32.0 MiB)** | **443,116** | **383,840** | Private |
| `private` | `wasm_simd128` | 1 | 588.4 | 458.7 | 0.78× | 1.00× | `[27]` (1) | 1× (8.0 MiB) | 295,572 | 242,056 | Private |
| `private` | `wasm_simd128` | 2 | 319.4 | 458.3 | 1.43× | 1.84× | `[0, 19, 29]` (3) | 2× (16.0 MiB) | 323,520 | 268,128 | Private |
| `private` | `wasm_simd128` | 4 | 170.9 | 461.1 | 2.70× | 3.44× | `[6, 11, 19, 27]` (4) | **4× (32.0 MiB)** | **443,208** | **383,968** | Private |

**Memory & Throughput Breakdown (`W = 4`):**
- **Input copy scaling:** `shared_regions_v1` copies the 8.00 MiB catalog **1×** (`8,388,736 B`) regardless of `W = 1, 2, 4`, whereas `private` copies `W × 8.00 MiB` (`32.00 MiB` at `W = 4`, saving `24.00 MiB` of catalog backing directly).
- **End-to-end host RSS savings (`smaps_rollup`):** At `W = 4`, `shared_regions_v1` saves **`254,784 kB` (~248.8 MiB)** live `Rss` (`254,720 kB` `Private_Dirty`) on scalar and **`254,388 kB` (~248.4 MiB)** live `Rss` (`254,360 kB` `Private_Dirty`) on SIMD — reflecting elimination of BOTH redundant per-worker catalog copies (`+24 MiB` linear memory + `+32 MiB` structured-clone `workerData` buffers) AND per-worker output gather-copy buffers (`+64 MiB` output slices + V8 serialization buffers).
- **Throughput advantage:** Eliminating private output slice copying also makes `shared_regions_v1` **1.46× faster end-to-end** at `W = 4` SIMD (`116.9 ms` vs `170.9 ms` private).

### 4.3 Forced Cancellation & Teardown Proof

- Launched `W = 4` `shared_regions_v1` SIMD workers (`generation = 101`, `rounds = 200`); waited until all `4/4` workers entered active Wasm execution (`active_at_cancel = 4`, `completed_before_cancel = 0`).
- Invalidated generation (`101 -> 102`), invoked `worker.terminate()` on all 4 workers, and awaited full join:
  - **All 4/4 workers terminated & joined cleanly** in **`5.83 ms`** (`exit_codes: [1, 1, 1, 1]`).
  - **Publication gate rejected partial output** (`publishIfCommitted` saw `generation_mismatch_at_gate: true` and `incomplete_workers_at_gate: true` with `completed_after_cancel = 0`, returning `null` -> `partial_output_published: false`).
  - **Entire shared backing scrubbed and zero-verified before discard** (`scrubbed_bytes = 78,643,200` = 75.0 MiB, `non_zero_words_after_scrub = 0`, `backing_scrubbed_and_discarded: true`).
  - **Fresh generation recovery (`generation = 102`) succeeded** (`fresh_generation_recovery_ok: true`, verified single backing identity).

---

## 5. Verification Gate Summary

- `python3 scripts/px00_wasm_probes.py` on `wrela-aws-heavy`: **PASS** (exit `0`, `17.11s`, all assertions green).
- `python3 scripts/px00_wasm_probes.py --no-write` on `wrela-aws-heavy`: **PASS** (read-only verification mode leaves `docs/expansion/px00_feasibility.{json,md}` untouched).
- `python3 scripts/check_tcb_boundaries.py --strict`: **PASS** (0 violations; zero Tier 0/1 files modified).
