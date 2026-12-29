//! Tier 1 isolated Level 3 `shared_regions` WebAssembly execution runner
//! (`bwrap` + `seccomp-bpf` with `io_uring -> ENOSYS` + pinned `node --no-liftoff`).
//!
//! Strictly `#![forbid(unsafe_code)]` and zero third-party dependencies.
//! - Loads verified `.cas/` `MemoryMode::SharedRegions` (or `--memory-mode auto` private fallback)
//!   receipts strictly via `CasStore::select_and_load_verified_executable`, verifying 6-kernel
//!   quorum, `sandboxed == true`, `core_kernel_id`, `target_cone_id`, and `ExecutionPlanId` DAG.
//! - Embeds the audited host driver & worker scripts directly in Tier 1 source (covered by
//!   `RuntimeId`); never accepts user-supplied host scripts.
//! - Enforces ONE frozen `SharedArrayBuffer` input backing (`1x` catalog), post-spawn dynamic
//!   `Atomics` backing nonce verification across ALL active workers, per-worker disjoint
//!   output/scratch ranges, generation fencing, worker timeouts/quotas, forced cancellation
//!   with full 64 MiB zero-scrub, and `publishIfCommitted` barrier ensuring zero leaked output
//!   before join.

use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};
use std::{env, fmt};

use wrela_admit::cas::{
    CasStore, ExecutionPlanDescriptor, ExecutionPlanId, ExecutionPlanMode, HostCapabilities,
    MemoryMode, RegisteredTargetKind, SelectionConstraints, SharedRegionsContract,
    TargetDescriptor, TargetId, VerifiedExecutable, WASM_SHARED_REGIONS_DEFAULT_PAGES,
    WASM_SHARED_REGIONS_MAX_PAGES,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{BehaviorId, Digest, sha256};

pub const SHARED_REGIONS_SANDBOX_POLICY_LABEL: &str =
    "bwrap+seccomp-bpf+io_uring-enosys+node-no-liftoff-shared-regions";
pub const SHARED_REGIONS_DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);
pub const SHARED_REGIONS_MAX_STDOUT_BYTES: u64 = 32 * 1024 * 1024;
pub const SHARED_REGIONS_PAGE_SIZE: u64 = 65_536;
pub const EXPECTED_NODE_VERSION_DEFAULT: &str = "v22.24.0";

static SR_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

// Pure safe Rust Linux x86_64 seccomp-bpf constants.
const BPF_LD_W_ABS: u16 = 0x20;
const BPF_JMP_JEQ_K: u16 = 0x15;
const BPF_JMP_JSET_K: u16 = 0x45;
const BPF_RET_K: u16 = 0x06;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
const SECCOMP_RET_ERRNO_ENOSYS: u32 = 0x0005_0026; // ENOSYS = 38
const OPENAT_FORBIDDEN_WRITE_FLAGS: u32 = 0x0040_0643;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const NODE_AUDIT_ARCH: u32 = 0xc000_003e;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const NODE_OPENAT_NR: u32 = 257;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const NODE_IO_URING_ENOSYS: &[u32] = &[425, 426, 427];
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const NODE_SYSCALL_ALLOWLIST: &[u32] = &[
    0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 28, 32, 33,
    35, 39, 53, 56, 59, 60, 61, 63, 72, 79, 89, 99, 102, 104, 107, 108, 125, 131, 137, 138, 157,
    158, 186, 202, 204, 217, 218, 228, 229, 230, 231, 232, 233, 234, 254, 262, 267, 270, 271, 273,
    281, 290, 291, 292, 293, 294, 302, 318, 324, 330, 331, 332, 334, 435,
];

fn push_bpf(buf: &mut Vec<u8>, code: u16, jt: u8, jf: u8, k: u32) {
    buf.extend_from_slice(&code.to_le_bytes());
    buf.push(jt);
    buf.push(jf);
    buf.extend_from_slice(&k.to_le_bytes());
}

/// Builds the pure safe Rust Linux x86_64 `seccomp-bpf` filter for the isolated
/// Node/V8 Level 3 `shared_regions` sandbox:
/// - Exact architecture (`AUDIT_ARCH_X86_64`),
/// - Read-only `openat` only (kills process on any write/create/trunc/append flag),
/// - `io_uring_setup(425)`, `io_uring_enter(426)`, `io_uring_register(427)` -> `ENOSYS`,
/// - Strict syscall allowlist blocking network sockets, writes, ptrace, and execveat.
pub fn build_node_shared_regions_seccomp_bpf() -> Result<Vec<u8>, SharedRegionsError> {
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        Err(SharedRegionsError::HostUnsupported(
            "isolated shared_regions seccomp-bpf sandbox requires Linux x86_64".into(),
        ))
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let allow = NODE_SYSCALL_ALLOWLIST;
        let enosys = NODE_IO_URING_ENOSYS;
        let mut bpf = Vec::with_capacity((allow.len() + enosys.len() + 16) * 8);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 4);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 1, 0, NODE_AUDIT_ARCH);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 0);
        // openat(257): allow read-only opens only.
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 6, NODE_OPENAT_NR);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 36);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 3, 0);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 32);
        push_bpf(&mut bpf, BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        let m = enosys.len();
        let n = allow.len();
        for (i, &nr) in enosys.iter().enumerate() {
            let jump = u8::try_from(m + n + 1 - i).map_err(|_| {
                SharedRegionsError::HostUnsupported("seccomp enosys jump overflow".into())
            })?;
            push_bpf(&mut bpf, BPF_JMP_JEQ_K, jump, 0, nr);
        }
        for (j, &nr) in allow.iter().enumerate() {
            let jump = u8::try_from(n - j).map_err(|_| {
                SharedRegionsError::HostUnsupported("seccomp allow jump overflow".into())
            })?;
            push_bpf(&mut bpf, BPF_JMP_JEQ_K, jump, 0, nr);
        }
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ERRNO_ENOSYS);
        Ok(bpf)
    }
}

/// Pinned Tier 1 Level 3 worker script (covered by `RuntimeId`; zero untrusted host scripts).
pub const PINNED_L3_WORKER_JS: &str = r#"
import fs from "node:fs";
import { parentPort, workerData } from "node:worker_threads";
import { performance } from "node:perf_hooks";

function readThreadMetrics() {
  const statRaw = fs.readFileSync("/proc/thread-self/stat", "utf8");
  const tid = Number(statRaw.slice(0, statRaw.indexOf(" ")));
  const afterComm = statRaw.slice(statRaw.lastIndexOf(")") + 2).split(" ");
  const processor = Number(afterComm[36]);
  const utimeTicks = Number(afterComm[11]);
  const stimeTicks = Number(afterComm[12]);
  let schedCpuNs = null;
  try {
    const schedRaw = fs.readFileSync("/proc/thread-self/schedstat", "utf8").trim().split(/\s+/);
    schedCpuNs = Number(schedRaw[0]);
  } catch {
    schedCpuNs = null;
  }
  return { tid, processor, utimeTicks, stimeTicks, schedCpuNs };
}

const {
  mode,
  workerIndex,
  wasmBytes,
  memory,
  controlSab,
  expectedGeneration,
  sentinelOffset,
  layout,
  privateAvail,
  privateCatalog,
  simulateStaleGen,
  simulateFailJoin,
} = workerData;

const ctrl = new Int32Array(controlSab);
const mod = new WebAssembly.Module(wasmBytes);

let inst;
let workerCopiedInputBytes = 0;

if (mode === "shared_regions") {
  const imports = WebAssembly.Module.imports(mod);
  if (
    imports.length !== 1 ||
    imports[0].module !== "env" ||
    imports[0].name !== "memory" ||
    imports[0].kind !== "memory"
  ) {
    throw new Error(`Level 3 import contract violated: ${JSON.stringify(imports)}`);
  }
  inst = new WebAssembly.Instance(mod, { env: { memory } });
  workerCopiedInputBytes = 0;
} else {
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) {
    throw new Error(`Private module must be import-free, got ${JSON.stringify(imports)}`);
  }
  inst = new WebAssembly.Instance(mod, {});
  const privMem = inst.exports.memory;
  const u32 = new Uint32Array(privMem.buffer);
  u32.set(privateAvail, layout.availPtr >>> 2);
  u32.set(privateCatalog, layout.reqPtr >>> 2);
  workerCopiedInputBytes = privateAvail.byteLength + privateCatalog.byteLength;
}

Atomics.add(ctrl, 0, 1);
Atomics.notify(ctrl, 0);
while (Atomics.load(ctrl, 1) === 0) {
  Atomics.wait(ctrl, 1, 0);
}

let backingIdentityOk = false;
let observedDynamicNonce = 0;
if (mode === "shared_regions") {
  const expectedNonce = Atomics.load(ctrl, 6);
  const sharedI32 = new Int32Array(memory.buffer);
  observedDynamicNonce = Atomics.load(sharedI32, sentinelOffset >>> 2);
  backingIdentityOk =
    expectedNonce !== 0 &&
    observedDynamicNonce === expectedNonce &&
    memory.buffer instanceof SharedArrayBuffer;
}

if (Atomics.load(ctrl, 4) !== expectedGeneration) {
  parentPort.postMessage({ workerIndex, aborted: true, reason: "stale_generation" });
  process.exit(0);
}

Atomics.add(ctrl, 3, 1);
Atomics.notify(ctrl, 3);

if (simulateFailJoin && workerIndex === 0) {
  throw new Error("simulated worker failure before join");
}

const mBefore = readThreadMetrics();
const t0 = performance.now();

let totalMatches = 0n;
for (let r = 0; r < layout.rounds; r++) {
  totalMatches = BigInt(inst.exports.run_slice(
    layout.availPtr,
    layout.reqPtr,
    layout.outBase,
    layout.scratchPtr,
    layout.hStart,
    layout.hEnd,
    layout.numRows
  ));
}

const t1 = performance.now();
const mAfter = readThreadMetrics();

const cpuMs =
  mBefore.schedCpuNs !== null && mAfter.schedCpuNs !== null
    ? (mAfter.schedCpuNs - mBefore.schedCpuNs) / 1e6
    : (mAfter.utimeTicks - mBefore.utimeTicks + (mAfter.stimeTicks - mBefore.stimeTicks)) * 10;

let privateOutSlice = null;
if (mode === "private") {
  const rowsCount = layout.hEnd - layout.hStart;
  const outStart = layout.outBase + layout.hStart * layout.numRows;
  const outBytesLen = rowsCount * layout.numRows;
  privateOutSlice = new Uint8Array(inst.exports.memory.buffer, outStart, outBytesLen).slice();
}

const reportedGen = simulateStaleGen && workerIndex === 0 ? expectedGeneration - 1 : expectedGeneration;
if (reportedGen === Atomics.load(ctrl, 4)) {
  Atomics.add(ctrl, 2, 1);
  Atomics.notify(ctrl, 2);
}

parentPort.postMessage({
  workerIndex,
  mode,
  generation: reportedGen,
  tid: mBefore.tid,
  cpu_before: mBefore.processor,
  cpu_after: mAfter.processor,
  cpu_ms: cpuMs,
  wall_ms: t1 - t0,
  total_matches: totalMatches.toString(),
  backing_identity_ok: backingIdentityOk,
  observed_dynamic_nonce: observedDynamicNonce,
  worker_copied_input_bytes: workerCopiedInputBytes,
  private_out_slice: privateOutSlice,
});

while (Atomics.load(ctrl, 5) === 0) {
  Atomics.wait(ctrl, 5, 0);
}
"#;

/// Pinned Tier 1 Level 3 driver script (covered by `RuntimeId`; zero untrusted host scripts).
pub const PINNED_L3_DRIVER_JS: &str = r#"
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { Worker } from "node:worker_threads";
import { performance } from "node:perf_hooks";

const WORKER_SCRIPT = path.resolve(path.dirname(new URL(import.meta.url).pathname), "worker.mjs");
const PAGE_SIZE = 65536;

function alignUp4(n) {
  return (n + 3) & ~3;
}

function makeDynamicNonce(generation) {
  const rnd = crypto.randomBytes(4).readInt32LE(0);
  return ((rnd ^ Math.imul(generation, 0x9e3779b1)) | 1) | 0;
}

function readSmapsRollup() {
  try {
    const txt = fs.readFileSync("/proc/self/smaps_rollup", "utf8");
    const out = {};
    for (const line of txt.split("\n")) {
      const m = /^([A-Za-z_]+):\s+(\d+)\s+kB/.exec(line);
      if (m) out[m[1]] = Number(m[2]);
    }
    return out;
  } catch {
    return {};
  }
}

function computeLayout(H, J, W, totalMemBytes) {
  const availPtr = 0;
  const reqPtr = 4 * H;
  const outBase = 4 * H + 4 * J;
  const scratchBase = alignUp4(outBase + H * J);
  const totalBytes = scratchBase + 4 * H;
  if (totalBytes + 4 > totalMemBytes) {
    throw new Error(`Layout (${totalBytes} bytes) exceeds shared memory (${totalMemBytes})`);
  }
  const base = Math.floor(H / W);
  const rem = H % W;
  const slices = [];
  let cur = 0;
  for (let i = 0; i < W; i++) {
    const len = base + (i < rem ? 1 : 0);
    slices.push({ hStart: cur, hEnd: cur + len, scratchPtr: scratchBase + 4 * cur });
    cur += len;
  }
  return { availPtr, reqPtr, outBase, scratchBase, totalBytes, slices };
}

function publishIfCommitted(currentGen, expectedGen, completedWorkers, workerCount, outSlice) {
  if (currentGen !== expectedGen || completedWorkers !== workerCount) {
    return null;
  }
  return outSlice;
}

function readAllStdin() {
  const chunks = [];
  const buf = Buffer.alloc(65536);
  for (;;) {
    let n = 0;
    try {
      n = fs.readSync(0, buf, 0, buf.length, null);
    } catch (e) {
      if (e.code === "EAGAIN") continue;
      throw e;
    }
    if (n === 0) break;
    chunks.push(Buffer.from(buf.subarray(0, n)));
  }
  return Buffer.concat(chunks);
}

async function runNormal(reqObj, wasmBytes, avail, req) {
  const { mode, pages, W, rounds, generation, simulate_stale_gen, simulate_fail_join } = reqObj;
  const H = avail.length;
  const J = req.length;
  const totalMemBytes = pages * PAGE_SIZE;
  const sentinelOffset = totalMemBytes - 4;
  const sentinelI32 = sentinelOffset >>> 2;
  const matLayout = computeLayout(H, J, W, totalMemBytes);

  const controlSab = new SharedArrayBuffer(32);
  const ctrl = new Int32Array(controlSab);
  Atomics.store(ctrl, 4, generation);
  Atomics.store(ctrl, 6, 0);

  const smapsBefore = readSmapsRollup();
  let sharedMem = null;
  let hostCopiedInputBytes = 0;
  const workers = [];
  const exitPromises = [];
  let dynamicNonce = 0;
  let completedCleanly = false;
  let publishedHex = null;

  try {
    if (mode === "shared_regions") {
      sharedMem = new WebAssembly.Memory({ initial: pages, maximum: pages, shared: true });
      const u32 = new Uint32Array(sharedMem.buffer);
      u32.set(avail, matLayout.availPtr >>> 2);
      u32.set(req, matLayout.reqPtr >>> 2);
      Atomics.store(new Int32Array(sharedMem.buffer), sentinelI32, 0);
      hostCopiedInputBytes = avail.byteLength + req.byteLength;
    }

    const msgPromises = [];
    for (let i = 0; i < W; i++) {
      const s = matLayout.slices[i];
      const w = new Worker(WORKER_SCRIPT, {
        workerData: {
          mode,
          workerIndex: i,
          wasmBytes,
          memory: sharedMem,
          controlSab,
          expectedGeneration: generation,
          sentinelOffset,
          layout: {
            availPtr: matLayout.availPtr,
            reqPtr: matLayout.reqPtr,
            outBase: matLayout.outBase,
            scratchPtr: s.scratchPtr,
            hStart: s.hStart,
            hEnd: s.hEnd,
            numRows: J,
            rounds,
          },
          privateAvail: mode === "private" ? avail : null,
          privateCatalog: mode === "private" ? req : null,
          simulateStaleGen: Boolean(simulate_stale_gen),
          simulateFailJoin: Boolean(simulate_fail_join),
        },
      });
      workers.push(w);
      exitPromises.push(new Promise((resolve) => w.once("exit", () => resolve())));
      msgPromises.push(
        new Promise((resolve, reject) => {
          w.once("message", resolve);
          w.once("error", reject);
        })
      );
    }

    while (Atomics.load(ctrl, 0) < W) {
      Atomics.wait(ctrl, 0, Atomics.load(ctrl, 0), 5);
    }

    if (mode === "shared_regions") {
      dynamicNonce = makeDynamicNonce(generation);
      Atomics.store(new Int32Array(sharedMem.buffer), sentinelI32, dynamicNonce);
      Atomics.store(ctrl, 6, dynamicNonce);
    }

    const tWall0 = performance.now();
    Atomics.store(ctrl, 1, 1);
    Atomics.notify(ctrl, 1);

    const results = await Promise.all(msgPromises);
    const tWall1 = performance.now();

    const smapsPeak = readSmapsRollup();
    Atomics.store(ctrl, 5, 1);
    Atomics.notify(ctrl, 5);
    await Promise.all(exitPromises);

    // Check every worker generation & backing identity BEFORE publishIfCommitted
    const validCompleted = results.filter((r) => !r.aborted && r.generation === generation).length;
    const currentGen = Atomics.load(ctrl, 4);

    let outBytes = new Uint8Array(H * J);
    if (mode === "shared_regions") {
      outBytes.set(new Uint8Array(sharedMem.buffer, matLayout.outBase, H * J));
    } else {
      for (const r of results) {
        const s = matLayout.slices[r.workerIndex];
        if (r.private_out_slice) {
          outBytes.set(r.private_out_slice, s.hStart * J);
        }
      }
    }

    const published = publishIfCommitted(currentGen, generation, validCompleted, W, outBytes);
    if (published === null) {
      return {
        status: "REJECTED_BEFORE_PUBLISH",
        reason: validCompleted !== W ? "stale_generation_or_incomplete_join" : "generation_mismatch",
        published_output_hex: null,
        valid_completed: validCompleted,
        expected_workers: W,
      };
    }

    let scrubbedBytes = 0;
    let nonZeroAfterScrub = 0;
    if (sharedMem !== null) {
      const allU8 = new Uint8Array(sharedMem.buffer);
      allU8.fill(0);
      scrubbedBytes = allU8.byteLength;
      const allU32 = new Uint32Array(sharedMem.buffer);
      for (let k = 0; k < allU32.length; k++) {
        if (allU32[k] !== 0) nonZeroAfterScrub++;
      }
    }
    const smapsAfter = readSmapsRollup();
    completedCleanly = true;
    publishedHex = Buffer.from(published).toString("hex");

    const sumCpuMs = results.reduce((acc, r) => acc + r.cpu_ms, 0);
    const wallMs = Math.max(tWall1 - tWall0, 0.001);
    const totalMatches = results.reduce((acc, r) => acc + Number(r.total_matches), 0);
    const workerCopied = results.reduce((acc, r) => acc + r.worker_copied_input_bytes, 0);
    const totalInputCopied = hostCopiedInputBytes + workerCopied;
    const catalogBytes = avail.byteLength + req.byteLength;
    const backingOk =
      mode === "shared_regions"
        ? results.every((r) => r.backing_identity_ok && r.observed_dynamic_nonce === dynamicNonce)
        : false;
    const distinctCpus = new Set();
    for (const r of results) {
      distinctCpus.add(r.cpu_before);
      distinctCpus.add(r.cpu_after);
    }

    return {
      status: "OK",
      mode,
      H,
      J,
      W,
      generation,
      dynamic_nonce: dynamicNonce,
      backing_identity_all_ok: backingOk,
      input_copy_multiplier_milli: catalogBytes > 0 ? Math.round((totalInputCopied * 1000) / catalogBytes) : 1000,
      total_input_copied_bytes: totalInputCopied,
      total_matches: totalMatches,
      wall_us: Math.max(1, Math.round(wallMs * 1000)),
      sum_worker_cpu_us: Math.round(sumCpuMs * 1000),
      cpu_overlap_milli: Math.round((sumCpuMs * 1000) / wallMs),
      distinct_cpu_count: distinctCpus.size,
      scrubbed_bytes: scrubbedBytes,
      non_zero_words_after_scrub: nonZeroAfterScrub,
      smaps_before_pss_kb: smapsBefore.Pss ?? 0,
      smaps_peak_pss_kb: smapsPeak.Pss ?? 0,
      smaps_after_pss_kb: smapsAfter.Pss ?? 0,
      smaps_peak_rss_kb: smapsPeak.Rss ?? 0,
      output_sha256: crypto.createHash("sha256").update(published).digest("hex"),
      published_output_hex: publishedHex,
    };
  } finally {
    if (!completedCleanly) {
      Atomics.add(ctrl, 4, 1);
      Atomics.store(ctrl, 1, 1);
      Atomics.notify(ctrl, 1);
      Atomics.store(ctrl, 5, 1);
      Atomics.notify(ctrl, 5);
      await Promise.allSettled(workers.map((w) => w.terminate()));
      await Promise.allSettled(exitPromises);
      if (sharedMem !== null) {
        new Uint8Array(sharedMem.buffer).fill(0);
      }
    }
  }
}

async function runForcedCancel(reqObj, wasmBytes, avail, req) {
  const { pages, W, generation } = reqObj;
  const H = avail.length;
  const J = req.length;
  const totalMemBytes = pages * PAGE_SIZE;
  const sentinelOffset = totalMemBytes - 4;
  const sentinelI32 = sentinelOffset >>> 2;
  const matLayout = computeLayout(H, J, W, totalMemBytes);

  const sharedMem = new WebAssembly.Memory({ initial: pages, maximum: pages, shared: true });
  const u32 = new Uint32Array(sharedMem.buffer);
  u32.set(avail, matLayout.availPtr >>> 2);
  u32.set(req, matLayout.reqPtr >>> 2);
  Atomics.store(new Int32Array(sharedMem.buffer), sentinelI32, 0);

  const controlSab = new SharedArrayBuffer(32);
  const ctrl = new Int32Array(controlSab);
  Atomics.store(ctrl, 4, generation);
  Atomics.store(ctrl, 6, 0);

  const workers = [];
  const exitPromises = [];
  for (let i = 0; i < W; i++) {
    const s = matLayout.slices[i];
    const w = new Worker(WORKER_SCRIPT, {
      workerData: {
        mode: "shared_regions",
        workerIndex: i,
        wasmBytes,
        memory: sharedMem,
        controlSab,
        expectedGeneration: generation,
        sentinelOffset,
        layout: {
          availPtr: matLayout.availPtr,
          reqPtr: matLayout.reqPtr,
          outBase: matLayout.outBase,
          scratchPtr: s.scratchPtr,
          hStart: s.hStart,
          hEnd: s.hEnd,
          numRows: J,
          rounds: 200,
        },
        privateAvail: null,
        privateCatalog: null,
        simulateStaleGen: false,
        simulateFailJoin: false,
      },
    });
    workers.push(w);
    exitPromises.push(new Promise((resolve) => w.once("exit", () => resolve())));
  }

  while (Atomics.load(ctrl, 0) < W) {
    Atomics.wait(ctrl, 0, Atomics.load(ctrl, 0), 5);
  }
  const nonce = makeDynamicNonce(generation);
  Atomics.store(new Int32Array(sharedMem.buffer), sentinelI32, nonce);
  Atomics.store(ctrl, 6, nonce);
  Atomics.store(ctrl, 1, 1);
  Atomics.notify(ctrl, 1);

  const waitStart = performance.now();
  while (Atomics.load(ctrl, 3) < 1 && performance.now() - waitStart < 1000) {
    Atomics.wait(ctrl, 3, 0, 5);
  }

  // Trigger forced cancellation: invalidate generation and terminate ALL workers.
  Atomics.add(ctrl, 4, 1);
  Atomics.store(ctrl, 5, 1);
  Atomics.notify(ctrl, 5);
  await Promise.allSettled(workers.map((w) => w.terminate()));
  await Promise.allSettled(exitPromises);

  const published = publishIfCommitted(
    Atomics.load(ctrl, 4),
    generation,
    Atomics.load(ctrl, 2),
    W,
    new Uint8Array(sharedMem.buffer, matLayout.outBase, H * J)
  );

  // Full zero-scrub of entire 64 MiB shared backing.
  const allU8 = new Uint8Array(sharedMem.buffer);
  allU8.fill(0);
  const allU32 = new Uint32Array(sharedMem.buffer);
  let nonZeroWords = 0;
  for (let k = 0; k < allU32.length; k++) {
    if (allU32[k] !== 0) nonZeroWords++;
  }

  return {
    status: "CANCELLED_AND_SCRUBBED",
    workers_joined: true,
    partial_output_published: published !== null,
    generation_invalidated: Atomics.load(ctrl, 4) === generation + 1,
    scrubbed_bytes: allU8.byteLength,
    non_zero_words_after_scrub: nonZeroWords,
  };
}

async function main() {
  const raw = readAllStdin();
  const nl = raw.indexOf(0x0a);
  if (nl < 0) throw new Error("missing JSON header line on stdin");
  const reqObj = JSON.parse(raw.subarray(0, nl).toString("utf8"));
  const binPayload = raw.subarray(nl + 1);
  const availBytes = reqObj.H * 4;
  const reqBytes = reqObj.J * 4;
  if (binPayload.byteLength !== availBytes + reqBytes) {
    throw new Error(`binary payload size mismatch: got ${binPayload.byteLength}, expected ${availBytes + reqBytes}`);
  }
  const avail = new Uint32Array(reqObj.H);
  for (let h = 0; h < reqObj.H; h++) avail[h] = binPayload.readUInt32LE(h * 4);
  const req = new Uint32Array(reqObj.J);
  for (let j = 0; j < reqObj.J; j++) req[j] = binPayload.readUInt32LE(availBytes + j * 4);

  const wasmBytes = fs.readFileSync("/tmp/worker.wasm");
  const out = reqObj.forced_cancel
    ? await runForcedCancel(reqObj, wasmBytes, avail, req)
    : await runNormal(reqObj, wasmBytes, avail, req);
  process.stdout.write(JSON.stringify(out) + "\n");
}

main().catch((err) => {
  process.stdout.write(JSON.stringify({ status: "ERROR", error: String(err && err.message ? err.message : err) }) + "\n");
  process.exit(1);
});
"#;

pub fn pinned_driver_sha256() -> Digest {
    sha256(PINNED_L3_DRIVER_JS.as_bytes())
}

pub fn pinned_worker_sha256() -> Digest {
    sha256(PINNED_L3_WORKER_JS.as_bytes())
}

/// Requested memory mode policy exposed via `--memory-mode auto|private|shared_regions`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MemoryModePolicy {
    #[default]
    Auto,
    Private,
    SharedRegions,
}

impl MemoryModePolicy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Private => "private",
            Self::SharedRegions => "shared_regions",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "auto" => Ok(Self::Auto),
            "private" => Ok(Self::Private),
            "shared_regions" => Ok(Self::SharedRegions),
            other => Err(format!(
                "unsupported --memory-mode '{other}' (expected 'auto', 'private', or 'shared_regions')"
            )),
        }
    }
}

/// Checked half-open physical byte region `[base, base + len)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckedByteRegion {
    pub base: u64,
    pub len: u64,
}

impl CheckedByteRegion {
    pub fn end(self) -> Option<u64> {
        self.base.checked_add(self.len)
    }

    pub fn disjoint(self, other: Self) -> bool {
        if self.len == 0 || other.len == 0 {
            return true;
        }
        match (self.end(), other.end()) {
            (Some(ae), Some(be)) => ae <= other.base || be <= self.base,
            _ => false,
        }
    }
}

/// Checked per-worker slice layout computed before spawning any sandboxed worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckedWorkerSlice {
    pub worker_index: u32,
    pub h_start: u32,
    pub h_end: u32,
    pub output_region: CheckedByteRegion,
    pub scratch_region: CheckedByteRegion,
}

/// Checked Level 3 matrix shared-memory layout (exact checked `u64` arithmetic; rejects
/// 32-bit wraparound, overlapping regions, zero workers, and memory limit violations).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedMatrixSharedLayout {
    pub hosts: u32,
    pub catalog_rows: u32,
    pub workers: u32,
    pub pages: u32,
    pub mem_bytes: u64,
    pub input_region: CheckedByteRegion,
    pub slices: Vec<CheckedWorkerSlice>,
    pub total_used_bytes: u64,
}

/// Compute and verify the exact Level 3 matrix layout using checked arithmetic.
/// Guarantees zero integer wrap, pairwise disjoint regions (`I`, `O_i`, `S_i`), and exact
/// contiguous coverage of `[0, hosts)` (including uneven splits and empty surplus workers).
pub fn compute_checked_matrix_layout(
    hosts: u32,
    catalog_rows: u32,
    workers: u32,
    pages: u32,
) -> Result<CheckedMatrixSharedLayout, SharedRegionsError> {
    if workers == 0 {
        return Err(SharedRegionsError::InvalidLayout(
            "worker count must be >= 1".into(),
        ));
    }
    if pages == 0 || pages > WASM_SHARED_REGIONS_MAX_PAGES {
        return Err(SharedRegionsError::InvalidLayout(format!(
            "shared pages ({pages}) outside 1..={WASM_SHARED_REGIONS_MAX_PAGES}"
        )));
    }
    let mem_bytes = (pages as u64)
        .checked_mul(SHARED_REGIONS_PAGE_SIZE)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("mem_bytes overflow".into()))?;
    let h64 = hosts as u64;
    let j64 = catalog_rows as u64;
    let avail_bytes = h64
        .checked_mul(4)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("avail_bytes overflow".into()))?;
    let req_bytes = j64
        .checked_mul(4)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("req_bytes overflow".into()))?;
    let out_base = avail_bytes
        .checked_add(req_bytes)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("out_base overflow".into()))?;
    let total_out_bytes = h64
        .checked_mul(j64)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("output matrix size overflow".into()))?;
    let out_end = out_base
        .checked_add(total_out_bytes)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("output end overflow".into()))?;
    let scratch_base = out_end
        .checked_add(3)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("scratch align overflow".into()))?
        & !3u64;
    let total_used_bytes = scratch_base
        .checked_add(avail_bytes)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("total layout size overflow".into()))?;
    // Reserve trailing 4-byte sentinel slot inside shared linear memory, and reject any 32-bit wrap.
    let needed_with_sentinel = total_used_bytes
        .checked_add(4)
        .ok_or_else(|| SharedRegionsError::InvalidLayout("sentinel offset overflow".into()))?;
    if needed_with_sentinel > mem_bytes || needed_with_sentinel >= (1u64 << 32) {
        return Err(SharedRegionsError::InvalidLayout(format!(
            "matrix layout ({needed_with_sentinel} bytes) exceeds shared linear memory ({mem_bytes} bytes) or 32-bit address space"
        )));
    }

    let input_region = CheckedByteRegion {
        base: 0,
        len: out_base,
    };
    let base_rows = hosts / workers;
    let rem_rows = hosts % workers;
    let mut slices = Vec::with_capacity(workers as usize);
    let mut cur: u32 = 0;
    for i in 0..workers {
        let rows = base_rows + u32::from(i < rem_rows);
        let h_start = cur;
        let h_end = cur
            .checked_add(rows)
            .ok_or_else(|| SharedRegionsError::InvalidLayout("host slice end overflow".into()))?;
        cur = h_end;
        let out_off = out_base
            .checked_add((h_start as u64).saturating_mul(j64))
            .ok_or_else(|| {
                SharedRegionsError::InvalidLayout("worker output base overflow".into())
            })?;
        let out_len = (rows as u64).checked_mul(j64).ok_or_else(|| {
            SharedRegionsError::InvalidLayout("worker output len overflow".into())
        })?;
        let scr_off = scratch_base
            .checked_add((h_start as u64).saturating_mul(4))
            .ok_or_else(|| {
                SharedRegionsError::InvalidLayout("worker scratch base overflow".into())
            })?;
        let scr_len = (rows as u64).saturating_mul(4);
        slices.push(CheckedWorkerSlice {
            worker_index: i,
            h_start,
            h_end,
            output_region: CheckedByteRegion {
                base: out_off,
                len: out_len,
            },
            scratch_region: CheckedByteRegion {
                base: scr_off,
                len: scr_len,
            },
        });
    }
    if cur != hosts {
        return Err(SharedRegionsError::InvalidLayout(format!(
            "incomplete host coverage: covered {cur} != {hosts}"
        )));
    }

    // Explicitly verify pairwise disjointness across I, O_i, S_i before launch.
    let mut regions = Vec::with_capacity(1 + slices.len() * 2);
    regions.push(input_region);
    for s in &slices {
        regions.push(s.output_region);
        regions.push(s.scratch_region);
    }
    for a in 0..regions.len() {
        let ra = regions[a];
        if ra.end().is_none_or(|e| e > total_used_bytes) {
            return Err(SharedRegionsError::InvalidLayout(
                "region exceeds total_used_bytes".into(),
            ));
        }
        for rb in &regions[(a + 1)..] {
            if !ra.disjoint(*rb) {
                return Err(SharedRegionsError::InvalidLayout(
                    "overlapping shared regions detected pre-launch".into(),
                ));
            }
        }
    }

    Ok(CheckedMatrixSharedLayout {
        hosts,
        catalog_rows,
        workers,
        pages,
        mem_bytes,
        input_region,
        slices,
        total_used_bytes,
    })
}

/// Fail-closed configuration for Tier 1 Level 3 `shared_regions` execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedRegionsLaunchConfig {
    pub memory_mode: MemoryModePolicy,
    pub target_name: Option<String>,
    pub target_id: Option<TargetId>,
    pub execution_plan_id: Option<ExecutionPlanId>,
    pub receipt_id: Option<Digest>,
    pub host_supports_shared_regions: bool,
    pub host_supports_simd128: bool,
    pub max_workers: u32,
    pub max_mem_bytes: Option<u64>,
    pub call_timeout: Duration,
    pub node_bin: Option<PathBuf>,
    pub bwrap_bin: Option<PathBuf>,
    pub expected_node_version: Option<String>,
}

impl Default for SharedRegionsLaunchConfig {
    fn default() -> Self {
        Self {
            memory_mode: MemoryModePolicy::Auto,
            target_name: None,
            target_id: None,
            execution_plan_id: None,
            receipt_id: None,
            host_supports_shared_regions: true,
            host_supports_simd128: true,
            max_workers: 4,
            max_mem_bytes: None,
            call_timeout: SHARED_REGIONS_DEFAULT_TIMEOUT,
            node_bin: None,
            bwrap_bin: None,
            expected_node_version: Some(EXPECTED_NODE_VERSION_DEFAULT.into()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SharedRegionsError {
    HostUnsupported(String),
    SelectionFailed(String),
    ContractViolation(String),
    InvalidLayout(String),
    StaleGeneration {
        expected_gt: u64,
        got: u64,
    },
    Quarantined(String),
    WorkerQuotaExceeded {
        requested: u32,
        min_allowed: u32,
        max_allowed: u32,
    },
    Timeout {
        timeout_ms: u64,
    },
    JoinRejected(String),
    SandboxIo(String),
}

impl fmt::Display for SharedRegionsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::HostUnsupported(m) => write!(f, "host does not support shared_regions: {m}"),
            Self::SelectionFailed(m) => write!(f, "verified candidate selection failed: {m}"),
            Self::ContractViolation(m) => write!(f, "shared_regions contract violation: {m}"),
            Self::InvalidLayout(m) => write!(f, "invalid shared_regions layout: {m}"),
            Self::StaleGeneration { expected_gt, got } => {
                write!(
                    f,
                    "stale generation rejected: got {got}, require > {expected_gt}"
                )
            }
            Self::Quarantined(m) => write!(f, "shared_regions runner quarantined: {m}"),
            Self::WorkerQuotaExceeded {
                requested,
                min_allowed,
                max_allowed,
            } => write!(
                f,
                "worker count {requested} outside permitted range [{min_allowed}, {max_allowed}]"
            ),
            Self::Timeout { timeout_ms } => {
                write!(
                    f,
                    "shared_regions execution timed out after {timeout_ms} ms"
                )
            }
            Self::JoinRejected(m) => {
                write!(
                    f,
                    "shared_regions join rejected (zero output published): {m}"
                )
            }
            Self::SandboxIo(m) => write!(f, "shared_regions sandbox I/O failure: {m}"),
        }
    }
}

impl std::error::Error for SharedRegionsError {}

/// Verified run evidence returned by `SharedRegionsRunner::execute_matrix`.
#[derive(Debug, Clone, PartialEq)]
pub struct SharedRegionsRunReport {
    pub receipt_id: Digest,
    pub target_id: TargetId,
    pub execution_plan_id: ExecutionPlanId,
    pub isa_profile: String,
    pub requested_memory_mode: MemoryModePolicy,
    pub selected_memory_mode: MemoryMode,
    pub memory_mode_reason: String,
    pub hosts: u32,
    pub catalog_rows: u32,
    pub workers: u32,
    pub generation: u64,
    pub dynamic_nonce: i64,
    pub backing_identity_all_ok: bool,
    pub input_copy_multiplier: f64,
    pub total_input_copied_bytes: u64,
    pub total_matches: u64,
    pub wall_ms: f64,
    pub sum_worker_cpu_ms: f64,
    pub cpu_overlap_ratio: f64,
    pub distinct_cpu_count: u64,
    pub scrubbed_bytes: u64,
    pub non_zero_words_after_scrub: u64,
    pub smaps_peak_pss_kb: u64,
    pub smaps_peak_rss_kb: u64,
    pub output_bytes: Vec<u8>,
    pub output_sha256: String,
    pub driver_sha256: Digest,
    pub worker_sha256: Digest,
    pub sandbox_policy: &'static str,
}

/// Verified forced-cancellation & 64 MiB zero-scrub evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForcedCancelReport {
    pub workers_joined: bool,
    pub partial_output_published: bool,
    pub generation_invalidated: bool,
    pub scrubbed_bytes: u64,
    pub non_zero_words_after_scrub: u64,
}

fn find_exe_on_path(name: &str) -> Option<PathBuf> {
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    for fallback in [
        format!("/usr/bin/{name}"),
        format!("/usr/local/bin/{name}"),
        format!("/bin/{name}"),
    ] {
        let p = PathBuf::from(fallback);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

fn resolve_exe(override_bin: Option<&Path>, name: &str) -> Result<PathBuf, SharedRegionsError> {
    let p = match override_bin {
        Some(p) => p.to_path_buf(),
        None => find_exe_on_path(name).ok_or_else(|| {
            SharedRegionsError::HostUnsupported(format!("required '{name}' binary not found"))
        })?,
    };
    fs::canonicalize(&p).map_err(|e| {
        SharedRegionsError::HostUnsupported(format!(
            "failed to resolve '{name}' at {}: {e}",
            p.display()
        ))
    })
}

fn probe_node_version(node_bin: &Path) -> Result<String, SharedRegionsError> {
    let out = Command::new(node_bin)
        .arg("--version")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| {
            SharedRegionsError::HostUnsupported(format!("failed invoking node --version: {e}"))
        })?;
    if !out.status.success() {
        return Err(SharedRegionsError::HostUnsupported(format!(
            "node --version failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn alloc_private_temp_file(
    prefix: &str,
    suffix: &str,
    read: bool,
) -> Result<(PathBuf, File), SharedRegionsError> {
    let dir = env::temp_dir();
    for _ in 0..64 {
        let p = dir.join(format!(
            "wrela_sr_{prefix}_{}_{}.{suffix}",
            std::process::id(),
            SR_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut opts = OpenOptions::new();
        opts.create_new(true).read(read).write(true);
        #[cfg(unix)]
        opts.mode(0o600);
        match opts.open(&p) {
            Ok(f) => return Ok((p, f)),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(SharedRegionsError::SandboxIo(format!(
                    "failed allocating temp {prefix}: {e}"
                )));
            }
        }
    }
    Err(SharedRegionsError::SandboxIo(format!(
        "exhausted unique temp file attempts for {prefix}"
    )))
}

struct TempStagedFile {
    path: PathBuf,
}

impl TempStagedFile {
    fn create(prefix: &str, suffix: &str, bytes: &[u8]) -> Result<Self, SharedRegionsError> {
        let (path, mut f) = alloc_private_temp_file(prefix, suffix, false)?;
        if let Err(e) = f.write_all(bytes).and_then(|()| f.flush()) {
            drop(f);
            let _ = fs::remove_file(&path);
            return Err(SharedRegionsError::SandboxIo(format!(
                "failed writing staged {prefix}: {e}"
            )));
        }
        drop(f);
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempStagedFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, SharedRegionsError> {
    if !hex.len().is_multiple_of(2) {
        return Err(SharedRegionsError::SandboxIo(
            "odd-length hex output from sandbox".into(),
        ));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let bytes = hex.as_bytes();
    for i in (0..bytes.len()).step_by(2) {
        let pair = std::str::from_utf8(&bytes[i..i + 2]).map_err(|_| {
            SharedRegionsError::SandboxIo("non-utf8 hex output from sandbox".into())
        })?;
        let b = u8::from_str_radix(pair, 16).map_err(|_| {
            SharedRegionsError::SandboxIo(format!("invalid hex byte '{pair}' from sandbox"))
        })?;
        out.push(b);
    }
    Ok(out)
}

/// Verified Tier 1 isolated Level 3 `shared_regions` runner backed by `.cas/`, `bwrap`,
/// x86_64 `seccomp-bpf` (`io_uring -> ENOSYS`), and pinned `node --no-liftoff`.
pub struct SharedRegionsRunner {
    verified: VerifiedExecutable,
    requested_memory_mode: MemoryModePolicy,
    memory_mode_reason: String,
    contract: Option<SharedRegionsContract>,
    pages: u32,
    max_workers: u32,
    call_timeout: Duration,
    node_bin: Option<PathBuf>,
    bwrap_bin: Option<PathBuf>,
    node_version: Option<String>,
    seccomp_bpf: Vec<u8>,
    last_generation: AtomicU64,
    quarantined: AtomicBool,
}

impl SharedRegionsRunner {
    /// Fail-closed `.cas/` loader respecting `--memory-mode auto|private|shared_regions` and
    /// host capability gates (`host_supports_shared_regions`, `host_supports_simd128`).
    pub fn load_verified(
        cas: &CasStore,
        behavior_id: BehaviorId,
        config: &SharedRegionsLaunchConfig,
        kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
    ) -> Result<Self, SharedRegionsError> {
        if config.memory_mode == MemoryModePolicy::SharedRegions
            && !config.host_supports_shared_regions
        {
            return Err(SharedRegionsError::HostUnsupported(
                "mandatory --memory-mode shared_regions requested on host without shared_regions support (fail-closed)".into(),
            ));
        }

        let mut host_caps = HostCapabilities::rv64_and_wasm_default();
        if config.host_supports_shared_regions {
            host_caps.enable_shared_regions();
        }
        if !config.host_supports_simd128 {
            host_caps.supported_features.remove("simd128");
            host_caps.supported_obs_models.remove("wasm_simd_step_obs");
        }
        host_caps.max_workers = Some(config.max_workers);
        host_caps.max_mem_bytes = config.max_mem_bytes;

        let constraints = SelectionConstraints {
            target_id: config.target_id,
            target_name: config.target_name.clone(),
            memory_mode: Some(config.memory_mode.as_str().into()),
            execution_plan_id: config.execution_plan_id,
            pinned_receipt_id: config.receipt_id,
            max_mem_bytes: config.max_mem_bytes,
            ..SelectionConstraints::default()
        };

        let sel = cas
            .select_candidate(
                behavior_id,
                &constraints,
                Some(&host_caps),
                kernel_id,
                repo_root,
            )
            .map_err(|e| {
                if config.memory_mode == MemoryModePolicy::SharedRegions
                    && e.to_string().contains("shared_regions")
                {
                    SharedRegionsError::HostUnsupported(e.to_string())
                } else {
                    SharedRegionsError::SelectionFailed(e.to_string())
                }
            })?;

        let verified = cas
            .select_and_load_verified_executable(
                behavior_id,
                &SelectionConstraints {
                    pinned_receipt_id: Some(sel.selected.receipt_id),
                    ..constraints
                },
                Some(&host_caps),
                kernel_id,
                repo_root,
            )
            .map_err(|e| SharedRegionsError::SelectionFailed(e.to_string()))?;

        let target_kind = verified
            .target
            .validate_registered_target()
            .map_err(SharedRegionsError::ContractViolation)?;
        if matches!(
            target_kind,
            RegisteredTargetKind::WasmSimdPrivate | RegisteredTargetKind::WasmSharedRegionsSimd
        ) && !config.host_supports_simd128
        {
            return Err(SharedRegionsError::HostUnsupported(format!(
                "selected target '{}' requires host simd128 support",
                verified.target.isa_profile
            )));
        }

        let (contract, pages) = match verified.target.memory_mode {
            MemoryMode::SharedRegions => {
                if verified.execution_plan.mode().ok() != Some(ExecutionPlanMode::SharedRegions) {
                    return Err(SharedRegionsError::ContractViolation(format!(
                        "shared_regions receipt {} has non-shared_regions execution plan '{}'",
                        verified.receipt.receipt_id, verified.execution_plan.kind
                    )));
                }
                let sr = verified
                    .execution_plan
                    .shared_regions
                    .clone()
                    .ok_or_else(|| {
                        SharedRegionsError::ContractViolation(
                            "shared_regions execution plan missing SharedRegionsContract".into(),
                        )
                    })?;
                sr.validate()
                    .map_err(SharedRegionsError::ContractViolation)?;
                let p = sr.shared_pages;
                (Some(sr), p)
            }
            MemoryMode::Private => (None, WASM_SHARED_REGIONS_DEFAULT_PAGES),
        };

        let (node_bin, bwrap_bin, node_version, seccomp_bpf) =
            if verified.target.memory_mode == MemoryMode::SharedRegions {
                let nb = resolve_exe(config.node_bin.as_deref(), "node")?;
                let bb = resolve_exe(config.bwrap_bin.as_deref(), "bwrap")?;
                let ver = probe_node_version(&nb)?;
                if let Some(ref exp_ver) = config.expected_node_version
                    && &ver != exp_ver
                {
                    return Err(SharedRegionsError::HostUnsupported(format!(
                        "pinned node version mismatch: expected '{exp_ver}', found '{ver}'"
                    )));
                }
                let bpf = build_node_shared_regions_seccomp_bpf()?;
                (Some(nb), Some(bb), Some(ver), bpf)
            } else {
                (None, None, None, Vec::new())
            };

        Ok(Self {
            verified,
            requested_memory_mode: config.memory_mode,
            memory_mode_reason: sel.memory_mode_reason,
            contract,
            pages,
            max_workers: config.max_workers,
            call_timeout: config.call_timeout,
            node_bin,
            bwrap_bin,
            node_version,
            seccomp_bpf,
            last_generation: AtomicU64::new(0),
            quarantined: AtomicBool::new(false),
        })
    }

    pub fn receipt_id(&self) -> Digest {
        self.verified.receipt.receipt_id
    }

    pub fn target(&self) -> &TargetDescriptor {
        &self.verified.target
    }

    pub fn execution_plan(&self) -> &ExecutionPlanDescriptor {
        &self.verified.execution_plan
    }

    pub fn selected_memory_mode(&self) -> MemoryMode {
        self.verified.target.memory_mode
    }

    pub fn requested_memory_mode(&self) -> MemoryModePolicy {
        self.requested_memory_mode
    }

    pub fn memory_mode_reason(&self) -> &str {
        &self.memory_mode_reason
    }

    pub fn shared_regions_contract(&self) -> Option<&SharedRegionsContract> {
        self.contract.as_ref()
    }

    pub fn node_version(&self) -> Option<&str> {
        self.node_version.as_deref()
    }

    pub fn is_quarantined(&self) -> bool {
        self.quarantined.load(Ordering::Acquire)
    }

    /// Execute one Level 3 `shared_regions` matrix invocation inside `bwrap + seccomp-bpf`.
    pub fn execute_matrix(
        &self,
        avail: &[u32],
        req: &[u32],
        workers: u32,
        rounds: u32,
        generation: u64,
    ) -> Result<SharedRegionsRunReport, SharedRegionsError> {
        self.execute_matrix_internal(avail, req, workers, rounds, generation, false, false)
    }

    /// Execute with fault injection (stale generation or worker failure before join) to verify
    /// fail-closed rejection and zero leaked output before join.
    pub fn execute_matrix_with_faults(
        &self,
        avail: &[u32],
        req: &[u32],
        workers: u32,
        generation: u64,
        simulate_stale_gen: bool,
        simulate_fail_join: bool,
    ) -> Result<SharedRegionsRunReport, SharedRegionsError> {
        self.execute_matrix_internal(
            avail,
            req,
            workers,
            1,
            generation,
            simulate_stale_gen,
            simulate_fail_join,
        )
    }

    /// Execute live forced cancellation inside `bwrap + seccomp-bpf`: starts workers on the
    /// 64 MiB shared backing, terminates mid-flight, joins all workers, verifies zero partial
    /// publication (`publishIfCommitted == null`), and verifies full 64 MiB zero-scrub!
    pub fn execute_matrix_forced_cancel(
        &self,
        avail: &[u32],
        req: &[u32],
        workers: u32,
        generation: u64,
    ) -> Result<ForcedCancelReport, SharedRegionsError> {
        if self.selected_memory_mode() != MemoryMode::SharedRegions {
            return Err(SharedRegionsError::ContractViolation(
                "execute_matrix_forced_cancel requires a selected shared_regions candidate".into(),
            ));
        }
        self.check_pre_launch_invariants(avail, req, workers, generation)?;
        let header = format!(
            "{{\"mode\":\"shared_regions\",\"pages\":{},\"H\":{},\"J\":{},\"W\":{},\"rounds\":200,\"generation\":{},\"forced_cancel\":true}}\n",
            self.pages,
            avail.len(),
            req.len(),
            workers,
            generation
        );
        let parsed = self.invoke_sandbox(&header, avail, req)?;
        let status = parsed
            .req_str("status")
            .map_err(SharedRegionsError::SandboxIo)?;
        if status != "CANCELLED_AND_SCRUBBED" {
            return Err(SharedRegionsError::JoinRejected(format!(
                "unexpected forced-cancel status '{status}'"
            )));
        }
        self.last_generation.store(generation, Ordering::Release);
        Ok(ForcedCancelReport {
            workers_joined: parsed
                .req_bool("workers_joined")
                .map_err(SharedRegionsError::SandboxIo)?,
            partial_output_published: parsed
                .req_bool("partial_output_published")
                .map_err(SharedRegionsError::SandboxIo)?,
            generation_invalidated: parsed
                .req_bool("generation_invalidated")
                .map_err(SharedRegionsError::SandboxIo)?,
            scrubbed_bytes: parsed
                .req_u64("scrubbed_bytes")
                .map_err(SharedRegionsError::SandboxIo)?,
            non_zero_words_after_scrub: parsed
                .req_u64("non_zero_words_after_scrub")
                .map_err(SharedRegionsError::SandboxIo)?,
        })
    }

    fn check_pre_launch_invariants(
        &self,
        avail: &[u32],
        req: &[u32],
        workers: u32,
        generation: u64,
    ) -> Result<CheckedMatrixSharedLayout, SharedRegionsError> {
        if self.is_quarantined() {
            return Err(SharedRegionsError::Quarantined(
                "backing was quarantined after uncertain teardown; restart runner with fresh state"
                    .into(),
            ));
        }
        let prev_gen = self.last_generation.load(Ordering::Acquire);
        if generation <= prev_gen {
            return Err(SharedRegionsError::StaleGeneration {
                expected_gt: prev_gen,
                got: generation,
            });
        }
        let min_w = self.verified.execution_plan.worker_min;
        let max_w = self
            .verified
            .execution_plan
            .worker_max
            .min(self.max_workers);
        if workers < min_w || workers > max_w {
            return Err(SharedRegionsError::WorkerQuotaExceeded {
                requested: workers,
                min_allowed: min_w,
                max_allowed: max_w,
            });
        }
        let h_u32 = u32::try_from(avail.len())
            .map_err(|_| SharedRegionsError::InvalidLayout("host count exceeds u32".into()))?;
        let j_u32 = u32::try_from(req.len())
            .map_err(|_| SharedRegionsError::InvalidLayout("catalog size exceeds u32".into()))?;
        compute_checked_matrix_layout(h_u32, j_u32, workers, self.pages)
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_matrix_internal(
        &self,
        avail: &[u32],
        req: &[u32],
        workers: u32,
        rounds: u32,
        generation: u64,
        simulate_stale_gen: bool,
        simulate_fail_join: bool,
    ) -> Result<SharedRegionsRunReport, SharedRegionsError> {
        if self.selected_memory_mode() != MemoryMode::SharedRegions {
            return Err(SharedRegionsError::ContractViolation(
                "execute_matrix requires a selected shared_regions candidate (private fallback was selected)".into(),
            ));
        }
        if rounds == 0 {
            return Err(SharedRegionsError::InvalidLayout(
                "rounds must be >= 1".into(),
            ));
        }
        let _layout = self.check_pre_launch_invariants(avail, req, workers, generation)?;
        let header = format!(
            "{{\"mode\":\"shared_regions\",\"pages\":{},\"H\":{},\"J\":{},\"W\":{},\"rounds\":{},\"generation\":{},\"forced_cancel\":false,\"simulate_stale_gen\":{},\"simulate_fail_join\":{}}}\n",
            self.pages,
            avail.len(),
            req.len(),
            workers,
            rounds,
            generation,
            simulate_stale_gen,
            simulate_fail_join
        );
        let parsed = self.invoke_sandbox(&header, avail, req)?;
        let status = parsed
            .req_str("status")
            .map_err(SharedRegionsError::SandboxIo)?;
        if status != "OK" {
            let reason = parsed
                .get("reason")
                .or_else(|| parsed.get("error"))
                .and_then(JsonValue::as_str)
                .unwrap_or(status);
            // Guarantee zero leaked output before join!
            if parsed
                .get("published_output_hex")
                .and_then(JsonValue::as_str)
                .is_some()
            {
                self.quarantined.store(true, Ordering::Release);
                return Err(SharedRegionsError::Quarantined(
                    "protocol violation: non-null output on rejected join".into(),
                ));
            }
            return Err(SharedRegionsError::JoinRejected(reason.to_string()));
        }

        let backing_ok = parsed
            .req_bool("backing_identity_all_ok")
            .map_err(SharedRegionsError::SandboxIo)?;
        if !backing_ok {
            return Err(SharedRegionsError::JoinRejected(
                "post-spawn dynamic Atomics backing identity check failed".into(),
            ));
        }
        let non_zero_after_scrub = parsed
            .req_u64("non_zero_words_after_scrub")
            .map_err(SharedRegionsError::SandboxIo)?;
        if non_zero_after_scrub != 0 {
            self.quarantined.store(true, Ordering::Release);
            return Err(SharedRegionsError::Quarantined(format!(
                "shared backing zero-scrub failed ({non_zero_after_scrub} non-zero words)"
            )));
        }
        let out_hex = parsed
            .req_str("published_output_hex")
            .map_err(SharedRegionsError::SandboxIo)?;
        let output_bytes = decode_hex_bytes(out_hex)?;
        let expected_out_len = avail.len().saturating_mul(req.len());
        if output_bytes.len() != expected_out_len {
            return Err(SharedRegionsError::JoinRejected(format!(
                "incomplete output coverage: got {} bytes, expected {expected_out_len}",
                output_bytes.len()
            )));
        }

        self.last_generation.store(generation, Ordering::Release);
        let dynamic_nonce = match parsed.get("dynamic_nonce") {
            Some(JsonValue::Int(i)) => *i,
            Some(JsonValue::Uint(u)) => *u as i64,
            _ => 0,
        };
        let input_copy_multiplier_milli = parsed
            .req_u64("input_copy_multiplier_milli")
            .map_err(SharedRegionsError::SandboxIo)?;
        let wall_us = parsed
            .req_u64("wall_us")
            .map_err(SharedRegionsError::SandboxIo)?;
        let sum_worker_cpu_us = parsed
            .req_u64("sum_worker_cpu_us")
            .map_err(SharedRegionsError::SandboxIo)?;
        let cpu_overlap_milli = parsed
            .req_u64("cpu_overlap_milli")
            .map_err(SharedRegionsError::SandboxIo)?;

        Ok(SharedRegionsRunReport {
            receipt_id: self.verified.receipt.receipt_id,
            target_id: self.verified.target.target_id(),
            execution_plan_id: self.verified.execution_plan.execution_plan_id(),
            isa_profile: self.verified.target.isa_profile.clone(),
            requested_memory_mode: self.requested_memory_mode,
            selected_memory_mode: self.selected_memory_mode(),
            memory_mode_reason: self.memory_mode_reason.clone(),
            hosts: avail.len() as u32,
            catalog_rows: req.len() as u32,
            workers,
            generation,
            dynamic_nonce,
            backing_identity_all_ok: backing_ok,
            input_copy_multiplier: (input_copy_multiplier_milli as f64) / 1000.0,
            total_input_copied_bytes: parsed
                .req_u64("total_input_copied_bytes")
                .map_err(SharedRegionsError::SandboxIo)?,
            total_matches: parsed
                .req_u64("total_matches")
                .map_err(SharedRegionsError::SandboxIo)?,
            wall_ms: (wall_us as f64) / 1000.0,
            sum_worker_cpu_ms: (sum_worker_cpu_us as f64) / 1000.0,
            cpu_overlap_ratio: (cpu_overlap_milli as f64) / 1000.0,
            distinct_cpu_count: parsed
                .req_u64("distinct_cpu_count")
                .map_err(SharedRegionsError::SandboxIo)?,
            scrubbed_bytes: parsed
                .req_u64("scrubbed_bytes")
                .map_err(SharedRegionsError::SandboxIo)?,
            non_zero_words_after_scrub: non_zero_after_scrub,
            smaps_peak_pss_kb: parsed
                .req_u64("smaps_peak_pss_kb")
                .map_err(SharedRegionsError::SandboxIo)?,
            smaps_peak_rss_kb: parsed
                .req_u64("smaps_peak_rss_kb")
                .map_err(SharedRegionsError::SandboxIo)?,
            output_bytes,
            output_sha256: parsed
                .req_str("output_sha256")
                .map_err(SharedRegionsError::SandboxIo)?
                .to_string(),
            driver_sha256: pinned_driver_sha256(),
            worker_sha256: pinned_worker_sha256(),
            sandbox_policy: SHARED_REGIONS_SANDBOX_POLICY_LABEL,
        })
    }

    fn invoke_sandbox(
        &self,
        header_line: &str,
        avail: &[u32],
        req: &[u32],
    ) -> Result<JsonValue, SharedRegionsError> {
        let node_bin = self.node_bin.as_ref().ok_or_else(|| {
            SharedRegionsError::HostUnsupported("node binary not initialized".into())
        })?;
        let bwrap_bin = self.bwrap_bin.as_ref().ok_or_else(|| {
            SharedRegionsError::HostUnsupported("bwrap binary not initialized".into())
        })?;

        // Re-verify artifact SHA-256 against the receipt before staging!
        if sha256(&self.verified.artifact_bytes) != self.verified.receipt.body.artifact_sha256 {
            return Err(SharedRegionsError::ContractViolation(
                "verified Wasm artifact digest mismatch before launch".into(),
            ));
        }

        let wasm_file = TempStagedFile::create("worker", "wasm", &self.verified.artifact_bytes)?;
        let driver_file = TempStagedFile::create("driver", "mjs", PINNED_L3_DRIVER_JS.as_bytes())?;
        let worker_file = TempStagedFile::create("worker", "mjs", PINNED_L3_WORKER_JS.as_bytes())?;

        let (bpf_path, mut bpf_file) = alloc_private_temp_file("seccomp", "bpf", true)?;
        let bpf_res = bpf_file
            .write_all(&self.seccomp_bpf)
            .and_then(|()| bpf_file.seek(SeekFrom::Start(0)));
        let _ = fs::remove_file(&bpf_path);
        bpf_res.map_err(|e| {
            SharedRegionsError::SandboxIo(format!("failed preparing seccomp-bpf fd: {e}"))
        })?;

        let mut bargs: Vec<OsString> = Vec::new();
        for sys_dir in ["/usr", "/lib", "/lib64", "/bin", "/etc/ld.so.cache"] {
            if Path::new(sys_dir).exists() {
                bargs.extend(["--ro-bind".into(), sys_dir.into(), sys_dir.into()]);
            }
        }
        bargs.extend([
            "--size".into(),
            "67108864".into(),
            "--tmpfs".into(),
            "/tmp".into(),
            "--dev".into(),
            "/dev".into(),
            "--proc".into(),
            "/proc".into(),
            "--clearenv".into(),
            "--ro-bind".into(),
            node_bin.as_os_str().to_os_string(),
            "/tmp/node".into(),
            "--ro-bind".into(),
            driver_file.path().as_os_str().to_os_string(),
            "/tmp/driver.mjs".into(),
            "--ro-bind".into(),
            worker_file.path().as_os_str().to_os_string(),
            "/tmp/worker.mjs".into(),
            "--ro-bind".into(),
            wasm_file.path().as_os_str().to_os_string(),
            "/tmp/worker.wasm".into(),
            "--setenv".into(),
            "PATH".into(),
            "/usr/bin:/bin".into(),
            "--unshare-all".into(),
            "--cap-drop".into(),
            "ALL".into(),
            "--hostname".into(),
            "wrela-l3-sandbox".into(),
            "--new-session".into(),
            "--die-with-parent".into(),
            "--seccomp".into(),
            "3".into(),
            "--".into(),
            "/tmp/node".into(),
            "--no-liftoff".into(),
            "/tmp/driver.mjs".into(),
        ]);

        let mut cmd = Command::new("/bin/sh");
        cmd.env_clear()
            .arg("-c")
            .arg("exec 3<&2 2>/dev/null; exec \"$@\"")
            .arg("--")
            .arg(bwrap_bin.as_os_str());
        for a in &bargs {
            cmd.arg(a.as_os_str());
        }
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::from(bpf_file))
            .spawn()
            .map_err(|e| {
                SharedRegionsError::SandboxIo(format!(
                    "failed spawning isolated shared_regions sandbox: {e}"
                ))
            })?;

        let mut stdin = child.stdin.take().ok_or_else(|| {
            let _ = child.kill();
            let _ = child.wait();
            SharedRegionsError::SandboxIo("missing stdin pipe".into())
        })?;
        let stdout = child.stdout.take().ok_or_else(|| {
            let _ = child.kill();
            let _ = child.wait();
            SharedRegionsError::SandboxIo("missing stdout pipe".into())
        })?;

        let mut payload = Vec::with_capacity(
            header_line.len() + avail.len().saturating_mul(4) + req.len().saturating_mul(4),
        );
        payload.extend_from_slice(header_line.as_bytes());
        for &v in avail {
            payload.extend_from_slice(&v.to_le_bytes());
        }
        for &v in req {
            payload.extend_from_slice(&v.to_le_bytes());
        }

        let writer = thread::spawn(move || {
            let _ = stdin.write_all(&payload);
            let _ = stdin.flush();
            drop(stdin);
        });
        let reader = thread::spawn(move || {
            let mut out = Vec::new();
            let _ = stdout
                .take(SHARED_REGIONS_MAX_STDOUT_BYTES)
                .read_to_end(&mut out);
            out
        });

        let started = Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) if started.elapsed() >= self.call_timeout => {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer.join();
                    let _ = reader.join();
                    return Err(SharedRegionsError::Timeout {
                        timeout_ms: self.call_timeout.as_millis() as u64,
                    });
                }
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(e) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer.join();
                    let _ = reader.join();
                    return Err(SharedRegionsError::SandboxIo(format!(
                        "failed waiting on sandbox child: {e}"
                    )));
                }
            }
        };
        let _ = writer.join();
        let out_bytes = reader.join().unwrap_or_default();
        let out_str = String::from_utf8_lossy(&out_bytes);
        let json_line = out_str
            .lines()
            .rev()
            .find(|l| l.trim_start().starts_with('{'))
            .ok_or_else(|| {
                SharedRegionsError::JoinRejected(format!(
                    "sandbox exited (status={status}) without valid JSON report"
                ))
            })?;
        parse_json(json_line).map_err(|e| {
            SharedRegionsError::SandboxIo(format!("malformed sandbox JSON report: {e}"))
        })
    }
}

/// Checks whether both `bwrap` and pinned `node` are available on the host.
pub fn local_shared_regions_engine_available(config: &SharedRegionsLaunchConfig) -> bool {
    let Ok(nb) = resolve_exe(config.node_bin.as_deref(), "node") else {
        return false;
    };
    if resolve_exe(config.bwrap_bin.as_deref(), "bwrap").is_err() {
        return false;
    }
    if let Some(ref exp) = config.expected_node_version {
        probe_node_version(&nb).is_ok_and(|v| &v == exp)
    } else {
        probe_node_version(&nb).is_ok()
    }
}

#[allow(dead_code)]
fn _os_str_unused(_s: &OsStr) {}
