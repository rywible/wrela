// Level 3 shared_regions & private-ABI worker thread for Lean-extracted Wasm binaries.
// Runs inside bwrap + seccomp-bpf (Node v22.24.0 --no-liftoff).
import fs from "node:fs";
import { parentPort, workerData } from "node:worker_threads";
import { performance } from "node:perf_hooks";

function readThreadMetrics() {
  const statRaw = fs.readFileSync("/proc/thread-self/stat", "utf8");
  const tid = Number(statRaw.slice(0, statRaw.indexOf(" ")));
  const afterComm = statRaw.slice(statRaw.lastIndexOf(")") + 2).split(" ");
  // Field 39 (1-indexed) is processor; after comm (field 2), index 0 is field 3 => index 36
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
  mode, // "shared_regions" | "private"
  workerIndex,
  wasmBytes,
  memory, // WebAssembly.Memory (shared, 1024 pages) when mode === "shared_regions"
  controlSab, // Int32Array(8): [0]=readyCount, [1]=goFlag, [2]=doneCount, [3]=activeCount, [4]=generation, [5]=exitFlag, [6]=postSpawnDynamicNonce
  expectedGeneration,
  sentinelOffset,
  layout, // { availPtr, reqPtr, outBase, scratchPtr, hStart, hEnd, numRows, rounds }
  privateAvail, // Uint32Array (only in private mode)
  privateCatalog, // Uint32Array (only in private mode)
} = workerData;

const ctrl = new Int32Array(controlSab);
const mod = new WebAssembly.Module(wasmBytes);

let inst;
let workerCopiedInputBytes = 0;
let workerBackingPages = 0;

if (mode === "shared_regions") {
  // Strictly ONE allowed import: env.memory (shared, fixed 1024 pages)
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
  workerBackingPages = memory.buffer.byteLength / 65536;
} else {
  // Private split/join baseline: import-free non-shared memory; copy full catalog I into private memory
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
  workerBackingPages = privMem.buffer.byteLength / 65536;
}

// Signal ready and wait on host-only start barrier (zero guest synchronization)
Atomics.add(ctrl, 0, 1);
Atomics.notify(ctrl, 0);
while (Atomics.load(ctrl, 1) === 0) {
  Atomics.wait(ctrl, 1, 0);
}

// Immediately after waking from ctrl[1], verify the post-spawn dynamic Atomics generation
// nonce written by the host AFTER all workers reached ctrl[0] == W.
// Runs for EVERY worker (including surplus workers with hStart === hEnd).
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

// Verify generation before launching compute
if (Atomics.load(ctrl, 4) !== expectedGeneration) {
  parentPort.postMessage({ workerIndex, aborted: true, reason: "stale_generation" });
  process.exit(0);
}

Atomics.add(ctrl, 3, 1);
Atomics.notify(ctrl, 3);

const mBefore = readThreadMetrics();
const t0 = performance.now();

// Call the exact Lean-proved 7-arg run_slice(avail_ptr, req_ptr, out_base, scratch_ptr, h_start, h_end, num_rows)
let totalMatches = 0n;
const rounds = layout.rounds;
for (let r = 0; r < rounds; r++) {
  totalMatches = inst.exports.run_slice(
    layout.availPtr,
    layout.reqPtr,
    layout.outBase,
    layout.scratchPtr,
    layout.hStart,
    layout.hEnd,
    layout.numRows
  );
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

Atomics.add(ctrl, 2, 1);
Atomics.notify(ctrl, 2);

parentPort.postMessage({
  workerIndex,
  mode,
  generation: expectedGeneration,
  tid: mBefore.tid,
  cpu_before: mBefore.processor,
  cpu_after: mAfter.processor,
  cpu_ms: cpuMs,
  wall_ms: t1 - t0,
  total_matches: totalMatches.toString(),
  backing_identity_ok: backingIdentityOk,
  observed_dynamic_nonce: observedDynamicNonce,
  worker_copied_input_bytes: workerCopiedInputBytes,
  worker_backing_pages: workerBackingPages,
  private_out_slice: privateOutSlice,
});

// Keep worker alive until host captures smaps_rollup (release barrier at ctrl[5])
while (Atomics.load(ctrl, 5) === 0) {
  Atomics.wait(ctrl, 5, 0);
}
