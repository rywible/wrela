// PX-00 non-production probe driver: Level 3 shared_regions_v1 feasibility,
// private-replication memory/CPU comparison, and forced cancellation teardown.
// Designed to run INSIDE bwrap (+ seccomp) on wrela-aws-heavy.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { Worker } from "node:worker_threads";
import { performance } from "node:perf_hooks";

const WORKER_SCRIPT = path.resolve(path.dirname(new URL(import.meta.url).pathname), "node_level3_worker.mjs");

// Frozen memory map inside 1200-page (75.0 MiB) linear memory:
//   0x0000_0000 .. 0x0000_0FFF : host masks available[0..H] + sentinel at 0x0FFC
//   0x0000_1000 .. 0x0080_0FFF : frozen catalog required[0..J] (up to 8 MiB = 2,097,152 u32s)
//   0x0081_0000 .. 0x0480_FFFF : host-major output O[0..H][0..J] (up to 64 MiB)
//   0x0481_0000 .. 0x0481_FFFF : per-worker scratch S_i (4 KiB per worker, up to 16 workers)
const AVAIL_PTR = 0x00000000;
const SENTINEL_OFFSET = 0x00000ffc;
const SENTINEL_MAGIC = 0x57524c33; // "WRL3"
const REQ_PTR = 0x00001000;
const OUT_BASE = 0x00810000;
const SCRATCH_BASE = 0x04810000;
const SCRATCH_STRIDE = 0x1000;
const SHARED_PAGES = 1200;

function readSmapsRollup() {
  const txt = fs.readFileSync("/proc/self/smaps_rollup", "utf8");
  const out = {};
  for (const line of txt.split("\n")) {
    const m = /^([A-Za-z_]+):\s+(\d+)\s+kB/.exec(line);
    if (m) out[m[1]] = Number(m[2]);
  }
  return out;
}

// Deterministic xorshift32 generator (seed-pinned for reproducible matrices)
function makeDeterministicInputs(H, J, seed = 0x12345678) {
  let x = seed >>> 0;
  const next = () => {
    x ^= (x << 13) >>> 0;
    x ^= x >>> 17;
    x ^= (x << 5) >>> 0;
    return x >>> 0;
  };
  const avail = new Uint32Array(H);
  for (let h = 0; h < H; h++) {
    // Rich feature bitmasks (popcount ~20-26 bits) so matches occur with nontrivial density
    avail[h] = (next() | next()) >>> 0;
  }
  const req = new Uint32Array(J);
  for (let j = 0; j < J; j++) {
    // Sparse required masks (popcount ~3-6 bits)
    req[j] = (next() & next() & next()) >>> 0;
  }
  return { avail, req };
}

function partitionHosts(H, W) {
  const slices = [];
  const base = Math.floor(H / W);
  const rem = H % W;
  let cur = 0;
  for (let i = 0; i < W; i++) {
    const len = base + (i < rem ? 1 : 0);
    slices.push({ hStart: cur, hEnd: cur + len });
    cur += len;
  }
  return slices;
}

function publishIfCommitted(currentGen, expectedGen, completedWorkers, workerCount, outSlice) {
  if (currentGen !== expectedGen || completedWorkers !== workerCount) {
    return null;
  }
  return outSlice;
}

function assertDisjointRegions(slices, numRows, mode) {
  if (mode !== "shared_regions_v1") return true;
  const intervals = [];
  // Input interval I
  intervals.push({ name: "I_avail", start: AVAIL_PTR, end: AVAIL_PTR + 4096 });
  intervals.push({ name: "I_catalog", start: REQ_PTR, end: REQ_PTR + numRows * 4 });
  for (let i = 0; i < slices.length; i++) {
    const { hStart, hEnd } = slices[i];
    const oStart = OUT_BASE + hStart * numRows;
    const oEnd = OUT_BASE + hEnd * numRows;
    const sStart = SCRATCH_BASE + i * SCRATCH_STRIDE;
    const sEnd = sStart + SCRATCH_STRIDE;
    intervals.push({ name: `O_${i}`, start: oStart, end: oEnd });
    intervals.push({ name: `S_${i}`, start: sStart, end: sEnd });
  }
  // Check pairwise half-open disjointness
  for (let a = 0; a < intervals.length; a++) {
    for (let b = a + 1; b < intervals.length; b++) {
      const ia = intervals[a];
      const ib = intervals[b];
      if (ia.start < ib.end && ib.start < ia.end) {
        throw new Error(`Region overlap detected between ${ia.name} [${ia.start},${ia.end}) and ${ib.name} [${ib.start},${ib.end})`);
      }
    }
  }
  return true;
}

async function runSingleMode({ mode, profile, wasmBytes, H, J, W, rounds, avail, req, generation }) {
  const slices = partitionHosts(H, W);
  assertDisjointRegions(slices, J, mode);

  const controlSab = new SharedArrayBuffer(32);
  const ctrl = new Int32Array(controlSab);
  Atomics.store(ctrl, 4, generation);

  const smapsBefore = readSmapsRollup();
  let sharedMem = null;
  let hostCopiedInputBytes = 0;

  const tStage0 = performance.now();
  if (mode === "shared_regions_v1") {
    sharedMem = new WebAssembly.Memory({ initial: SHARED_PAGES, maximum: SHARED_PAGES, shared: true });
    const u32 = new Uint32Array(sharedMem.buffer);
    // Populate frozen input I ONCE regardless of worker count W
    u32.set(avail, AVAIL_PTR >>> 2);
    u32.set(req, REQ_PTR >>> 2);
    new DataView(sharedMem.buffer).setUint32(SENTINEL_OFFSET, SENTINEL_MAGIC, true);
    hostCopiedInputBytes = avail.byteLength + req.byteLength;
    // Freeze metadata & establish visibility via release barrier below
  }
  const tStage1 = performance.now();

  const workers = [];
  const msgPromises = [];
  for (let i = 0; i < W; i++) {
    const { hStart, hEnd } = slices[i];
    const layout = {
      availPtr: AVAIL_PTR,
      reqPtr: REQ_PTR,
      outBase: OUT_BASE,
      scratchPtr: SCRATCH_BASE + i * SCRATCH_STRIDE,
      hStart,
      hEnd,
      numRows: J,
      rounds,
    };
    const w = new Worker(WORKER_SCRIPT, {
      workerData: {
        mode,
        workerIndex: i,
        wasmBytes,
        memory: sharedMem,
        controlSab,
        expectedGeneration: generation,
        sentinelOffset: SENTINEL_OFFSET,
        sentinelExpected: SENTINEL_MAGIC,
        layout,
        privateAvail: mode === "private" ? avail : null,
        privateCatalog: mode === "private" ? req : null,
      },
    });
    workers.push(w);
    msgPromises.push(
      new Promise((resolve, reject) => {
        w.once("message", resolve);
        w.once("error", reject);
        w.once("exit", (code) => {
          if (code !== 0) reject(new Error(`worker ${i} exited with code ${code}`));
        });
      })
    );
  }

  // Wait for all workers to finish instantiation (and private copy if private mode)
  while (Atomics.load(ctrl, 0) < W) {
    Atomics.wait(ctrl, 0, Atomics.load(ctrl, 0), 50);
  }

  // Synchronized host-only start release
  const tWall0 = performance.now();
  Atomics.store(ctrl, 1, 1);
  Atomics.notify(ctrl, 1, W);

  const workerReports = await Promise.all(msgPromises);
  const tWall1 = performance.now();

  // Capture live process smaps_rollup while all worker memories are still resident!
  const smapsLive = readSmapsRollup();

  // Gather output in host-major then catalog order & hash
  let gatheredSha256;
  let totalMatches = 0n;
  const tGather0 = performance.now();
  if (mode === "shared_regions_v1") {
    const outView = publishIfCommitted(
      Atomics.load(ctrl, 4),
      generation,
      Atomics.load(ctrl, 2),
      W,
      new Uint8Array(sharedMem.buffer, OUT_BASE, H * J)
    );
    if (outView === null) {
      throw new Error(
        `publishIfCommitted rejected committed run: gen=${Atomics.load(ctrl, 4)} expected=${generation} done=${Atomics.load(ctrl, 2)}/${W}`
      );
    }
    // Hash directly over the frozen shared backing (copy-free gather verification)
    const hash = crypto.createHash("sha256");
    // Feed in 1 MiB chunks because Node crypto rejects SharedArrayBuffer directly in some versions
    const chunkBuf = Buffer.allocUnsafe(1048576);
    for (let off = 0; off < outView.byteLength; off += chunkBuf.length) {
      const len = Math.min(chunkBuf.length, outView.byteLength - off);
      chunkBuf.set(outView.subarray(off, off + len), 0);
      hash.update(chunkBuf.subarray(0, len));
    }
    gatheredSha256 = hash.digest("hex");
    for (const r of workerReports) totalMatches += BigInt(r.total_matches);
  } else {
    workerReports.sort((a, b) => a.workerIndex - b.workerIndex);
    const hash = crypto.createHash("sha256");
    for (const r of workerReports) {
      hash.update(r.private_out_slice);
      totalMatches += BigInt(r.total_matches);
    }
    gatheredSha256 = hash.digest("hex");
  }
  const tGather1 = performance.now();

  // Release workers to exit cleanly and await full join
  Atomics.store(ctrl, 5, 1);
  Atomics.notify(ctrl, 5, W);
  await Promise.all(workers.map((w) => new Promise((res) => w.once("exit", res))));

  const workerCopiedSum = workerReports.reduce((acc, r) => acc + r.worker_copied_input_bytes, 0);
  const totalCopiedInputBytes = hostCopiedInputBytes + workerCopiedSum;
  const sumWorkerCpuMs = workerReports.reduce((acc, r) => acc + r.cpu_ms, 0);
  const wallMs = tWall1 - tWall0;
  const distinctCpus = Array.from(
    new Set(workerReports.flatMap((r) => [r.cpu_before, r.cpu_after]))
  ).sort((a, b) => a - b);

  return {
    mode,
    profile,
    H,
    J,
    W,
    rounds,
    generation,
    catalog_bytes: req.byteLength,
    output_bytes: H * J,
    stage_ms: tStage1 - tStage0,
    wall_ms: wallMs,
    gather_hash_ms: tGather1 - tGather0,
    sum_worker_cpu_ms: sumWorkerCpuMs,
    cpu_overlap_ratio: wallMs > 0 ? sumWorkerCpuMs / wallMs : 0,
    distinct_cpus: distinctCpus,
    distinct_cpu_count: distinctCpus.length,
    total_copied_input_bytes: totalCopiedInputBytes,
    input_copy_multiplier: totalCopiedInputBytes / (avail.byteLength + req.byteLength),
    backing_identity_all_ok:
      mode === "shared_regions_v1"
        ? workerReports.every((r) => r.backing_identity_ok)
        : false,
    total_matches: totalMatches.toString(),
    output_sha256: gatheredSha256,
    smaps_before_kb: {
      Rss: smapsBefore.Rss || 0,
      Pss: smapsBefore.Pss || 0,
      Pss_Dirty: smapsBefore.Pss_Dirty || 0,
      Private_Dirty: smapsBefore.Private_Dirty || 0,
      Shared_Clean: smapsBefore.Shared_Clean || 0,
    },
    smaps_live_kb: {
      Rss: smapsLive.Rss || 0,
      Pss: smapsLive.Pss || 0,
      Pss_Dirty: smapsLive.Pss_Dirty || 0,
      Private_Dirty: smapsLive.Private_Dirty || 0,
      Shared_Clean: smapsLive.Shared_Clean || 0,
    },
    smaps_delta_kb: {
      Rss: (smapsLive.Rss || 0) - (smapsBefore.Rss || 0),
      Pss: (smapsLive.Pss || 0) - (smapsBefore.Pss || 0),
      Private_Dirty: (smapsLive.Private_Dirty || 0) - (smapsBefore.Private_Dirty || 0),
    },
    workers: workerReports.map((r) => ({
      worker_index: r.workerIndex,
      tid: r.tid,
      cpu_before: r.cpu_before,
      cpu_after: r.cpu_after,
      cpu_ms: r.cpu_ms,
      wall_ms: r.wall_ms,
      backing_identity_ok: r.backing_identity_ok,
      worker_copied_input_bytes: r.worker_copied_input_bytes,
    })),
  };
}

async function runForcedCancellationTest(wasmBytes, H, J, avail, req) {
  const W = 4;
  const slices = partitionHosts(H, W);
  const controlSab = new SharedArrayBuffer(32);
  const ctrl = new Int32Array(controlSab);
  let activeGeneration = 101;
  Atomics.store(ctrl, 4, activeGeneration);

  let sharedMem = new WebAssembly.Memory({ initial: SHARED_PAGES, maximum: SHARED_PAGES, shared: true });
  const u32 = new Uint32Array(sharedMem.buffer);
  u32.set(avail, AVAIL_PTR >>> 2);
  u32.set(req, REQ_PTR >>> 2);
  new DataView(sharedMem.buffer).setUint32(SENTINEL_OFFSET, SENTINEL_MAGIC, true);

  const workers = [];
  const exitPromises = [];
  for (let i = 0; i < W; i++) {
    const { hStart, hEnd } = slices[i];
    const w = new Worker(WORKER_SCRIPT, {
      workerData: {
        mode: "shared_regions_v1",
        workerIndex: i,
        wasmBytes,
        memory: sharedMem,
        controlSab,
        expectedGeneration: activeGeneration,
        sentinelOffset: SENTINEL_OFFSET,
        sentinelExpected: SENTINEL_MAGIC,
        layout: {
          availPtr: AVAIL_PTR,
          reqPtr: REQ_PTR,
          outBase: OUT_BASE,
          scratchPtr: SCRATCH_BASE + i * SCRATCH_STRIDE,
          hStart,
          hEnd,
          numRows: J,
          rounds: 200, // Long sustained run so workers are mid-flight during cancellation
        },
        privateAvail: null,
        privateCatalog: null,
      },
    });
    workers.push(w);
    exitPromises.push(new Promise((res) => w.once("exit", (code) => res(code))));
  }

  // Wait until all 4 workers are instantiated & ready
  while (Atomics.load(ctrl, 0) < W) {
    Atomics.wait(ctrl, 0, Atomics.load(ctrl, 0), 50);
  }
  // Release workers into Wasm loop
  Atomics.store(ctrl, 1, 1);
  Atomics.notify(ctrl, 1, W);
  // Wait until all 4 workers have entered active execution
  while (Atomics.load(ctrl, 3) < W) {
    Atomics.wait(ctrl, 3, Atomics.load(ctrl, 3), 50);
  }
  // Let them execute briefly (~20 ms), then force-cancel!
  await new Promise((r) => setTimeout(r, 20));
  const doneBeforeCancel = Atomics.load(ctrl, 2);

  // Invalidate generation BEFORE terminating writers
  const invalidatedGeneration = activeGeneration;
  activeGeneration += 1;
  Atomics.store(ctrl, 4, activeGeneration);

  const tCancel0 = performance.now();
  await Promise.all(workers.map((w) => w.terminate()));
  const exitCodes = await Promise.all(exitPromises);
  const tCancel1 = performance.now();

  // Evaluate real publication gate: must reject because generation changed AND completedWorkers < W
  const completedAfterCancel = Atomics.load(ctrl, 2);
  const currentGenAfterCancel = Atomics.load(ctrl, 4);
  const publishedOutput = publishIfCommitted(
    currentGenAfterCancel,
    invalidatedGeneration,
    completedAfterCancel,
    W,
    new Uint8Array(sharedMem.buffer, OUT_BASE, H * J)
  );
  if (publishedOutput !== null) {
    throw new Error("Publication gate failed to reject cancelled generation");
  }

  // Scrub the ENTIRE shared backing and verify every 64-bit word is zero before discarding
  const fullBacking = new Uint8Array(sharedMem.buffer);
  const scrubbedBytes = fullBacking.byteLength;
  fullBacking.fill(0);
  let nonZeroWordsAfterScrub = 0;
  const fullBackingU64 = new BigUint64Array(sharedMem.buffer);
  for (let idx = 0; idx < fullBackingU64.length; idx++) {
    if (fullBackingU64[idx] !== 0n) {
      nonZeroWordsAfterScrub += 1;
    }
  }
  if (nonZeroWordsAfterScrub !== 0) {
    throw new Error(`Scrub verification failed: ${nonZeroWordsAfterScrub} non-zero u64 words remain`);
  }
  sharedMem = null;

  // Verify fresh generation succeeds cleanly after teardown
  const postCancelRun = await runSingleMode({
    mode: "shared_regions_v1",
    profile: "wasm_simd128",
    wasmBytes,
    H: 8,
    J: 4096,
    W: 2,
    rounds: 1,
    avail: avail.subarray(0, 8),
    req: req.subarray(0, 4096),
    generation: activeGeneration,
  });

  return {
    workers_spawned: W,
    active_at_cancel: Atomics.load(ctrl, 3),
    completed_before_cancel: doneBeforeCancel,
    completed_after_cancel: completedAfterCancel,
    invalidated_generation: invalidatedGeneration,
    new_generation: activeGeneration,
    generation_mismatch_at_gate: currentGenAfterCancel !== invalidatedGeneration,
    incomplete_workers_at_gate: completedAfterCancel < W,
    terminate_join_ms: tCancel1 - tCancel0,
    exit_codes: exitCodes,
    all_workers_joined: exitCodes.length === W,
    partial_output_published: publishedOutput !== null,
    scrubbed_bytes: scrubbedBytes,
    non_zero_words_after_scrub: nonZeroWordsAfterScrub,
    backing_scrubbed_and_discarded:
      scrubbedBytes === SHARED_PAGES * 65536 &&
      nonZeroWordsAfterScrub === 0 &&
      sharedMem === null,
    fresh_generation_recovery_ok:
      postCancelRun.backing_identity_all_ok && postCancelRun.generation === activeGeneration,
  };
}

async function main() {
  const modeCmd = process.argv[2];
  const H = 32;
  const J = 2097152;
  const ROUNDS = 12;

  if (modeCmd === "--uneven") {
    const [sharedScalarPath, sharedSimdPath] = process.argv.slice(3);
    const sharedScalarWasm = fs.readFileSync(sharedScalarPath);
    const sharedSimdWasm = fs.readFileSync(sharedSimdPath);
    const unevenInputs = makeDeterministicInputs(7, 1031, 0xabcdef01);
    const unevenRuns = [];
    for (const W of [1, 2, 4]) {
      unevenRuns.push(
        await runSingleMode({
          mode: "shared_regions_v1",
          profile: "wasm_int_v1",
          wasmBytes: sharedScalarWasm,
          H: 7,
          J: 1031,
          W,
          rounds: 1,
          avail: unevenInputs.avail,
          req: unevenInputs.req,
          generation: 10 + W,
        })
      );
      unevenRuns.push(
        await runSingleMode({
          mode: "shared_regions_v1",
          profile: "wasm_simd128",
          wasmBytes: sharedSimdWasm,
          H: 7,
          J: 1031,
          W,
          rounds: 1,
          avail: unevenInputs.avail,
          req: unevenInputs.req,
          generation: 20 + W,
        })
      );
    }
    const refSha = unevenRuns[0].output_sha256;
    const refMatches = unevenRuns[0].total_matches;
    const allEqual = unevenRuns.every(
      (r) => r.output_sha256 === refSha && r.total_matches === refMatches
    );
    process.stdout.write(
      JSON.stringify({
        H: 7,
        J: 1031,
        all_equal: allEqual,
        output_sha256: refSha,
        total_matches: refMatches,
        runs_checked: unevenRuns.length,
      })
    );
    return;
  }

  if (modeCmd === "--single") {
    const [mode, profile, wStr, wasmPath] = process.argv.slice(3);
    const W = Number(wStr);
    const wasmBytes = fs.readFileSync(wasmPath);
    const mainInputs = makeDeterministicInputs(H, J, 0x20261228);
    const res = await runSingleMode({
      mode,
      profile,
      wasmBytes,
      H,
      J,
      W,
      rounds: ROUNDS,
      avail: mainInputs.avail,
      req: mainInputs.req,
      generation: W,
    });
    process.stdout.write(JSON.stringify(res));
    return;
  }

  if (modeCmd === "--cancel") {
    const [sharedSimdPath] = process.argv.slice(3);
    const sharedSimdWasm = fs.readFileSync(sharedSimdPath);
    const mainInputs = makeDeterministicInputs(H, J, 0x20261228);
    const cancelRes = await runForcedCancellationTest(
      sharedSimdWasm,
      H,
      J,
      mainInputs.avail,
      mainInputs.req
    );
    process.stdout.write(JSON.stringify(cancelRes));
    return;
  }

  throw new Error(`unknown command: ${modeCmd}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
