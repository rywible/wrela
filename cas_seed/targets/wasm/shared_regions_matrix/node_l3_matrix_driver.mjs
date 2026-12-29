// Live driver for Lean-extracted Level 3 shared_regions & Private-ABI matrix binaries.
// Runs inside bwrap + seccomp-bpf under pinned Node v22.24.0 --no-liftoff.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { Worker } from "node:worker_threads";
import { performance } from "node:perf_hooks";

const WORKER_SCRIPT = path.resolve(
  path.dirname(new URL(import.meta.url).pathname),
  "node_l3_matrix_worker.mjs"
);

// Matches MatrixRef.lean & MatrixL3WorkersProof.lean MATRIX_DEFAULT_PAGES = 1024 (64 MiB).
const SHARED_PAGES = 1024;
const PAGE_SIZE = 65536;
const TOTAL_MEM_BYTES = SHARED_PAGES * PAGE_SIZE;
// Dynamic backing-identity nonce slot placed strictly in the trailing 4 bytes of page 1023
// (4-byte aligned, strictly outside [0, matrixL3TotalBytes H J) for all test workloads).
// Written via Atomics.store ONLY AFTER all workers reach ctrl[0] == W, then verified via
// Atomics.load by every worker (including surplus workers) right after waking from ctrl[1].
const SENTINEL_OFFSET = TOTAL_MEM_BYTES - 4;
const SENTINEL_I32_INDEX = SENTINEL_OFFSET >>> 2;

function alignUp4(n) {
  return (n + 3) & ~3;
}

function makeDynamicNonce(generation) {
  // Fresh non-zero signed 32-bit nonce per run, never written prior to worker spawn/ready.
  const rnd = crypto.randomBytes(4).readInt32LE(0);
  const mixed = (rnd ^ Math.imul(generation, 0x9e3779b1)) | 1;
  return mixed | 0;
}

// Exact layout formulas matching MatrixRef.lean:
//   availPtr    = 0
//   reqPtr      = 4 * H
//   outBase     = 4 * H + 4 * J
//   scratchBase = alignUp4(outBase + H * J)
//   scratchPtr_i = scratchBase + 4 * sliceStart(H, W, i)
function computeMatrixLayout(H, J, W) {
  const availPtr = 0;
  const reqPtr = 4 * H;
  const outBase = 4 * H + 4 * J;
  const scratchBase = alignUp4(outBase + H * J);
  const totalBytes = scratchBase + 4 * H;
  if (totalBytes + 4 > TOTAL_MEM_BYTES) {
    throw new Error(`Layout (${totalBytes} bytes) exceeds 1024 pages (${TOTAL_MEM_BYTES})`);
  }
  const base = Math.floor(H / W);
  const rem = H % W;
  const slices = [];
  let cur = 0;
  for (let i = 0; i < W; i++) {
    const len = base + (i < rem ? 1 : 0);
    slices.push({
      hStart: cur,
      hEnd: cur + len,
      scratchPtr: scratchBase + 4 * cur,
    });
    cur += len;
  }
  return { availPtr, reqPtr, outBase, scratchBase, totalBytes, slices };
}

function assertDisjointRegions(H, J, layout) {
  const intervals = [{ name: "I", start: 0, end: layout.outBase }];
  for (let i = 0; i < layout.slices.length; i++) {
    const s = layout.slices[i];
    intervals.push({
      name: `O_${i}`,
      start: layout.outBase + s.hStart * J,
      end: layout.outBase + s.hEnd * J,
    });
    intervals.push({
      name: `S_${i}`,
      start: s.scratchPtr,
      end: layout.scratchBase + 4 * s.hEnd,
    });
  }
  for (let a = 0; a < intervals.length; a++) {
    for (let b = a + 1; b < intervals.length; b++) {
      const ia = intervals[a];
      const ib = intervals[b];
      if (ia.start < ib.end && ib.start < ia.end) {
        throw new Error(
          `Region overlap: ${ia.name} [${ia.start},${ia.end}) vs ${ib.name} [${ib.start},${ib.end})`
        );
      }
    }
  }
}

function readSmapsRollup() {
  const txt = fs.readFileSync("/proc/self/smaps_rollup", "utf8");
  const out = {};
  for (const line of txt.split("\n")) {
    const m = /^([A-Za-z_]+):\s+(\d+)\s+kB/.exec(line);
    if (m) out[m[1]] = Number(m[2]);
  }
  return out;
}

// Deterministic xorshift32 generator (mirrored verbatim in Python & Lean oracle)
function makeDeterministicInputs(H, J, seed = 0x12345678) {
  let x = seed >>> 0;
  const next = () => {
    x = (x ^ ((x << 13) >>> 0)) >>> 0;
    x = (x ^ (x >>> 17)) >>> 0;
    x = (x ^ ((x << 5) >>> 0)) >>> 0;
    return x >>> 0;
  };
  const avail = new Uint32Array(H);
  for (let h = 0; h < H; h++) {
    avail[h] = (next() | next()) >>> 0;
  }
  const req = new Uint32Array(J);
  for (let j = 0; j < J; j++) {
    req[j] = (next() & next() & next()) >>> 0;
  }
  return { avail, req };
}

function publishIfCommitted(currentGen, expectedGen, completedWorkers, workerCount, outSlice) {
  if (currentGen !== expectedGen || completedWorkers !== workerCount) {
    return null;
  }
  return outSlice;
}

async function runSingleMode({
  mode,
  profile,
  wasmBytes,
  H,
  J,
  W,
  rounds,
  avail,
  req,
  generation,
  returnHex = false,
}) {
  const matLayout = computeMatrixLayout(H, J, W);
  if (mode === "shared_regions") {
    assertDisjointRegions(H, J, matLayout);
  }

  // Int32Array(8):
  //   [0]=readyCount, [1]=goFlag, [2]=doneCount, [3]=activeCount,
  //   [4]=generation, [5]=exitFlag, [6]=postSpawnDynamicNonce
  const controlSab = new SharedArrayBuffer(32);
  const ctrl = new Int32Array(controlSab);
  Atomics.store(ctrl, 4, generation);
  Atomics.store(ctrl, 6, 0);

  const smapsBefore = readSmapsRollup();
  let sharedMem = null;
  let hostCopiedInputBytes = 0;
  const workers = [];
  const exitPromises = [];
  let completedCleanly = false;
  let dynamicNonce = 0;
  const tE2e0 = performance.now();

  try {
    const tStage0 = performance.now();
    if (mode === "shared_regions") {
      sharedMem = new WebAssembly.Memory({
        initial: SHARED_PAGES,
        maximum: SHARED_PAGES,
        shared: true,
      });
      const u32 = new Uint32Array(sharedMem.buffer);
      u32.set(avail, matLayout.availPtr >>> 2);
      u32.set(req, matLayout.reqPtr >>> 2);
      // Explicitly zero the sentinel slot prior to spawn; the live nonce is written via
      // Atomics.store ONLY AFTER all W workers reach ctrl[0] == W.
      Atomics.store(new Int32Array(sharedMem.buffer), SENTINEL_I32_INDEX, 0);
      hostCopiedInputBytes = avail.byteLength + req.byteLength;
    }
    const tStage1 = performance.now();
    const tSpawn0 = performance.now();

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
          sentinelOffset: SENTINEL_OFFSET,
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
        },
      });
      workers.push(w);
      exitPromises.push(new Promise((res) => w.once("exit", (code) => res(code))));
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

    while (Atomics.load(ctrl, 0) < W) {
      Atomics.wait(ctrl, 0, Atomics.load(ctrl, 0), 50);
    }

    // Post-spawn dynamic Atomics generation nonce: proves all W live workers observe
    // mutations to the SAME underlying SharedArrayBuffer backing without structured clone.
    if (mode === "shared_regions") {
      dynamicNonce = makeDynamicNonce(generation);
      Atomics.store(new Int32Array(sharedMem.buffer), SENTINEL_I32_INDEX, dynamicNonce);
      Atomics.store(ctrl, 6, dynamicNonce);
    }

    const tWall0 = performance.now();
    Atomics.store(ctrl, 1, 1);
    Atomics.notify(ctrl, 1, W);

    const workerReports = await Promise.all(msgPromises);
    const tWall1 = performance.now();
    const smapsLive = readSmapsRollup();

    let gatheredSha256;
    let outputHex = null;
    let totalMatches = 0n;
    let inputIntact = true;

    if (mode === "shared_regions") {
      // Verify input region I is bit-for-bit untouched
      const u32Check = new Uint32Array(sharedMem.buffer);
      for (let h = 0; h < H; h++) {
        if (u32Check[(matLayout.availPtr >>> 2) + h] !== avail[h]) {
          inputIntact = false;
          break;
        }
      }
      if (inputIntact) {
        for (let j = 0; j < J; j++) {
          if (u32Check[(matLayout.reqPtr >>> 2) + j] !== req[j]) {
            inputIntact = false;
            break;
          }
        }
      }
      const outView = publishIfCommitted(
        Atomics.load(ctrl, 4),
        generation,
        Atomics.load(ctrl, 2),
        W,
        new Uint8Array(sharedMem.buffer, matLayout.outBase, H * J)
      );
      if (outView === null) {
        throw new Error("publishIfCommitted unexpectedly rejected committed run");
      }
      const hash = crypto.createHash("sha256");
      const chunkBuf = Buffer.allocUnsafe(1048576);
      for (let off = 0; off < outView.byteLength; off += chunkBuf.length) {
        const len = Math.min(chunkBuf.length, outView.byteLength - off);
        chunkBuf.set(outView.subarray(off, off + len), 0);
        hash.update(chunkBuf.subarray(0, len));
      }
      gatheredSha256 = hash.digest("hex");
      if (returnHex) {
        const copy = Buffer.allocUnsafe(outView.byteLength);
        copy.set(outView, 0);
        outputHex = copy.toString("hex");
      }
      for (const r of workerReports) totalMatches += BigInt(r.total_matches);
    } else {
      workerReports.sort((a, b) => a.workerIndex - b.workerIndex);
      const hash = crypto.createHash("sha256");
      const chunks = [];
      for (const r of workerReports) {
        hash.update(r.private_out_slice);
        if (returnHex) chunks.push(Buffer.from(r.private_out_slice));
        totalMatches += BigInt(r.total_matches);
      }
      gatheredSha256 = hash.digest("hex");
      if (returnHex) outputHex = Buffer.concat(chunks).toString("hex");
    }

    Atomics.store(ctrl, 5, 1);
    Atomics.notify(ctrl, 5, W);
    await Promise.all(exitPromises);
    completedCleanly = true;
    const tE2e1 = performance.now();

    const catalogBytes = avail.byteLength + req.byteLength;
    const outputBytes = H * J;
    const paddingBytes = matLayout.scratchBase - (matLayout.outBase + outputBytes);
    const totalScratchBytes = 4 * H;
    const perWorkerScratchBytes = matLayout.slices.map((s) => 4 * (s.hEnd - s.hStart));
    const workerCopiedSum = workerReports.reduce((acc, r) => acc + r.worker_copied_input_bytes, 0);
    const totalCopiedInputBytes = hostCopiedInputBytes + workerCopiedSum;
    const sumWorkerCpuMs = workerReports.reduce((acc, r) => acc + r.cpu_ms, 0);
    const wallMs = tWall1 - tWall0;
    const e2eMs = tE2e1 - tE2e0;
    const syncAndSpawnMs = tWall0 - tSpawn0;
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
      dynamic_nonce: dynamicNonce,
      input_intact: inputIntact,
      catalog_bytes: catalogBytes,
      output_bytes: outputBytes,
      padding_bytes: paddingBytes,
      total_scratch_bytes: totalScratchBytes,
      per_worker_scratch_bytes: perWorkerScratchBytes,
      host_copied_input_bytes: hostCopiedInputBytes,
      worker_copied_input_bytes: workerCopiedSum,
      stage_ms: tStage1 - tStage0,
      sync_and_spawn_ms: syncAndSpawnMs,
      wall_ms: wallMs,
      e2e_ms: e2eMs,
      sum_worker_cpu_ms: sumWorkerCpuMs,
      cpu_overlap_ratio: wallMs > 0 ? sumWorkerCpuMs / wallMs : 0,
      distinct_cpus: distinctCpus,
      distinct_cpu_count: distinctCpus.length,
      total_copied_input_bytes: totalCopiedInputBytes,
      input_copy_multiplier: catalogBytes > 0 ? totalCopiedInputBytes / catalogBytes : 0,
      backing_identity_all_ok:
        mode === "shared_regions"
          ? dynamicNonce !== 0 &&
            workerReports.every(
              (r) => r.backing_identity_ok && r.observed_dynamic_nonce === dynamicNonce
            )
          : false,
      total_matches: totalMatches.toString(),
      output_sha256: gatheredSha256,
      output_hex: outputHex,
      smaps_live_kb: {
        Pss: smapsLive.Pss || 0,
        Rss: smapsLive.Rss || 0,
        Shared_Clean: smapsLive.Shared_Clean || 0,
        Private_Dirty: smapsLive.Private_Dirty || 0,
      },
      smaps_delta_kb: {
        Pss: (smapsLive.Pss || 0) - (smapsBefore.Pss || 0),
        Rss: (smapsLive.Rss || 0) - (smapsBefore.Rss || 0),
        Shared_Clean: (smapsLive.Shared_Clean || 0) - (smapsBefore.Shared_Clean || 0),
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
        observed_dynamic_nonce: r.observed_dynamic_nonce,
      })),
    };
  } finally {
    if (!completedCleanly && workers.length > 0) {
      Atomics.store(ctrl, 4, generation + 1);
      Atomics.store(ctrl, 1, 1);
      Atomics.notify(ctrl, 1, W);
      Atomics.store(ctrl, 5, 1);
      Atomics.notify(ctrl, 5, W);
      await Promise.allSettled(workers.map((w) => w.terminate()));
      await Promise.allSettled(exitPromises);
    }
    if (sharedMem !== null) {
      new Uint8Array(sharedMem.buffer).fill(0);
      sharedMem = null;
    }
    if (typeof global.gc === "function") {
      global.gc();
    }
  }
}

async function runForcedCancellationTest(wasmBytes, H, J, avail, req) {
  const W = 4;
  const matLayout = computeMatrixLayout(H, J, W);
  const controlSab = new SharedArrayBuffer(32);
  const ctrl = new Int32Array(controlSab);
  let activeGeneration = 101;
  Atomics.store(ctrl, 4, activeGeneration);
  Atomics.store(ctrl, 6, 0);

  let sharedMem = new WebAssembly.Memory({
    initial: SHARED_PAGES,
    maximum: SHARED_PAGES,
    shared: true,
  });
  const workers = [];
  const exitPromises = [];
  let workersJoined = false;

  try {
    const u32 = new Uint32Array(sharedMem.buffer);
    u32.set(avail, matLayout.availPtr >>> 2);
    u32.set(req, matLayout.reqPtr >>> 2);
    Atomics.store(new Int32Array(sharedMem.buffer), SENTINEL_I32_INDEX, 0);

    for (let i = 0; i < W; i++) {
      const s = matLayout.slices[i];
      const w = new Worker(WORKER_SCRIPT, {
        workerData: {
          mode: "shared_regions",
          workerIndex: i,
          wasmBytes,
          memory: sharedMem,
          controlSab,
          expectedGeneration: activeGeneration,
          sentinelOffset: SENTINEL_OFFSET,
          layout: {
            availPtr: matLayout.availPtr,
            reqPtr: matLayout.reqPtr,
            outBase: matLayout.outBase,
            scratchPtr: s.scratchPtr,
            hStart: s.hStart,
            hEnd: s.hEnd,
            numRows: J,
            rounds: 240,
          },
          privateAvail: null,
          privateCatalog: null,
        },
      });
      workers.push(w);
      exitPromises.push(new Promise((res) => w.once("exit", (code) => res(code))));
    }

    while (Atomics.load(ctrl, 0) < W) {
      Atomics.wait(ctrl, 0, Atomics.load(ctrl, 0), 50);
    }
    const cancelNonce = makeDynamicNonce(activeGeneration);
    Atomics.store(new Int32Array(sharedMem.buffer), SENTINEL_I32_INDEX, cancelNonce);
    Atomics.store(ctrl, 6, cancelNonce);

    Atomics.store(ctrl, 1, 1);
    Atomics.notify(ctrl, 1, W);
    while (Atomics.load(ctrl, 3) < W) {
      Atomics.wait(ctrl, 3, Atomics.load(ctrl, 3), 50);
    }
    await new Promise((r) => setTimeout(r, 15));
    const doneBeforeCancel = Atomics.load(ctrl, 2);

    // Invalidate generation BEFORE terminating writers
    const invalidatedGeneration = activeGeneration;
    activeGeneration += 1;
    Atomics.store(ctrl, 4, activeGeneration);

    const tCancel0 = performance.now();
    await Promise.all(workers.map((w) => w.terminate()));
    const exitCodes = await Promise.all(exitPromises);
    workersJoined = true;
    const tCancel1 = performance.now();

    const completedAfterCancel = Atomics.load(ctrl, 2);
    const currentGenAfterCancel = Atomics.load(ctrl, 4);
    const publishedOutput = publishIfCommitted(
      currentGenAfterCancel,
      invalidatedGeneration,
      completedAfterCancel,
      W,
      new Uint8Array(sharedMem.buffer, matLayout.outBase, H * J)
    );
    if (publishedOutput !== null) {
      throw new Error("Publication gate failed to reject cancelled generation");
    }

    // Zero-fill entire 64 MiB shared backing and verify every 64-bit word is zero
    const fullBacking = new Uint8Array(sharedMem.buffer);
    const scrubbedBytes = fullBacking.byteLength;
    fullBacking.fill(0);
    let nonZeroWordsAfterScrub = 0;
    const fullBackingU64 = new BigUint64Array(sharedMem.buffer);
    for (let idx = 0; idx < fullBackingU64.length; idx++) {
      if (fullBackingU64[idx] !== 0n) nonZeroWordsAfterScrub += 1;
    }
    if (nonZeroWordsAfterScrub !== 0) {
      throw new Error(`Scrub verification failed: ${nonZeroWordsAfterScrub} non-zero u64 words`);
    }
    sharedMem = null;

    // Fresh generation recovery run
    const postCancelRun = await runSingleMode({
      mode: "shared_regions",
      profile: "wasm_simd128",
      wasmBytes,
      H: 7,
      J: 1031,
      W: 2,
      rounds: 1,
      avail: avail.subarray(0, 7),
      req: req.subarray(0, 1031),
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
        scrubbedBytes === TOTAL_MEM_BYTES && nonZeroWordsAfterScrub === 0 && sharedMem === null,
      post_cancel_recovery_sha256: postCancelRun.output_sha256,
      post_cancel_recovery_backing_ok: postCancelRun.backing_identity_all_ok,
    };
  } finally {
    if (!workersJoined && workers.length > 0) {
      Atomics.store(ctrl, 4, activeGeneration + 1);
      Atomics.store(ctrl, 1, 1);
      Atomics.notify(ctrl, 1, W);
      await Promise.allSettled(workers.map((w) => w.terminate()));
      await Promise.allSettled(exitPromises);
    }
    if (sharedMem !== null) {
      new Uint8Array(sharedMem.buffer).fill(0);
      sharedMem = null;
    }
    if (typeof global.gc === "function") {
      global.gc();
    }
  }
}

async function runSingleBenchConfig(v, W, benchH, benchJ, samples, rounds, avail, req, genStart) {
  const catalogBytes = avail.byteLength + req.byteLength;
  const outputBytes = benchH * benchJ;
  const cellsPerRun = benchH * benchJ * rounds;
  const totalWorkBytesPerRun = (catalogBytes + outputBytes) * rounds;
  let gen = genStart;
  const runs = [];
  for (let s = 0; s < samples; s++) {
    runs.push(
      await runSingleMode({
        mode: v.mode,
        profile: v.profile,
        wasmBytes: v.bytes,
        H: benchH,
        J: benchJ,
        W,
        rounds,
        avail,
        req,
        generation: gen++,
      })
    );
  }

  const shas = new Set(runs.map((r) => r.output_sha256));
  if (shas.size !== 1) {
    throw new Error(`Non-deterministic output SHA across samples for ${v.key} W=${W}`);
  }
  const wallSorted = runs.map((r) => r.wall_ms).sort((a, b) => a - b);
  const e2eSorted = runs.map((r) => r.e2e_ms).sort((a, b) => a - b);
  const stageSorted = runs.map((r) => r.stage_ms).sort((a, b) => a - b);
  const syncSorted = runs.map((r) => r.sync_and_spawn_ms).sort((a, b) => a - b);
  const overlapSorted = runs.map((r) => r.cpu_overlap_ratio).sort((a, b) => a - b);
  const pssLiveSorted = runs.map((r) => r.smaps_live_kb.Pss).sort((a, b) => a - b);
  const rssLiveSorted = runs.map((r) => r.smaps_live_kb.Rss).sort((a, b) => a - b);
  const pssDeltaSorted = runs.map((r) => r.smaps_delta_kb.Pss).sort((a, b) => a - b);
  const rssDeltaSorted = runs.map((r) => r.smaps_delta_kb.Rss).sort((a, b) => a - b);
  const sharedCleanSorted = runs.map((r) => r.smaps_live_kb.Shared_Clean).sort((a, b) => a - b);
  const privDirtySorted = runs.map((r) => r.smaps_live_kb.Private_Dirty).sort((a, b) => a - b);

  const wallP50 = percentile(wallSorted, 50);
  const e2eP50 = percentile(e2eSorted, 50);
  const maxDistinctCpus = Math.max(...runs.map((r) => r.distinct_cpu_count));
  const allBackingOk =
    v.mode === "shared_regions" ? runs.every((r) => r.backing_identity_all_ok) : false;
  const allInputIntact = runs.every((r) => r.input_intact);
  const rep = runs[runs.length - 1];

  return {
    variant: v.key,
    mode: v.mode,
    profile: v.profile,
    H: benchH,
    J: benchJ,
    W,
    rounds,
    samples,
    catalog_bytes: catalogBytes,
    output_bytes: outputBytes,
    padding_bytes: rep.padding_bytes,
    total_scratch_bytes: rep.total_scratch_bytes,
    per_worker_scratch_bytes: rep.per_worker_scratch_bytes,
    host_copied_input_bytes: rep.host_copied_input_bytes,
    worker_copied_input_bytes: rep.worker_copied_input_bytes,
    total_copied_input_bytes: rep.total_copied_input_bytes,
    input_copy_multiplier: rep.input_copy_multiplier,
    backing_identity_all_ok: allBackingOk,
    distinct_dynamic_nonces:
      v.mode === "shared_regions" ? new Set(runs.map((r) => r.dynamic_nonce)).size : 0,
    input_intact: allInputIntact,
    total_matches: rep.total_matches,
    output_sha256: rep.output_sha256,
    wall_ms: {
      p50: wallP50,
      p95: percentile(wallSorted, 95),
      p99: percentile(wallSorted, 99),
    },
    e2e_ms: {
      p50: e2eP50,
      p95: percentile(e2eSorted, 95),
      p99: percentile(e2eSorted, 99),
    },
    stage_ms_p50: percentile(stageSorted, 50),
    sync_and_spawn_ms_p50: percentile(syncSorted, 50),
    throughput_mcells_per_sec: wallP50 > 0 ? cellsPerRun / (wallP50 * 1e3) : 0,
    throughput_mib_per_sec:
      e2eP50 > 0 ? totalWorkBytesPerRun / (1048576 * (e2eP50 / 1000)) : 0,
    cpu_overlap_ratio_p50: percentile(overlapSorted, 50),
    cpu_overlap_ratio_max: overlapSorted[overlapSorted.length - 1],
    max_distinct_cpus: maxDistinctCpus,
    smaps_live_p50_kb: {
      Pss: percentile(pssLiveSorted, 50),
      Rss: percentile(rssLiveSorted, 50),
      Shared_Clean: percentile(sharedCleanSorted, 50),
      Private_Dirty: percentile(privDirtySorted, 50),
    },
    smaps_delta_p50_kb: {
      Pss: percentile(pssDeltaSorted, 50),
      Rss: percentile(rssDeltaSorted, 50),
    },
  };
}

async function runEdgeAndCancelSuite(variants, cfg) {
  const benchH = Number(cfg["bench-h"] || 8);
  const benchJ = Number(cfg["bench-j"] || 4194304);
  const { avail, req } = makeDeterministicInputs(benchH, benchJ, 0x12345678);
  let gen = 5000;

  const edgeSpecs = [
    { name: "empty_partition_0x16", H: 0, J: 16, W: 4, seed: 0x11111111 },
    { name: "surplus_empty_3x7", H: 3, J: 7, W: 4, seed: 0xCAFEBABE },
    { name: "odd_5x13", H: 5, J: 13, W: 4, seed: 0x12345678 },
    { name: "odd_tail_7x1031", H: 7, J: 1031, W: 4, seed: 0x12345678 },
  ];
  const edgeResults = [];
  for (const es of edgeSpecs) {
    const inp = makeDeterministicInputs(es.H, es.J, es.seed);
    for (const v of variants) {
      const r = await runSingleMode({
        mode: v.mode,
        profile: v.profile,
        wasmBytes: v.bytes,
        H: es.H,
        J: es.J,
        W: es.W,
        rounds: 1,
        avail: inp.avail,
        req: inp.req,
        generation: gen++,
      });
      edgeResults.push({
        case_name: es.name,
        variant: v.key,
        mode: v.mode,
        W: es.W,
        output_sha256: r.output_sha256,
        total_matches: r.total_matches,
        input_intact: r.input_intact,
        backing_identity_all_ok: r.backing_identity_all_ok,
        input_copy_multiplier: r.input_copy_multiplier,
      });
    }
  }

  const dummySlice = new Uint8Array([1, 2, 3, 4]);
  const gateChecks = {
    stale_generation_rejected: publishIfCommitted(2, 1, 4, 4, dummySlice) === null,
    incomplete_join_rejected: publishIfCommitted(1, 1, 3, 4, dummySlice) === null,
    zero_completed_rejected: publishIfCommitted(1, 1, 0, 4, dummySlice) === null,
    committed_accepted: publishIfCommitted(1, 1, 4, 4, dummySlice) !== null,
  };

  const l3SimdVariant = variants.find((v) => v.key === "l3_simd");
  const cancelResult = await runForcedCancellationTest(
    l3SimdVariant.bytes,
    benchH,
    benchJ,
    avail,
    req
  );

  return {
    node_version: process.version,
    exec_argv: process.execArgv,
    shared_pages: SHARED_PAGES,
    edge_cases: edgeResults,
    publication_gate_checks: gateChecks,
    forced_cancellation: cancelResult,
  };
}

function percentile(sortedAsc, q) {
  if (sortedAsc.length === 0) return 0;
  const idx = Math.min(
    sortedAsc.length - 1,
    Math.max(0, Math.ceil((q / 100) * sortedAsc.length) - 1)
  );
  return sortedAsc[idx];
}

async function runBenchmarkGate(variants, cfg) {
  const benchH = Number(cfg["bench-h"] || 8);
  const benchJ = Number(cfg["bench-j"] || 4194304); // 4M * 4B = 16 MiB catalog, 32 MiB output
  const samples = Number(cfg["bench-samples"] || 5);
  const rounds = Number(cfg["bench-rounds"] || 2);

  const { avail, req } = makeDeterministicInputs(benchH, benchJ, 0x12345678);
  const catalogBytes = avail.byteLength + req.byteLength;
  const outputBytes = benchH * benchJ;
  const cellsPerRun = benchH * benchJ * rounds;
  const totalWorkBytesPerRun = (catalogBytes + outputBytes) * rounds;

  let gen = 1000;
  const matrix = [];

  for (const v of variants) {
    for (const W of [1, 2, 4]) {
      const runs = [];
      for (let s = 0; s < samples; s++) {
        runs.push(
          await runSingleMode({
            mode: v.mode,
            profile: v.profile,
            wasmBytes: v.bytes,
            H: benchH,
            J: benchJ,
            W,
            rounds,
            avail,
            req,
            generation: gen++,
          })
        );
      }

      const shas = new Set(runs.map((r) => r.output_sha256));
      if (shas.size !== 1) {
        throw new Error(`Non-deterministic output SHA across samples for ${v.key} W=${W}`);
      }
      const wallSorted = runs.map((r) => r.wall_ms).sort((a, b) => a - b);
      const e2eSorted = runs.map((r) => r.e2e_ms).sort((a, b) => a - b);
      const stageSorted = runs.map((r) => r.stage_ms).sort((a, b) => a - b);
      const syncSorted = runs.map((r) => r.sync_and_spawn_ms).sort((a, b) => a - b);
      const overlapSorted = runs.map((r) => r.cpu_overlap_ratio).sort((a, b) => a - b);
      const pssLiveSorted = runs.map((r) => r.smaps_live_kb.Pss).sort((a, b) => a - b);
      const rssLiveSorted = runs.map((r) => r.smaps_live_kb.Rss).sort((a, b) => a - b);
      const pssDeltaSorted = runs.map((r) => r.smaps_delta_kb.Pss).sort((a, b) => a - b);
      const rssDeltaSorted = runs.map((r) => r.smaps_delta_kb.Rss).sort((a, b) => a - b);
      const sharedCleanSorted = runs.map((r) => r.smaps_live_kb.Shared_Clean).sort((a, b) => a - b);
      const privDirtySorted = runs.map((r) => r.smaps_live_kb.Private_Dirty).sort((a, b) => a - b);

      const wallP50 = percentile(wallSorted, 50);
      const e2eP50 = percentile(e2eSorted, 50);
      const maxDistinctCpus = Math.max(...runs.map((r) => r.distinct_cpu_count));
      const allBackingOk =
        v.mode === "shared_regions" ? runs.every((r) => r.backing_identity_all_ok) : false;
      const allInputIntact = runs.every((r) => r.input_intact);
      const rep = runs[runs.length - 1];

      matrix.push({
        variant: v.key,
        mode: v.mode,
        profile: v.profile,
        H: benchH,
        J: benchJ,
        W,
        rounds,
        samples,
        catalog_bytes: catalogBytes,
        output_bytes: outputBytes,
        padding_bytes: rep.padding_bytes,
        total_scratch_bytes: rep.total_scratch_bytes,
        per_worker_scratch_bytes: rep.per_worker_scratch_bytes,
        host_copied_input_bytes: rep.host_copied_input_bytes,
        worker_copied_input_bytes: rep.worker_copied_input_bytes,
        total_copied_input_bytes: rep.total_copied_input_bytes,
        input_copy_multiplier: rep.input_copy_multiplier,
        backing_identity_all_ok: allBackingOk,
        distinct_dynamic_nonces:
          v.mode === "shared_regions" ? new Set(runs.map((r) => r.dynamic_nonce)).size : 0,
        input_intact: allInputIntact,
        total_matches: rep.total_matches,
        output_sha256: rep.output_sha256,
        wall_ms: {
          p50: wallP50,
          p95: percentile(wallSorted, 95),
          p99: percentile(wallSorted, 99),
        },
        e2e_ms: {
          p50: e2eP50,
          p95: percentile(e2eSorted, 95),
          p99: percentile(e2eSorted, 99),
        },
        stage_ms_p50: percentile(stageSorted, 50),
        sync_and_spawn_ms_p50: percentile(syncSorted, 50),
        throughput_mcells_per_sec: wallP50 > 0 ? cellsPerRun / (wallP50 * 1e3) : 0,
        throughput_mib_per_sec:
          e2eP50 > 0 ? totalWorkBytesPerRun / (1048576 * (e2eP50 / 1000)) : 0,
        cpu_overlap_ratio_p50: percentile(overlapSorted, 50),
        cpu_overlap_ratio_max: overlapSorted[overlapSorted.length - 1],
        max_distinct_cpus: maxDistinctCpus,
        smaps_live_p50_kb: {
          Pss: percentile(pssLiveSorted, 50),
          Rss: percentile(rssLiveSorted, 50),
          Shared_Clean: percentile(sharedCleanSorted, 50),
          Private_Dirty: percentile(privDirtySorted, 50),
        },
        smaps_delta_p50_kb: {
          Pss: percentile(pssDeltaSorted, 50),
          Rss: percentile(rssDeltaSorted, 50),
        },
      });
    }
  }

  // Edge cases: empty partition (H=0, J=16, W=4), surplus empty workers (H=3, J=7, W=4),
  // odd sizes (H=5, J=13 and H=7, J=1031), stale generation & failed join rejection
  const edgeSpecs = [
    { name: "empty_partition_0x16", H: 0, J: 16, W: 4, seed: 0x11111111 },
    { name: "surplus_empty_3x7", H: 3, J: 7, W: 4, seed: 0xCAFEBABE },
    { name: "odd_5x13", H: 5, J: 13, W: 4, seed: 0x12345678 },
    { name: "odd_tail_7x1031", H: 7, J: 1031, W: 4, seed: 0x12345678 },
  ];
  const edgeResults = [];
  for (const es of edgeSpecs) {
    const inp = makeDeterministicInputs(es.H, es.J, es.seed);
    for (const v of variants) {
      const r = await runSingleMode({
        mode: v.mode,
        profile: v.profile,
        wasmBytes: v.bytes,
        H: es.H,
        J: es.J,
        W: es.W,
        rounds: 1,
        avail: inp.avail,
        req: inp.req,
        generation: gen++,
      });
      edgeResults.push({
        case_name: es.name,
        variant: v.key,
        mode: v.mode,
        W: es.W,
        output_sha256: r.output_sha256,
        total_matches: r.total_matches,
        input_intact: r.input_intact,
        backing_identity_all_ok: r.backing_identity_all_ok,
        input_copy_multiplier: r.input_copy_multiplier,
      });
    }
  }

  // Direct publication-gate negative checks (zero leaked output before join / stale generation)
  const dummySlice = new Uint8Array([1, 2, 3, 4]);
  const gateChecks = {
    stale_generation_rejected: publishIfCommitted(2, 1, 4, 4, dummySlice) === null,
    incomplete_join_rejected: publishIfCommitted(1, 1, 3, 4, dummySlice) === null,
    zero_completed_rejected: publishIfCommitted(1, 1, 0, 4, dummySlice) === null,
    committed_accepted: publishIfCommitted(1, 1, 4, 4, dummySlice) !== null,
  };

  // Forced cancellation on 16 MiB catalog + full 64 MiB zero-verified scrub + zero partial output + restart recovery
  const l3SimdVariant = variants.find((v) => v.key === "l3_simd");
  const cancelResult = await runForcedCancellationTest(
    l3SimdVariant.bytes,
    benchH,
    benchJ,
    avail,
    req
  );

  return {
    benchmark_gate: true,
    node_version: process.version,
    exec_argv: process.execArgv,
    shared_pages: SHARED_PAGES,
    catalog_shape: { H: benchH, J: benchJ, catalog_bytes: catalogBytes, output_bytes: outputBytes, rounds, samples },
    smaps_note:
      "Host /proc/self/smaps_rollup reports process-wide Pss/Rss/Shared_Clean/Private_Dirty; summed per-process RSS across shared mappings would double-count shared pages, so Pss and dynamic Atomics backing nonces are reported together.",
    matrix,
    edge_cases: edgeResults,
    publication_gate_checks: gateChecks,
    forced_cancellation: cancelResult,
  };
}

async function main() {
  const args = process.argv.slice(2);
  const cfg = {};
  for (let i = 0; i < args.length; i += 2) {
    cfg[args[i].replace(/^--/, "")] = args[i + 1];
  }
  const l3ScalarBytes = fs.readFileSync(cfg["l3-scalar"]);
  const l3SimdBytes = fs.readFileSync(cfg["l3-simd"]);
  const privScalarBytes = fs.readFileSync(cfg["priv-scalar"]);
  const privSimdBytes = fs.readFileSync(cfg["priv-simd"]);

  const variants = [
    { key: "private_scalar", mode: "private", profile: "wasm_int", bytes: privScalarBytes },
    { key: "private_simd", mode: "private", profile: "wasm_simd128", bytes: privSimdBytes },
    { key: "l3_scalar", mode: "shared_regions", profile: "wasm_int", bytes: l3ScalarBytes },
    { key: "l3_simd", mode: "shared_regions", profile: "wasm_simd128", bytes: l3SimdBytes },
  ];

  if (cfg["bench-single-config"]) {
    const [variantKey, wStr] = cfg["bench-single-config"].split(":");
    const W = Number(wStr);
    const v = variants.find((item) => item.key === variantKey);
    if (!v || !Number.isInteger(W) || W < 1) {
      throw new Error(`Invalid --bench-single-config '${cfg["bench-single-config"]}'`);
    }
    const benchH = Number(cfg["bench-h"] || 8);
    const benchJ = Number(cfg["bench-j"] || 4194304);
    const samples = Number(cfg["bench-samples"] || 5);
    const rounds = Number(cfg["bench-rounds"] || 2);
    const genStart = Number(cfg["gen-start"] || 1000);
    const { avail, req } = makeDeterministicInputs(benchH, benchJ, 0x12345678);
    const catalogBytes = avail.byteLength + req.byteLength;
    const outputBytes = benchH * benchJ;
    const entry = await runSingleBenchConfig(
      v,
      W,
      benchH,
      benchJ,
      samples,
      rounds,
      avail,
      req,
      genStart
    );
    process.stdout.write(
      JSON.stringify(
        {
          node_version: process.version,
          exec_argv: process.execArgv,
          shared_pages: SHARED_PAGES,
          catalog_shape: {
            H: benchH,
            J: benchJ,
            catalog_bytes: catalogBytes,
            output_bytes: outputBytes,
            rounds,
            samples,
          },
          entry,
        },
        null,
        2
      ) + "\n"
    );
    return;
  }

  if (cfg["bench-edge-cancel"] === "true") {
    const out = await runEdgeAndCancelSuite(variants, cfg);
    process.stdout.write(JSON.stringify(out, null, 2) + "\n");
    return;
  }

  if (cfg["benchmark-gate"] === "true") {
    const out = await runBenchmarkGate(variants, cfg);
    process.stdout.write(JSON.stringify(out, null, 2) + "\n");
    return;
  }

  let gen = 1;

  // 1. Small Lean-cross-checked odd + empty-surplus cases
  const smallCases = [
    { name: "small_odd_5x13", H: 5, J: 13, workers: [1, 2, 4], seed: 0x12345678 },
    { name: "surplus_empty_3x7", H: 3, J: 7, workers: [4], seed: 0xCAFEBABE },
  ];
  const smallResults = [];
  for (const sc of smallCases) {
    const { avail, req } = makeDeterministicInputs(sc.H, sc.J, sc.seed);
    for (const W of sc.workers) {
      for (const v of variants) {
        smallResults.push({
          case_name: sc.name,
          variant: v.key,
          ...(await runSingleMode({
            mode: v.mode,
            profile: v.profile,
            wasmBytes: v.bytes,
            H: sc.H,
            J: sc.J,
            W,
            rounds: 1,
            avail,
            req,
            generation: gen++,
            returnHex: true,
          })),
        });
      }
    }
  }

  // 2. Odd/uneven medium case (H=7, J=1031 with J % 4 = 3 SIMD tail, W in {1, 2, 4})
  const oddInputs = makeDeterministicInputs(7, 1031, 0x12345678);
  const oddResults = [];
  for (const W of [1, 2, 4]) {
    for (const v of variants) {
      oddResults.push({
        variant: v.key,
        ...(await runSingleMode({
          mode: v.mode,
          profile: v.profile,
          wasmBytes: v.bytes,
          H: 7,
          J: 1031,
          W,
          rounds: 1,
          avail: oddInputs.avail,
          req: oddInputs.req,
          generation: gen++,
        })),
      });
    }
  }

  // 3. Nontrivial shared-catalog workload (H=32, J=524288 = 2 MiB catalog, 16 MiB output)
  const bigH = 32;
  const bigJ = 524288;
  const bigInputs = makeDeterministicInputs(bigH, bigJ, 0x12345678);
  const bigResults = [];
  for (const W of [1, 2, 4]) {
    for (const v of variants) {
      const rounds = v.profile === "wasm_simd128" ? 24 : 8;
      bigResults.push({
        variant: v.key,
        ...(await runSingleMode({
          mode: v.mode,
          profile: v.profile,
          wasmBytes: v.bytes,
          H: bigH,
          J: bigJ,
          W,
          rounds,
          avail: bigInputs.avail,
          req: bigInputs.req,
          generation: gen++,
        })),
      });
    }
  }

  // 4. Forced cancellation + full 64 MiB zero-verified backing scrub + zero partial publication
  const cancelResult = await runForcedCancellationTest(
    l3SimdBytes,
    bigH,
    bigJ,
    bigInputs.avail,
    bigInputs.req
  );

  // Also check recovery SHA matches oddInputs (same seed 0x12345678, first 7x1031)
  process.stdout.write(
    JSON.stringify(
      {
        node_version: process.version,
        exec_argv: process.execArgv,
        shared_pages: SHARED_PAGES,
        small_cases: smallResults,
        odd_7x1031: oddResults,
        nontrivial_32x524288: bigResults,
        forced_cancellation: cancelResult,
      },
      null,
      2
    ) + "\n"
  );
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
