// PX-00 non-production probe harness: Node/V8 runner for edge cases, SIMD workloads, and direct framing
import fs from "node:fs";
import crypto from "node:crypto";
import { performance } from "node:perf_hooks";

function readSmapsRollup() {
  const txt = fs.readFileSync("/proc/self/smaps_rollup", "utf8");
  const out = {};
  for (const line of txt.split("\n")) {
    const m = /^([A-Za-z_]+):\s+(\d+)\s+kB/.exec(line);
    if (m) out[m[1]] = Number(m[2]);
  }
  return out;
}

function parseArgVal(arg) {
  if (arg.type === "i32") return Number(arg.value) | 0;
  if (arg.type === "i64") return BigInt.asIntN(64, BigInt(arg.value));
  throw new Error(`unsupported arg type: ${arg.type}`);
}

function formatRetVal(val, retType) {
  if (retType === "i32") return { type: "i32", value: (Number(val) | 0).toString() };
  if (retType === "i64") return { type: "i64", value: BigInt.asIntN(64, BigInt(val)).toString() };
  throw new Error(`unsupported ret type: ${retType}`);
}

function runEdgeCases(wasmPath, casesPath) {
  const wasmBytes = fs.readFileSync(wasmPath);
  const cases = JSON.parse(fs.readFileSync(casesPath, "utf8"));
  const mod = new WebAssembly.Module(wasmBytes);
  const results = [];
  for (const tc of cases) {
    // Fresh instance per test case so memory/state is clean and matches wasmtime/W3C
    const inst = new WebAssembly.Instance(mod, {});
    const fn = inst.exports[tc.func];
    if (typeof fn !== "function") {
      throw new Error(`missing export ${tc.func}`);
    }
    const args = tc.args.map(parseArgVal);
    try {
      const res = fn(...args);
      results.push({
        name: tc.name,
        outcome: "return",
        result: formatRetVal(res, tc.ret_type),
      });
    } catch (err) {
      results.push({
        name: tc.name,
        outcome: "trap",
        error: String(err && err.message ? err.message : err),
      });
    }
  }
  return results;
}

function runWorkloads(dotScalarPath, dotSimdPath, maskScalarPath, maskSimdPath, specPath) {
  const spec = JSON.parse(fs.readFileSync(specPath, "utf8"));
  const dotScalarMod = new WebAssembly.Module(fs.readFileSync(dotScalarPath));
  const dotSimdMod = new WebAssembly.Module(fs.readFileSync(dotSimdPath));
  const maskScalarMod = new WebAssembly.Module(fs.readFileSync(maskScalarPath));
  const maskSimdMod = new WebAssembly.Module(fs.readFileSync(maskSimdPath));

  const dotResults = [];
  for (const tc of spec.dot_cases) {
    const aVals = tc.a;
    const bVals = tc.b;
    const n = aVals.length;
    const runOne = (mod) => {
      const inst = new WebAssembly.Instance(mod, {});
      const mem = new DataView(inst.exports.memory.buffer);
      const aPtr = 0;
      const bPtr = 131072; // 128 KiB offset
      for (let i = 0; i < n; i++) {
        mem.setUint16(aPtr + i * 2, aVals[i], true);
        mem.setUint16(bPtr + i * 2, bVals[i], true);
      }
      const res = inst.exports.dot_u16(aPtr, bPtr, n);
      return BigInt.asUintN(64, res).toString();
    };
    dotResults.push({
      name: tc.name,
      n,
      scalar: runOne(dotScalarMod),
      simd: runOne(dotSimdMod),
    });
  }

  const maskResults = [];
  for (const tc of spec.mask_cases) {
    const reqs = tc.required;
    const avail = tc.available >>> 0;
    const n = reqs.length;
    const runOne = (mod) => {
      const inst = new WebAssembly.Instance(mod, {});
      const buf = inst.exports.memory.buffer;
      const dv = new DataView(buf);
      const u8 = new Uint8Array(buf);
      const reqPtr = 0;
      const outPtr = 262144; // 256 KiB offset
      for (let i = 0; i < n; i++) {
        dv.setUint32(reqPtr + i * 4, reqs[i] >>> 0, true);
      }
      const cnt = inst.exports.mask_batch(reqPtr, outPtr, n, avail | 0) >>> 0;
      const outBytes = u8.slice(outPtr, outPtr + n);
      const outSha = crypto.createHash("sha256").update(outBytes).digest("hex");
      return { count: cnt, out_sha256: outSha, out_head: Array.from(outBytes.slice(0, 16)) };
    };
    maskResults.push({
      name: tc.name,
      n,
      scalar: runOne(maskScalarMod),
      simd: runOne(maskSimdMod),
    });
  }

  return { dot: dotResults, mask: maskResults };
}

function runFramingDirect(appWasmPath, payloadPath, warmSamples) {
  const appBytes = fs.readFileSync(appWasmPath);
  const payload1MiB = fs.readFileSync(payloadPath);
  const mod = new WebAssembly.Module(appBytes);
  const inst = new WebAssembly.Instance(mod, {});
  const mem = new Uint8Array(inst.exports.memory.buffer);
  const dv = new DataView(inst.exports.memory.buffer);
  const handleFrame = inst.exports.handle_frame;

  const STATE_BASE = 0x001000;
  const IN_BASE = 0x002000;
  const OUT_BASE = 0x104000;
  const EFF_BASE = 0x206000;

  function execMode0(payloadBuf) {
    const t0 = performance.now();
    if (payloadBuf.length > 0) {
      mem.set(payloadBuf, IN_BASE);
    }
    const packed = handleFrame(0, payloadBuf.length);
    const outLen = packed & 0x00ffffff;
    const effLen = (packed >>> 24) & 0xff;
    const outCopy = mem.slice(OUT_BASE, OUT_BASE + outLen);
    const effCopy = mem.slice(EFF_BASE, EFF_BASE + effLen);
    const t1 = performance.now();
    return {
      ms: t1 - t0,
      packed,
      outLen,
      effLen,
      outSha256: crypto.createHash("sha256").update(outCopy).digest("hex"),
      checksumHex: Buffer.from(effCopy).toString("hex"),
    };
  }

  function execStateRoundtrip(stateBytes, cmdBytes) {
    const t0 = performance.now();
    mem.set(stateBytes, STATE_BASE);
    mem.set(cmdBytes, IN_BASE);
    const packed = handleFrame(1, cmdBytes.length);
    const outLen = packed & 0x00ffffff;
    const effLen = (packed >>> 24) & 0xff;
    const postState = mem.slice(STATE_BASE, STATE_BASE + 32);
    const reply = mem.slice(OUT_BASE, OUT_BASE + outLen);
    const eff = mem.slice(EFF_BASE, EFF_BASE + effLen);
    const t1 = performance.now();
    return {
      ms: t1 - t0,
      packed,
      outLen,
      effLen,
      postStateHex: Buffer.from(postState).toString("hex"),
      replyHex: Buffer.from(reply).toString("hex"),
      effHex: Buffer.from(eff).toString("hex"),
    };
  }

  // Deterministic initial state [seq=10, bal_a=1000, bal_b=250, acc=500]
  const initState = Buffer.alloc(32);
  initState.writeBigUInt64LE(10n, 0);
  initState.writeBigUInt64LE(1000n, 8);
  initState.writeBigUInt64LE(250n, 16);
  initState.writeBigUInt64LE(500n, 24);

  // Command: transfer 175 from bal_a to bal_b (accepted)
  const cmdAccept = Buffer.alloc(32);
  cmdAccept.writeBigUInt64LE(1n, 0);
  cmdAccept.writeBigUInt64LE(175n, 8);

  // Command: transfer 5000 (rejected: insufficient funds)
  const cmdReject = Buffer.alloc(32);
  cmdReject.writeBigUInt64LE(1n, 0);
  cmdReject.writeBigUInt64LE(5000n, 8);

  // Warmup
  for (let i = 0; i < 3; i++) {
    execMode0(Buffer.alloc(0));
    execMode0(payload1MiB);
    execStateRoundtrip(initState, cmdAccept);
  }

  const emptySamples = [];
  let emptyLast = null;
  for (let i = 0; i < warmSamples; i++) {
    emptyLast = execMode0(Buffer.alloc(0));
    emptySamples.push(emptyLast.ms);
  }

  const mibSamples = [];
  let mibLast = null;
  for (let i = 0; i < warmSamples; i++) {
    mibLast = execMode0(payload1MiB);
    mibSamples.push(mibLast.ms);
  }

  const stateSamples = [];
  let stateLast = null;
  for (let i = 0; i < warmSamples; i++) {
    stateLast = execStateRoundtrip(initState, cmdAccept);
    stateSamples.push(stateLast.ms);
  }
  const stateReject = execStateRoundtrip(initState, cmdReject);

  return {
    empty: {
      samples_ms: emptySamples,
      out_len: emptyLast.outLen,
      out_sha256: emptyLast.outSha256,
      checksum_hex: emptyLast.checksumHex,
    },
    mib_1: {
      samples_ms: mibSamples,
      out_len: mibLast.outLen,
      out_sha256: mibLast.outSha256,
      checksum_hex: mibLast.checksumHex,
    },
    state_accept: {
      samples_ms: stateSamples,
      post_state_hex: stateLast.postStateHex,
      reply_hex: stateLast.replyHex,
      eff_hex: stateLast.effHex,
    },
    state_reject: {
      post_state_hex: stateReject.postStateHex,
      reply_hex: stateReject.replyHex,
      eff_hex: stateReject.effHex,
    },
    smaps_rollup_kb: readSmapsRollup(),
  };
}

const cmd = process.argv[2];
if (cmd === "edge") {
  const out = runEdgeCases(process.argv[3], process.argv[4]);
  process.stdout.write(JSON.stringify(out));
} else if (cmd === "workloads") {
  const out = runWorkloads(
    process.argv[3],
    process.argv[4],
    process.argv[5],
    process.argv[6],
    process.argv[7]
  );
  process.stdout.write(JSON.stringify(out));
} else if (cmd === "framing") {
  const out = runFramingDirect(process.argv[3], process.argv[4], Number(process.argv[5] || 10));
  process.stdout.write(JSON.stringify(out));
} else {
  throw new Error(`unknown subcommand: ${cmd}`);
}
