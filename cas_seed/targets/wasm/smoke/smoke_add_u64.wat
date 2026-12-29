;; Verified Private-ABI `wasm_int` Smoke Application
;;
;; Private-ABI compliance:
;;   - ZERO imports (100% import-free: no WASI, no host callbacks, no shared memory)
;;   - ZERO start function, ZERO data segments, ZERO floats, ZERO SIMD, ZERO atomics, ZERO memory.grow
;;   - Exports ONLY fixed bounded non-shared `memory` (36 pages = 2,359,296 B, standardPrivateLayout)
;;     and designated entry function `handle_frame(mode: i32, in_len: i32) -> i32`.
;;
;; Memory map (`WrelaTargets.Isa.WasmTarget.standardPrivateLayout`, 36 pages):
;;   0x000000 .. 0x000FFF : headerRegion  (4 KiB, adapter framing headers & iovecs - untouched by app)
;;   0x001000 .. 0x001FFF : stateRegion   (4 KiB, durable public state - untouched by pure smoke app)
;;   0x002000 .. 0x101FFF : inputRegion   (1 MiB, pure input payload: [a: u64_le, b: u64_le])
;;   0x104000 .. 0x203FFF : outputRegion  (1 MiB, pure output payload: [a + b: u64_le])
;;   0x206000 .. 0x209FFF : effectRegion  (16 KiB, effect records - empty for pure smoke app)
;;   0x20A000 .. 0x20DFFF : entropyRegion (16 KiB, explicit bounded entropy frame)
;;   0x20E000 .. 0x211FFF : secretRegion  (16 KiB, isolated secret memory - strictly untouched)
;;   0x212000 .. 0x23FFFF : scratchRegion (184 KiB, private scratch)
;;
;; Behavior:
;;   - Requires mode == 0 (pure frame) and in_len == 16 (two u64_le operands a, b).
;;   - Returns -1 if mode != 0, -2 if in_len != 16.
;;   - Computes wrapping 64-bit sum `a + b`, stores 8-byte little-endian result at 0x104000,
;;     and returns packed `(eff_len=0 << 24) | (out_len=8) == 8`.
(module
  (memory (export "memory") 36 36)

  (func (export "handle_frame") (param $mode i32) (param $in_len i32) (result i32)
    (if (i32.ne (local.get $mode) (i32.const 0))
      (then (return (i32.const -1))))
    (if (i32.ne (local.get $in_len) (i32.const 16))
      (then (return (i32.const -2))))
    (i64.store (i32.const 0x104000)
      (i64.add
        (i64.load (i32.const 0x002000))
        (i64.load (i32.const 0x002008))))
    (i32.const 8))
)
