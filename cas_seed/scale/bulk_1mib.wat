;; Import-free private-memory wasm_int bulk 1 MiB byte-framing fixture.
;; Profile: wasm_int_bulk_64m (1,024 pages = 64 MiB non-shared bounded linear memory).
;; ZERO imports, ZERO floats, ZERO SIMD, ZERO threads/shared memory, ZERO start function.
;;
;; Memory map (exact match to WrelaScale.wasmIntBulk64m):
;;   0x0000_0000 .. 0x0000_FFFF : Adapter scratch (64 KiB, untouched by app)
;;   0x0001_0000 .. 0x0020_FFFF : PUBLIC_IN_BASE    (2 MiB)
;;   0x0021_0000 .. 0x0040_FFFF : PUBLIC_OUT_BASE   (2 MiB)
;;   0x0041_0000 .. 0x0044_FFFF : EFFECT_DELTA_BASE (256 KiB)
;;   0x0045_0000 .. 0x0144_FFFF : RESIDENT_BASE     (16 MiB)
;;   0x0145_0000 .. 0x0244_FFFF : CHECKPOINT_BUF    (16 MiB)
;;   0x0245_0000 .. 0x0248_FFFF : SECRET_GUARD_GAP  (256 KiB, never touched)
;;   0x0249_0000 .. 0x024C_FFFF : SECRET_BASE       (256 KiB, isolated secret canary)
;;   0x024D_0000 .. 0x03FF_FFFF : SCRATCH_STACK     (27,840 KiB)
;;
;; Exported entry: handle_op(op: i32, in_len: i32) -> i32
;;   op == 0: Deterministic 0..=1,048,576 byte framing transform + 64-bit FNV-1a checksum.
;;            Rejects in_len < 0 or in_len > 1_048_576 with -1 (over_capacity).
;;            Transforms PUBLIC_IN[i] -> PUBLIC_OUT[i] = b ^ ((i & 0xff) ^ 0xa5),
;;            writes 8-byte FNV-1a checksum to EFFECT_DELTA_BASE, never reads SECRET_BASE.
;;            Returns (8 << 24) | in_len.
;;   op == 6: Test-only secret canary install (writes 8 bytes from PUBLIC_IN to SECRET_BASE).
;;            Returns 0 (0 public out bytes, 0 delta bytes).
(module
  (memory (export "memory") 1024 1024)

  (func (export "handle_op") (param $op i32) (param $in_len i32) (result i32)
    (local $i i32)
    (local $b i32)
    (local $h i64)

    ;; op == 6: install 8-byte secret canary in SECRET_BASE (0x02490000)
    (if (i32.eq (local.get $op) (i32.const 6))
      (then
        (if (i32.ne (local.get $in_len) (i32.const 8))
          (then (return (i32.const -2))))
        (i64.store (i32.const 0x02490000) (i64.load (i32.const 0x00010000)))
        (return (i32.const 0))))

    ;; Only op == 0 is supported by bulk_1mib
    (if (i32.ne (local.get $op) (i32.const 0))
      (then (return (i32.const -3))))

    ;; Exact max-payload boundary check: 0 <= in_len <= 1,048,576 (1 MiB)
    (if (i32.or (i32.lt_s (local.get $in_len) (i32.const 0))
                (i32.gt_s (local.get $in_len) (i32.const 1048576)))
      (then (return (i32.const -1))))

    ;; Deterministic FNV-1a 64-bit checksum + byte transform over PUBLIC_IN -> PUBLIC_OUT
    (local.set $h (i64.const 0xcbf29ce484222325))
    (local.set $i (i32.const 0))
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $i) (local.get $in_len)))
        (local.set $b (i32.load8_u (i32.add (i32.const 0x00010000) (local.get $i))))
        (local.set $h
          (i64.mul
            (i64.xor (local.get $h) (i64.extend_i32_u (local.get $b)))
            (i64.const 0x00000100000001b3)))
        (i32.store8
          (i32.add (i32.const 0x00210000) (local.get $i))
          (i32.xor (local.get $b) (i32.xor (i32.and (local.get $i) (i32.const 0xff)) (i32.const 0xa5))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)))

    ;; Write 8-byte checksum to EFFECT_DELTA_BASE (0x00410000)
    (i64.store (i32.const 0x00410000) (local.get $h))
    ;; Return packed (eff_len=8 << 24) | out_len=in_len
    (i32.or (i32.shl (i32.const 8) (i32.const 24)) (local.get $in_len)))
)
