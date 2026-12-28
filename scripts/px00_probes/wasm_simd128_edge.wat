;; PX-00 non-production probe fixture: Contract D wasm_simd128 edge cases
;; Exercises EVERY required Contract D SIMD instruction:
;;   v128.load, v128.store, v128.const,
;;   v128.and, v128.or, v128.xor, v128.not, v128.andnot,
;;   i32x4.eq, i32x4.extract_lane,
;;   i64x2.{splat, extract_lane, replace_lane, add, sub, mul, shl, shr_u}
;; Plus lane numbering/endianness, unaligned 16-byte loads/stores, and 1-byte OOB traps.
(module
  (memory (export "memory") 1 1)

  ;; Verify v128.const lane ordering & little-endian store/load
  (func (export "simd_endian_lane0") (result i64)
    (v128.store (i32.const 0)
      (v128.const i32x4 0x03020100 0x07060504 0x0b0a0908 0x0f0e0d0c))
    (i64x2.extract_lane 0 (v128.load (i32.const 0))))

  (func (export "simd_endian_lane1") (result i64)
    (v128.store (i32.const 0)
      (v128.const i32x4 0x03020100 0x07060504 0x0b0a0908 0x0f0e0d0c))
    (i64x2.extract_lane 1 (v128.load (i32.const 0))))

  (func (export "simd_endian_bytes") (result i32)
    (v128.store (i32.const 0)
      (v128.const i32x4 0x03020100 0x07060504 0x0b0a0908 0x0f0e0d0c))
    ;; Return (byte[0] << 8) | byte[15] => 0x000f = 15
    (i32.or (i32.shl (i32.load8_u (i32.const 0)) (i32.const 8))
            (i32.load8_u (i32.const 15))))

  ;; Bitwise ops: v128.and, v128.or, v128.xor, v128.not, v128.andnot
  (func (export "simd_bitwise") (param $a i64) (param $b i64) (result i64)
    (local $va v128)
    (local $vb v128)
    (local $r v128)
    (local.set $va (i64x2.replace_lane 1 (i64x2.splat (local.get $a)) (i64.xor (local.get $a) (i64.const 0x5555555555555555))))
    (local.set $vb (i64x2.replace_lane 1 (i64x2.splat (local.get $b)) (i64.xor (local.get $b) (i64.const 0xaaaaaaaaaaaaaaaa))))
    ;; Combine all 5 bitwise instructions deterministically
    (local.set $r
      (v128.xor
        (v128.or (v128.and (local.get $va) (local.get $vb))
                 (v128.andnot (local.get $va) (local.get $vb)))
        (v128.not (local.get $vb))))
    (i64.xor (i64x2.extract_lane 0 (local.get $r))
             (i64x2.extract_lane 1 (local.get $r))))

  ;; i32x4.eq + i32x4.extract_lane (lanes 0, 1, 2, 3) -> 4-bit mask
  (func (export "simd_i32x4_eq_mask") (param $a01 i64) (param $a23 i64) (param $b01 i64) (param $b23 i64) (result i32)
    (local $va v128)
    (local $vb v128)
    (local $eq v128)
    (local.set $va (i64x2.replace_lane 1 (i64x2.splat (local.get $a01)) (local.get $a23)))
    (local.set $vb (i64x2.replace_lane 1 (i64x2.splat (local.get $b01)) (local.get $b23)))
    (local.set $eq (i32x4.eq (local.get $va) (local.get $vb)))
    (i32.or
      (i32.or
        (i32.and (i32x4.extract_lane 0 (local.get $eq)) (i32.const 1))
        (i32.shl (i32.and (i32x4.extract_lane 1 (local.get $eq)) (i32.const 1)) (i32.const 1)))
      (i32.or
        (i32.shl (i32.and (i32x4.extract_lane 2 (local.get $eq)) (i32.const 1)) (i32.const 2))
        (i32.shl (i32.and (i32x4.extract_lane 3 (local.get $eq)) (i32.const 1)) (i32.const 3)))))

  ;; i64x2.{splat, replace_lane, add, sub, mul, extract_lane}
  (func (export "simd_i64x2_arith") (param $x0 i64) (param $x1 i64) (param $y0 i64) (param $y1 i64) (result i64)
    (local $vx v128)
    (local $vy v128)
    (local $acc v128)
    (local.set $vx (i64x2.replace_lane 1 (i64x2.splat (local.get $x0)) (local.get $x1)))
    (local.set $vy (i64x2.replace_lane 1 (i64x2.splat (local.get $y0)) (local.get $y1)))
    (local.set $acc
      (i64x2.sub
        (i64x2.add (i64x2.mul (local.get $vx) (local.get $vy)) (local.get $vx))
        (local.get $vy)))
    (i64.xor (i64x2.extract_lane 0 (local.get $acc))
             (i64x2.extract_lane 1 (local.get $acc))))

  ;; i64x2.shl and i64x2.shr_u (including shift-count masking mod 64)
  (func (export "simd_i64x2_shifts") (param $x0 i64) (param $x1 i64) (param $s i32) (result i64)
    (local $vx v128)
    (local $sl v128)
    (local $sr v128)
    (local.set $vx (i64x2.replace_lane 1 (i64x2.splat (local.get $x0)) (local.get $x1)))
    (local.set $sl (i64x2.shl (local.get $vx) (local.get $s)))
    (local.set $sr (i64x2.shr_u (local.get $vx) (local.get $s)))
    (i64.xor
      (i64.xor (i64x2.extract_lane 0 (local.get $sl)) (i64x2.extract_lane 1 (local.get $sl)))
      (i64.xor (i64x2.extract_lane 0 (local.get $sr)) (i64x2.extract_lane 1 (local.get $sr)))))

  ;; Unaligned 16-byte v128.store + v128.load at arbitrary address (tests boundary 65520 vs OOB 65521)
  (func (export "simd_mem_roundtrip") (param $addr i32) (param $lo i64) (param $hi i64) (result i64)
    (local $v v128)
    (local $loaded v128)
    (local.set $v (i64x2.replace_lane 1 (i64x2.splat (local.get $lo)) (local.get $hi)))
    (v128.store align=1 (local.get $addr) (local.get $v))
    (local.set $loaded (v128.load align=1 (local.get $addr)))
    (i64.xor (i64x2.extract_lane 0 (local.get $loaded))
             (i64x2.extract_lane 1 (local.get $loaded))))

  (func (export "simd_mem_load") (param $addr i32) (result i64)
    (local $loaded v128)
    (local.set $loaded (v128.load align=1 (local.get $addr)))
    (i64.xor (i64x2.extract_lane 0 (local.get $loaded))
             (i64x2.extract_lane 1 (local.get $loaded))))
)
