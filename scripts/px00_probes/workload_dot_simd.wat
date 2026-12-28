;; PX-00 non-production probe fixture: SIMD U16 dot product -> exact U64 sum (Contract D wasm_simd128)
;; Uses STRICTLY Contract D SIMD ops: v128.load, v128.const, v128.and,
;; i64x2.splat, i64x2.shr_u, i64x2.mul, i64x2.add, i64x2.extract_lane.
;; Processes 8 u16 elements per 16-byte v128.load with exact widening to u64 before lane mul,
;; plus scalar remainder tail for n % 8 (zero out-of-range reads).
(module
  (memory (export "memory") 4 4)

  (func (export "dot_u16") (param $a_ptr i32) (param $b_ptr i32) (param $n i32) (result i64)
    (local $i i32)
    (local $off i32)
    (local $va v128)
    (local $vb v128)
    (local $mask16 v128)
    (local $vacc v128)
    (local $acc i64)

    (local.set $i (i32.const 0))
    (local.set $mask16 (v128.const i64x2 0x000000000000ffff 0x000000000000ffff))
    (local.set $vacc (i64x2.splat (i64.const 0)))

    ;; Vectorized main loop: 8 u16s (16 bytes) per iteration
    (block $vec_done
      (loop $vec_loop
        (br_if $vec_done (i32.gt_u (i32.add (local.get $i) (i32.const 8)) (local.get $n)))
        (local.set $off (i32.shl (local.get $i) (i32.const 1)))
        (local.set $va (v128.load align=1 (i32.add (local.get $a_ptr) (local.get $off))))
        (local.set $vb (v128.load align=1 (i32.add (local.get $b_ptr) (local.get $off))))

        ;; sub-lanes (0, 4)
        (local.set $vacc
          (i64x2.add (local.get $vacc)
            (i64x2.mul
              (v128.and (local.get $va) (local.get $mask16))
              (v128.and (local.get $vb) (local.get $mask16)))))
        ;; sub-lanes (1, 5)
        (local.set $vacc
          (i64x2.add (local.get $vacc)
            (i64x2.mul
              (v128.and (i64x2.shr_u (local.get $va) (i32.const 16)) (local.get $mask16))
              (v128.and (i64x2.shr_u (local.get $vb) (i32.const 16)) (local.get $mask16)))))
        ;; sub-lanes (2, 6)
        (local.set $vacc
          (i64x2.add (local.get $vacc)
            (i64x2.mul
              (v128.and (i64x2.shr_u (local.get $va) (i32.const 32)) (local.get $mask16))
              (v128.and (i64x2.shr_u (local.get $vb) (i32.const 32)) (local.get $mask16)))))
        ;; sub-lanes (3, 7)
        (local.set $vacc
          (i64x2.add (local.get $vacc)
            (i64x2.mul
              (i64x2.shr_u (local.get $va) (i32.const 48))
              (i64x2.shr_u (local.get $vb) (i32.const 48)))))

        (local.set $i (i32.add (local.get $i) (i32.const 8)))
        (br $vec_loop)))

    ;; Reduce 2x u64 lanes
    (local.set $acc
      (i64.add (i64x2.extract_lane 0 (local.get $vacc))
               (i64x2.extract_lane 1 (local.get $vacc))))

    ;; Scalar remainder tail (0..7 elements, strictly in-bounds)
    (block $tail_done
      (loop $tail_loop
        (br_if $tail_done (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $off (i32.shl (local.get $i) (i32.const 1)))
        (local.set $acc
          (i64.add (local.get $acc)
            (i64.mul
              (i64.load16_u (i32.add (local.get $a_ptr) (local.get $off)))
              (i64.load16_u (i32.add (local.get $b_ptr) (local.get $off))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $tail_loop)))

    (local.get $acc))
)
