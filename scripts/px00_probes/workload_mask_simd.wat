;; PX-00 non-production probe fixture: SIMD ordered U32 feature-mask batch (Contract D wasm_simd128)
;; Uses STRICTLY Contract D SIMD ops: i64x2.splat, v128.load, v128.and, i32x4.eq, i32x4.extract_lane.
;; Processes 4 u32 masks per iteration + scalar remainder tail (zero out-of-range reads).
(module
  (memory (export "memory") 8 8)

  (func (export "mask_batch") (param $req_ptr i32) (param $out_ptr i32) (param $n i32) (param $avail i32) (result i32)
    (local $j i32)
    (local $cnt i32)
    (local $avail64 i64)
    (local $vavail v128)
    (local $vreq v128)
    (local $veq v128)
    (local $m0 i32)
    (local $m1 i32)
    (local $m2 i32)
    (local $m3 i32)
    (local $req i32)

    ;; Broadcast u32 avail to 4 lanes using i64x2.splat((u64(avail)<<32) | u64(avail))
    (local.set $avail64
      (i64.or
        (i64.shl (i64.extend_i32_u (local.get $avail)) (i64.const 32))
        (i64.extend_i32_u (local.get $avail))))
    (local.set $vavail (i64x2.splat (local.get $avail64)))
    (local.set $j (i32.const 0))
    (local.set $cnt (i32.const 0))

    ;; Vectorized main loop: 4 u32 masks per iteration
    (block $vec_done
      (loop $vec_loop
        (br_if $vec_done (i32.gt_u (i32.add (local.get $j) (i32.const 4)) (local.get $n)))
        (local.set $vreq (v128.load align=1 (i32.add (local.get $req_ptr) (i32.shl (local.get $j) (i32.const 2)))))
        (local.set $veq (i32x4.eq (v128.and (local.get $vreq) (local.get $vavail)) (local.get $vreq)))

        (local.set $m0 (i32.and (i32x4.extract_lane 0 (local.get $veq)) (i32.const 1)))
        (local.set $m1 (i32.and (i32x4.extract_lane 1 (local.get $veq)) (i32.const 1)))
        (local.set $m2 (i32.and (i32x4.extract_lane 2 (local.get $veq)) (i32.const 1)))
        (local.set $m3 (i32.and (i32x4.extract_lane 3 (local.get $veq)) (i32.const 1)))

        (i32.store8 (i32.add (local.get $out_ptr) (local.get $j)) (local.get $m0))
        (i32.store8 (i32.add (local.get $out_ptr) (i32.add (local.get $j) (i32.const 1))) (local.get $m1))
        (i32.store8 (i32.add (local.get $out_ptr) (i32.add (local.get $j) (i32.const 2))) (local.get $m2))
        (i32.store8 (i32.add (local.get $out_ptr) (i32.add (local.get $j) (i32.const 3))) (local.get $m3))

        (local.set $cnt
          (i32.add (local.get $cnt)
            (i32.add (i32.add (local.get $m0) (local.get $m1))
                     (i32.add (local.get $m2) (local.get $m3)))))
        (local.set $j (i32.add (local.get $j) (i32.const 4)))
        (br $vec_loop)))

    ;; Scalar remainder tail (0..3 elements, strictly in-bounds)
    (block $tail_done
      (loop $tail_loop
        (br_if $tail_done (i32.ge_u (local.get $j) (local.get $n)))
        (local.set $req (i32.load align=1 (i32.add (local.get $req_ptr) (i32.shl (local.get $j) (i32.const 2)))))
        (local.set $m0 (i32.eq (i32.and (local.get $req) (local.get $avail)) (local.get $req)))
        (i32.store8 (i32.add (local.get $out_ptr) (local.get $j)) (local.get $m0))
        (local.set $cnt (i32.add (local.get $cnt) (local.get $m0)))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $tail_loop)))

    (local.get $cnt))
)
