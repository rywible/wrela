;; PX-00 non-production probe fixture: Level 3 shared_regions_v1 SIMD worker (Contract D wasm_simd128)
;; Contract D Level 3 compliance:
;;   - ONLY guest import: one fixed-size shared linear memory (`env.memory`, initial == maximum == 1200 pages = 75 MiB)
;;   - ZERO guest atomics, ZERO guest threads, ZERO memory.grow, ZERO start function, ZERO active data segments
;;   - Strictly Contract D SIMD ops: i64x2.splat, v128.load, v128.and, i32x4.eq, i32x4.extract_lane + scalar tail
(module
  (import "env" "memory" (memory 1200 1200 shared))

  (func (export "run_slice")
    (param $avail_ptr i32)
    (param $req_ptr i32)
    (param $out_base i32)
    (param $scratch_ptr i32)
    (param $h_start i32)
    (param $h_end i32)
    (param $num_rows i32)
    (param $rounds i32)
    (result i64)
    (local $r i32)
    (local $h i32)
    (local $j i32)
    (local $avail i32)
    (local $avail64 i64)
    (local $vavail v128)
    (local $vreq v128)
    (local $veq v128)
    (local $m0 i32)
    (local $m1 i32)
    (local $m2 i32)
    (local $m3 i32)
    (local $req i32)
    (local $row_out i32)
    (local $row_cnt i32)
    (local $total i64)

    (local.set $r (i32.const 0))
    (block $r_done
      (loop $r_loop
        (br_if $r_done (i32.ge_u (local.get $r) (local.get $rounds)))
        (local.set $total (i64.const 0))
        (local.set $h (local.get $h_start))
        (block $h_done
          (loop $h_loop
            (br_if $h_done (i32.ge_u (local.get $h) (local.get $h_end)))
            (local.set $avail (i32.load (i32.add (local.get $avail_ptr) (i32.shl (local.get $h) (i32.const 2)))))
            (local.set $avail64
              (i64.or (i64.shl (i64.extend_i32_u (local.get $avail)) (i64.const 32))
                      (i64.extend_i32_u (local.get $avail))))
            (local.set $vavail (i64x2.splat (local.get $avail64)))
            (local.set $row_out (i32.add (local.get $out_base) (i32.mul (local.get $h) (local.get $num_rows))))
            (local.set $row_cnt (i32.const 0))
            (local.set $j (i32.const 0))

            ;; Vectorized main loop: 4 u32 masks per iteration
            (block $vec_done
              (loop $vec_loop
                (br_if $vec_done (i32.gt_u (i32.add (local.get $j) (i32.const 4)) (local.get $num_rows)))
                (local.set $vreq (v128.load align=1 (i32.add (local.get $req_ptr) (i32.shl (local.get $j) (i32.const 2)))))
                (local.set $veq (i32x4.eq (v128.and (local.get $vreq) (local.get $vavail)) (local.get $vreq)))

                (local.set $m0 (i32.and (i32x4.extract_lane 0 (local.get $veq)) (i32.const 1)))
                (local.set $m1 (i32.and (i32x4.extract_lane 1 (local.get $veq)) (i32.const 1)))
                (local.set $m2 (i32.and (i32x4.extract_lane 2 (local.get $veq)) (i32.const 1)))
                (local.set $m3 (i32.and (i32x4.extract_lane 3 (local.get $veq)) (i32.const 1)))

                (i32.store8 (i32.add (local.get $row_out) (local.get $j)) (local.get $m0))
                (i32.store8 (i32.add (local.get $row_out) (i32.add (local.get $j) (i32.const 1))) (local.get $m1))
                (i32.store8 (i32.add (local.get $row_out) (i32.add (local.get $j) (i32.const 2))) (local.get $m2))
                (i32.store8 (i32.add (local.get $row_out) (i32.add (local.get $j) (i32.const 3))) (local.get $m3))

                (local.set $row_cnt
                  (i32.add (local.get $row_cnt)
                    (i32.add (i32.add (local.get $m0) (local.get $m1))
                             (i32.add (local.get $m2) (local.get $m3)))))
                (local.set $j (i32.add (local.get $j) (i32.const 4)))
                (br $vec_loop)))

            ;; Scalar remainder tail (0..3 rows, strictly in-bounds)
            (block $tail_done
              (loop $tail_loop
                (br_if $tail_done (i32.ge_u (local.get $j) (local.get $num_rows)))
                (local.set $req (i32.load (i32.add (local.get $req_ptr) (i32.shl (local.get $j) (i32.const 2)))))
                (local.set $m0 (i32.eq (i32.and (local.get $req) (local.get $avail)) (local.get $req)))
                (i32.store8 (i32.add (local.get $row_out) (local.get $j)) (local.get $m0))
                (local.set $row_cnt (i32.add (local.get $row_cnt) (local.get $m0)))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $tail_loop)))

            (i32.store
              (i32.add (local.get $scratch_ptr) (i32.shl (i32.sub (local.get $h) (local.get $h_start)) (i32.const 2)))
              (local.get $row_cnt))
            (local.set $total (i64.add (local.get $total) (i64.extend_i32_u (local.get $row_cnt))))
            (local.set $h (i32.add (local.get $h) (i32.const 1)))
            (br $h_loop)))
        (local.set $r (i32.add (local.get $r) (i32.const 1)))
        (br $r_loop)))
    (local.get $total))
)
