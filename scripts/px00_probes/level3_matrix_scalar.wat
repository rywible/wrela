;; PX-00 non-production probe fixture: Level 3 shared_regions_v1 scalar worker (wasm_int_v1)
;; Contract D Level 3 compliance:
;;   - ONLY guest import: one fixed-size shared linear memory (`env.memory`, initial == maximum == 1200 pages = 75 MiB)
;;   - ZERO guest atomics, ZERO guest threads, ZERO memory.grow, ZERO start function, ZERO active data segments
;;   - Reads ONLY frozen input I (`avail_ptr`, `req_ptr`)
;;   - Writes ONLY exclusive output region O_i (`out_base + h * num_rows + j` for h in [h_start, h_end))
;;     and exclusive scratch region S_i (`scratch_ptr + (h - h_start) * 4`)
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
    (local $req i32)
    (local $m i32)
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
            (local.set $row_out (i32.add (local.get $out_base) (i32.mul (local.get $h) (local.get $num_rows))))
            (local.set $row_cnt (i32.const 0))
            (local.set $j (i32.const 0))
            (block $j_done
              (loop $j_loop
                (br_if $j_done (i32.ge_u (local.get $j) (local.get $num_rows)))
                (local.set $req (i32.load (i32.add (local.get $req_ptr) (i32.shl (local.get $j) (i32.const 2)))))
                (local.set $m (i32.eq (i32.and (local.get $req) (local.get $avail)) (local.get $req)))
                (i32.store8 (i32.add (local.get $row_out) (local.get $j)) (local.get $m))
                (local.set $row_cnt (i32.add (local.get $row_cnt) (local.get $m)))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $j_loop)))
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
