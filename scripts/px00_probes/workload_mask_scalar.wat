;; PX-00 non-production probe fixture: scalar ordered U32 feature-mask batch (wasm_int_v1)
;; Computes out[j] = ((required[j] & available) == required[j]) ? 1 : 0 in exact catalog order.
(module
  (memory (export "memory") 8 8)

  (func (export "mask_batch") (param $req_ptr i32) (param $out_ptr i32) (param $n i32) (param $avail i32) (result i32)
    (local $j i32)
    (local $req i32)
    (local $m i32)
    (local $cnt i32)
    (local.set $j (i32.const 0))
    (local.set $cnt (i32.const 0))
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $j) (local.get $n)))
        (local.set $req (i32.load align=1 (i32.add (local.get $req_ptr) (i32.shl (local.get $j) (i32.const 2)))))
        (local.set $m (i32.eq (i32.and (local.get $req) (local.get $avail)) (local.get $req)))
        (i32.store8 (i32.add (local.get $out_ptr) (local.get $j)) (local.get $m))
        (local.set $cnt (i32.add (local.get $cnt) (local.get $m)))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $loop)))
    (local.get $cnt))
)
