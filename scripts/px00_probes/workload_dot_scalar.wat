;; PX-00 non-production probe fixture: scalar U16 dot product -> exact U64 sum (wasm_int_v1)
;; Memory layout (4 pages = 256 KiB):
;;   a[0..n]: u16 array at a_ptr
;;   b[0..n]: u16 array at b_ptr
(module
  (memory (export "memory") 4 4)

  (func (export "dot_u16") (param $a_ptr i32) (param $b_ptr i32) (param $n i32) (result i64)
    (local $i i32)
    (local $off i32)
    (local $acc i64)
    (local.set $i (i32.const 0))
    (local.set $acc (i64.const 0))
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $off (i32.shl (local.get $i) (i32.const 1)))
        (local.set $acc
          (i64.add
            (local.get $acc)
            (i64.mul
              (i64.load16_u (i32.add (local.get $a_ptr) (local.get $off)))
              (i64.load16_u (i32.add (local.get $b_ptr) (local.get $off))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)))
    (local.get $acc))
)
