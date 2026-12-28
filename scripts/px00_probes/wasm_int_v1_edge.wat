;; PX-00 non-production probe fixture: wasm_int_v1 edge cases
;; Import-free, bounded 1-page non-shared memory, no start function, no SIMD, no floats.
(module
  (memory (export "memory") 1 1)

  ;; i32 arithmetic pack: add/sub/mul with wraparound
  (func (export "i32_add") (param i32 i32) (result i32)
    (i32.add (local.get 0) (local.get 1)))
  (func (export "i32_sub") (param i32 i32) (result i32)
    (i32.sub (local.get 0) (local.get 1)))
  (func (export "i32_mul") (param i32 i32) (result i32)
    (i32.mul (local.get 0) (local.get 1)))
  (func (export "i32_div_s") (param i32 i32) (result i32)
    (i32.div_s (local.get 0) (local.get 1)))
  (func (export "i32_div_u") (param i32 i32) (result i32)
    (i32.div_u (local.get 0) (local.get 1)))
  (func (export "i32_rem_s") (param i32 i32) (result i32)
    (i32.rem_s (local.get 0) (local.get 1)))
  (func (export "i32_rem_u") (param i32 i32) (result i32)
    (i32.rem_u (local.get 0) (local.get 1)))

  ;; i32 shifts (shift count masked mod 32)
  (func (export "i32_shl") (param i32 i32) (result i32)
    (i32.shl (local.get 0) (local.get 1)))
  (func (export "i32_shr_u") (param i32 i32) (result i32)
    (i32.shr_u (local.get 0) (local.get 1)))
  (func (export "i32_shr_s") (param i32 i32) (result i32)
    (i32.shr_s (local.get 0) (local.get 1)))

  ;; i32 bitops & comparisons
  (func (export "i32_bitops") (param i32 i32) (result i32)
    (i32.xor
      (i32.add
        (i32.clz (local.get 0))
        (i32.add (i32.ctz (local.get 1)) (i32.popcnt (i32.or (local.get 0) (local.get 1)))))
      (i32.rotl (i32.and (local.get 0) (local.get 1)) (i32.const 7))))

  ;; i64 arithmetic
  (func (export "i64_add") (param i64 i64) (result i64)
    (i64.add (local.get 0) (local.get 1)))
  (func (export "i64_sub") (param i64 i64) (result i64)
    (i64.sub (local.get 0) (local.get 1)))
  (func (export "i64_mul") (param i64 i64) (result i64)
    (i64.mul (local.get 0) (local.get 1)))
  (func (export "i64_div_s") (param i64 i64) (result i64)
    (i64.div_s (local.get 0) (local.get 1)))
  (func (export "i64_div_u") (param i64 i64) (result i64)
    (i64.div_u (local.get 0) (local.get 1)))
  (func (export "i64_rem_s") (param i64 i64) (result i64)
    (i64.rem_s (local.get 0) (local.get 1)))
  (func (export "i64_rem_u") (param i64 i64) (result i64)
    (i64.rem_u (local.get 0) (local.get 1)))

  ;; i64 shifts (shift count masked mod 64)
  (func (export "i64_shl") (param i64 i64) (result i64)
    (i64.shl (local.get 0) (local.get 1)))
  (func (export "i64_shr_u") (param i64 i64) (result i64)
    (i64.shr_u (local.get 0) (local.get 1)))
  (func (export "i64_shr_s") (param i64 i64) (result i64)
    (i64.shr_s (local.get 0) (local.get 1)))

  ;; conversions: wrap, extend_s, extend_u
  (func (export "conv_roundtrip") (param i64) (result i64)
    (local $lo i32)
    (local.set $lo (i32.wrap_i64 (local.get 0)))
    (i64.xor (i64.extend_i32_s (local.get $lo)) (i64.extend_i32_u (local.get $lo))))

  ;; Unaligned loads/stores & endianness check
  (func (export "mem_unaligned_i32") (param $addr i32) (param $val i32) (result i32)
    (i32.store align=1 (local.get $addr) (local.get $val))
    (i32.load align=1 (local.get $addr)))

  (func (export "mem_unaligned_i64") (param $addr i32) (param $val i64) (result i64)
    (i64.store align=1 (local.get $addr) (local.get $val))
    (i64.load align=1 (local.get $addr)))

  (func (export "mem_load8_u") (param $addr i32) (result i32)
    (i32.load8_u (local.get $addr)))

  (func (export "mem_load32") (param $addr i32) (result i32)
    (i32.load align=1 (local.get $addr)))

  (func (export "mem_load64") (param $addr i32) (result i64)
    (i64.load align=1 (local.get $addr)))

  (func (export "mem_store32") (param $addr i32) (param $val i32) (result i32)
    (i32.store align=1 (local.get $addr) (local.get $val))
    (i32.load align=1 (local.get $addr)))

  ;; Direct call helper for structured control flow test
  (func $abs_diff (param $x i32) (param $y i32) (result i32)
    (select
      (i32.sub (local.get $x) (local.get $y))
      (i32.sub (local.get $y) (local.get $x))
      (i32.ge_u (local.get $x) (local.get $y))))

  ;; Structured block / loop / br / br_if / select / direct call (Euclidean GCD)
  (func (export "ctrl_gcd") (param $a i32) (param $b i32) (result i32)
    (local $tmp i32)
    (block $done
      (loop $step
        (br_if $done (i32.eqz (local.get $b)))
        (local.set $tmp (i32.rem_u (local.get $a) (local.get $b)))
        (local.set $a (local.get $b))
        (local.set $b (local.get $tmp))
        (br $step)))
    ;; Exercise select + direct call on result
    (i32.add (local.get $a) (i32.mul (i32.const 0) (call $abs_diff (local.get $a) (i32.const 1)))))

  ;; Explicit trap
  (func (export "explicit_trap") (result i32)
    (unreachable))
)
