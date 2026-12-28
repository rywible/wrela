;; PX-00 non-production probe fixture: import-free private-memory application (wasm_int_v1)
;; Contract D compliance:
;;   - ZERO imports (no WASI, no host callbacks, no shared memory)
;;   - ZERO start function
;;   - Exports ONLY bounded non-shared `memory` (34 pages = 2,228,224 B) and `handle_frame`
;;
;; Memory layout:
;;   0x000000 .. 0x000FFF : Adapter I/O scratch (NEVER touched by app)
;;   0x001000 .. 0x001FFF : STATE_BASE (32 bytes = 4 x u64: seq, bal_a, bal_b, acc)
;;   0x002000 .. 0x1020FF : IN_BASE    (up to 1,048,576 bytes payload)
;;   0x104000 .. 0x2040FF : OUT_BASE   (up to 1,048,576 bytes payload)
;;   0x206000 .. 0x206FFF : EFF_BASE   (up to 64 bytes effect/checksum metadata)
;;
;; Entry: handle_frame(mode: i32, in_len: i32) -> i32
;;   Returns packed (eff_len << 24) | out_len on success, or negative error code on reject/bounds error.
;;   mode == 0: Payload transform + 64-bit FNV-1a checksum (supports 0-byte empty & 1 MiB frames).
;;              Transforms IN_BASE[0..in_len] -> OUT_BASE[0..in_len], stores 8-byte checksum at EFF_BASE.
;;              Returns (8 << 24) | in_len.
;;   mode == 1: Bounded state round-trip (in_len == 32: [cmd:u64, arg0:u64, arg1:u64, arg2:u64]).
;;              cmd == 1 (transfer arg0 from bal_a to bal_b): accepts iff bal_a >= arg0 and bal_b + arg0 >= bal_b.
;;                Updates STATE_BASE in-place, writes 32-byte reply [0, seq', bal_a', bal_b'] to OUT_BASE,
;;                writes 32-byte effect [1, seq', arg0, bal_a'] to EFF_BASE, returns (32 << 24) | 32.
;;              cmd == 2 (deposit arg0 to bal_a): accepts iff bal_a + arg0 >= bal_a.
;;                Updates STATE_BASE, writes 32-byte reply to OUT_BASE, 32-byte effect [2, seq', arg0, bal_a'] to EFF_BASE.
;;              Rejection (insufficient funds or unknown cmd): leaves STATE_BASE untouched, emits 0 effects,
;;                writes 32-byte reply [1, seq, bal_a, bal_b] to OUT_BASE, returns (0 << 24) | 32.
(module
  (memory (export "memory") 34 34)

  (func (export "handle_frame") (param $mode i32) (param $in_len i32) (result i32)
    (local $i i32)
    (local $b i32)
    (local $h i64)
    (local $cmd i64)
    (local $arg0 i64)
    (local $seq i64)
    (local $bal_a i64)
    (local $bal_b i64)
    (local $acc i64)
    (local $new_a i64)
    (local $new_b i64)
    (local $new_seq i64)

    ;; Bounds check: 0 <= in_len <= 1048576
    (if (i32.or (i32.lt_s (local.get $in_len) (i32.const 0))
                (i32.gt_s (local.get $in_len) (i32.const 1048576)))
      (then (return (i32.const -1))))

    ;; mode == 0: empty or arbitrary payload up to 1 MiB -> deterministic transform + FNV-1a 64-bit checksum
    (if (i32.eqz (local.get $mode))
      (then
        (local.set $h (i64.const 0xcbf29ce484222325))
        (local.set $i (i32.const 0))
        (block $done0
          (loop $loop0
            (br_if $done0 (i32.ge_u (local.get $i) (local.get $in_len)))
            (local.set $b (i32.load8_u (i32.add (i32.const 0x002000) (local.get $i))))
            (local.set $h
              (i64.mul
                (i64.xor (local.get $h) (i64.extend_i32_u (local.get $b)))
                (i64.const 0x00000100000001b3)))
            (i32.store8
              (i32.add (i32.const 0x104000) (local.get $i))
              (i32.xor (local.get $b) (i32.xor (i32.and (local.get $i) (i32.const 0xff)) (i32.const 0xa5))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $loop0)))
        (i64.store (i32.const 0x206000) (local.get $h))
        (return (i32.or (i32.shl (i32.const 8) (i32.const 24)) (local.get $in_len)))))

    ;; mode == 1: bounded state + effect round-trip (requires in_len == 32)
    (if (i32.eq (local.get $mode) (i32.const 1))
      (then
        (if (i32.ne (local.get $in_len) (i32.const 32))
          (then (return (i32.const -2))))
        (local.set $cmd (i64.load (i32.const 0x002000)))
        (local.set $arg0 (i64.load (i32.const 0x002008)))
        (local.set $seq (i64.load (i32.const 0x001000)))
        (local.set $bal_a (i64.load (i32.const 0x001008)))
        (local.set $bal_b (i64.load (i32.const 0x001010)))
        (local.set $acc (i64.load (i32.const 0x001018)))

        ;; cmd == 1: transfer arg0 from bal_a to bal_b
        (if (i64.eq (local.get $cmd) (i64.const 1))
          (then
            (local.set $new_b (i64.add (local.get $bal_b) (local.get $arg0)))
            (if (i32.and (i64.ge_u (local.get $bal_a) (local.get $arg0))
                         (i64.ge_u (local.get $new_b) (local.get $bal_b)))
              (then
                (local.set $new_seq (i64.add (local.get $seq) (i64.const 1)))
                (local.set $new_a (i64.sub (local.get $bal_a) (local.get $arg0)))
                (i64.store (i32.const 0x001000) (local.get $new_seq))
                (i64.store (i32.const 0x001008) (local.get $new_a))
                (i64.store (i32.const 0x001010) (local.get $new_b))
                (i64.store (i32.const 0x001018) (i64.add (local.get $acc) (local.get $arg0)))
                ;; Reply: [status=0, seq', bal_a', bal_b']
                (i64.store (i32.const 0x104000) (i64.const 0))
                (i64.store (i32.const 0x104008) (local.get $new_seq))
                (i64.store (i32.const 0x104010) (local.get $new_a))
                (i64.store (i32.const 0x104018) (local.get $new_b))
                ;; Effect: [tag=1, seq', arg0, bal_a']
                (i64.store (i32.const 0x206000) (i64.const 1))
                (i64.store (i32.const 0x206008) (local.get $new_seq))
                (i64.store (i32.const 0x206010) (local.get $arg0))
                (i64.store (i32.const 0x206018) (local.get $new_a))
                (return (i32.or (i32.shl (i32.const 32) (i32.const 24)) (i32.const 32)))))))

        ;; cmd == 2: deposit arg0 into bal_a
        (if (i64.eq (local.get $cmd) (i64.const 2))
          (then
            (local.set $new_a (i64.add (local.get $bal_a) (local.get $arg0)))
            (if (i64.ge_u (local.get $new_a) (local.get $bal_a))
              (then
                (local.set $new_seq (i64.add (local.get $seq) (i64.const 1)))
                (i64.store (i32.const 0x001000) (local.get $new_seq))
                (i64.store (i32.const 0x001008) (local.get $new_a))
                (i64.store (i32.const 0x001010) (local.get $bal_b))
                (i64.store (i32.const 0x001018) (i64.add (local.get $acc) (local.get $arg0)))
                ;; Reply: [status=0, seq', bal_a', bal_b']
                (i64.store (i32.const 0x104000) (i64.const 0))
                (i64.store (i32.const 0x104008) (local.get $new_seq))
                (i64.store (i32.const 0x104010) (local.get $new_a))
                (i64.store (i32.const 0x104018) (local.get $bal_b))
                ;; Effect: [tag=2, seq', arg0, bal_a']
                (i64.store (i32.const 0x206000) (i64.const 2))
                (i64.store (i32.const 0x206008) (local.get $new_seq))
                (i64.store (i32.const 0x206010) (local.get $arg0))
                (i64.store (i32.const 0x206018) (local.get $new_a))
                (return (i32.or (i32.shl (i32.const 32) (i32.const 24)) (i32.const 32)))))))

        ;; Reject: state unchanged, 0 effects
        (i64.store (i32.const 0x104000) (i64.const 1))
        (i64.store (i32.const 0x104008) (local.get $seq))
        (i64.store (i32.const 0x104010) (local.get $bal_a))
        (i64.store (i32.const 0x104018) (local.get $bal_b))
        (return (i32.const 32))))

    (i32.const -3))
)
