;; Minimal fixed WASI frame adapter for warm persistent wasm_int_bulk_64m modules.
;; Imports ONLY:
;;   - wasi_snapshot_preview1.{fd_read, fd_write, proc_exit} (ZERO fs, net, env, clock, random)
;;   - app.memory (1024 pages = 64 MiB non-shared linear memory, re-exported as "memory")
;;   - app.handle_op(op: i32, in_len: i32) -> i32
;;
;; Framed binary protocol (WSC1, magic = 0x57534331), looping until clean EOF on stdin:
;;   Request header (16 B at 0x0000):  [magic:u32, op:u32, in_len:u32, flags:u32]
;;   Request body:
;;     op == 4 -> CHECKPOINT_BUF (0x01450000), max 1,048,596 B (allows testing 65,537-entry rejection)
;;     other   -> PUBLIC_IN_BASE (0x00010000), max 1,048,584 B (allows testing 1 MiB + 1 rejection)
;;   Response header (16 B at 0x0020): [magic:u32, status:i32, out_len:u32, delta_len:u32]
;;   Response body:
;;     status < 0 -> 0 bytes
;;     op == 3    -> out_len bytes from CHECKPOINT_BUF (0x01450000)
;;     other      -> out_len bytes from PUBLIC_OUT_BASE (0x00210000), then delta_len bytes from EFFECT_DELTA_BASE (0x00410000)
;;   NEVER reads or writes SECRET_BASE (0x02490000) or SECRET_GUARD_GAP (0x02450000).
(module
  (import "wasi_snapshot_preview1" "fd_read"
    (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write"
    (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit"
    (func $proc_exit (param i32)))
  (import "app" "memory" (memory 1024 1024))
  (import "app" "handle_op" (func $handle_op (param i32 i32) (result i32)))
  (export "memory" (memory 0))

  (func $read_exact (param $dst i32) (param $len i32) (result i32)
    (local $got i32)
    (local $err i32)
    (local $n i32)
    (if (i32.eqz (local.get $len)) (then (return (i32.const 1))))
    (local.set $got (i32.const 0))
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $got) (local.get $len)))
        (i32.store (i32.const 0x0040) (i32.add (local.get $dst) (local.get $got)))
        (i32.store (i32.const 0x0044) (i32.sub (local.get $len) (local.get $got)))
        (local.set $err (call $fd_read (i32.const 0) (i32.const 0x0040) (i32.const 1) (i32.const 0x0050)))
        (if (i32.ne (local.get $err) (i32.const 0))
          (then (return (i32.const -1))))
        (local.set $n (i32.load (i32.const 0x0050)))
        (if (i32.eqz (local.get $n))
          (then
            (if (i32.eqz (local.get $got))
              (then (return (i32.const 0)))
              (else (return (i32.const -1))))))
        (local.set $got (i32.add (local.get $got) (local.get $n)))
        (br $loop)))
    (i32.const 1))

  (func $write_exact (param $src i32) (param $len i32) (result i32)
    (local $sent i32)
    (local $err i32)
    (local $n i32)
    (if (i32.eqz (local.get $len)) (then (return (i32.const 1))))
    (local.set $sent (i32.const 0))
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $sent) (local.get $len)))
        (i32.store (i32.const 0x0040) (i32.add (local.get $src) (local.get $sent)))
        (i32.store (i32.const 0x0044) (i32.sub (local.get $len) (local.get $sent)))
        (local.set $err (call $fd_write (i32.const 1) (i32.const 0x0040) (i32.const 1) (i32.const 0x0050)))
        (if (i32.ne (local.get $err) (i32.const 0))
          (then (return (i32.const -1))))
        (local.set $n (i32.load (i32.const 0x0050)))
        (if (i32.eqz (local.get $n))
          (then (return (i32.const -1))))
        (local.set $sent (i32.add (local.get $sent) (local.get $n)))
        (br $loop)))
    (i32.const 1))

  (func (export "_start")
    (local $rc i32)
    (local $magic i32)
    (local $op i32)
    (local $in_len i32)
    (local $dst i32)
    (local $packed i32)
    (local $out_len i32)
    (local $delta_len i32)
    (local $out_src i32)

    (block $eof
      (loop $frame_loop
        (local.set $rc (call $read_exact (i32.const 0x0000) (i32.const 16)))
        (br_if $eof (i32.eqz (local.get $rc)))
        (if (i32.lt_s (local.get $rc) (i32.const 0))
          (then (call $proc_exit (i32.const 2))))

        (local.set $magic (i32.load (i32.const 0x0000)))
        (if (i32.ne (local.get $magic) (i32.const 0x57534331))
          (then (call $proc_exit (i32.const 3))))

        (local.set $op (i32.load (i32.const 0x0004)))
        (local.set $in_len (i32.load (i32.const 0x0008)))

        ;; Bound adapter reads strictly inside the 2 MiB / 16 MiB destination window
        (if (i32.eq (local.get $op) (i32.const 4))
          (then
            (if (i32.gt_u (local.get $in_len) (i32.const 2097152))
              (then (call $proc_exit (i32.const 4))))
            (local.set $dst (i32.const 0x01450000)))
          (else
            (if (i32.gt_u (local.get $in_len) (i32.const 2097152))
              (then (call $proc_exit (i32.const 4))))
            (local.set $dst (i32.const 0x00010000))))

        (if (i32.gt_u (local.get $in_len) (i32.const 0))
          (then
            (if (i32.ne (call $read_exact (local.get $dst) (local.get $in_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 5))))))

        (local.set $packed (call $handle_op (local.get $op) (local.get $in_len)))
        (if (i32.lt_s (local.get $packed) (i32.const 0))
          (then
            (i32.store (i32.const 0x0020) (i32.const 0x57534331))
            (i32.store (i32.const 0x0024) (local.get $packed))
            (i32.store (i32.const 0x0028) (i32.const 0))
            (i32.store (i32.const 0x002c) (i32.const 0))
            (if (i32.ne (call $write_exact (i32.const 0x0020) (i32.const 16)) (i32.const 1))
              (then (call $proc_exit (i32.const 6))))
            (br $frame_loop)))

        (local.set $out_len (i32.and (local.get $packed) (i32.const 0x00ffffff)))
        (local.set $delta_len (i32.shr_u (local.get $packed) (i32.const 24)))
        (if (i32.or (i32.gt_u (local.get $out_len) (i32.const 2097152))
                    (i32.gt_u (local.get $delta_len) (i32.const 64)))
          (then (call $proc_exit (i32.const 7))))

        (i32.store (i32.const 0x0020) (i32.const 0x57534331))
        (i32.store (i32.const 0x0024) (i32.const 0))
        (i32.store (i32.const 0x0028) (local.get $out_len))
        (i32.store (i32.const 0x002c) (local.get $delta_len))
        (if (i32.ne (call $write_exact (i32.const 0x0020) (i32.const 16)) (i32.const 1))
          (then (call $proc_exit (i32.const 8))))

        (local.set $out_src
          (select (i32.const 0x01450000) (i32.const 0x00210000) (i32.eq (local.get $op) (i32.const 3))))
        (if (i32.gt_u (local.get $out_len) (i32.const 0))
          (then
            (if (i32.ne (call $write_exact (local.get $out_src) (local.get $out_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 9))))))
        (if (i32.gt_u (local.get $delta_len) (i32.const 0))
          (then
            (if (i32.ne (call $write_exact (i32.const 0x00410000) (local.get $delta_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 10))))))

        (br $frame_loop)))
    (call $proc_exit (i32.const 0)))
)
