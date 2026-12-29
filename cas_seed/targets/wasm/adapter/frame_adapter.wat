;; Fixed Identity-Bound WASI Private-ABI Frame Adapter
;;
;; Restricted Adapter Profile (`WrelaTargets.Isa.WasmTarget.WasmFrameAdapterProfile`):
;;   - Imports STRICTLY:
;;       1. wasi_snapshot_preview1.fd_read   : (i32, i32, i32, i32) -> (i32)
;;       2. wasi_snapshot_preview1.fd_write  : (i32, i32, i32, i32) -> (i32)
;;       3. wasi_snapshot_preview1.proc_exit : (i32) -> ()
;;       4. app.memory                       : non-shared memory (36, 36)
;;       5. app.handle_frame                 : (i32, i32) -> (i32)
;;   - Re-exports `app.memory` as `"memory"` (zero-extra-copy WASI stdio framing)
;;     and exports `_start : () -> ()`.
;;   - ZERO filesystem, network, environment, clock, or RNG capabilities.
;;   - ZERO own memory, ZERO start section, ZERO tables/globals/data, ZERO floats/SIMD/atomics/memory.grow.
;;   - NEVER reads or writes `secretRegion` (`0x20E000..0x211FFF`).
;;
;; Framed binary wire protocol (loops until clean EOF on stdin; supports cold 1-shot & warm streaming):
;;   Request header  (16 B at 0x0000): [magic=0x57524631, mode:u32, in_len:u32, state_len:u32]
;;   Request body:   state_len B -> stateRegion (0x001000), in_len B -> inputRegion (0x002000)
;;   Response header (20 B at 0x0020): [magic=0x57524631, status:i32, out_len:u32, state_len:u32, eff_len:u32]
;;   Response body:  state_len B from stateRegion (0x001000),
;;                   out_len B   from outputRegion (0x104000),
;;                   eff_len B   from effectRegion (0x206000)
(module
  (import "wasi_snapshot_preview1" "fd_read"
    (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write"
    (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit"
    (func $proc_exit (param i32)))
  (import "app" "memory" (memory 36 36))
  (import "app" "handle_frame" (func $handle_frame (param i32 i32) (result i32)))
  (export "memory" (memory 0))

  ;; Adapter I/O scratch inside headerRegion (0x0000..0x0FFF):
  ;;   0x0000..0x000F : request header (16 B)
  ;;   0x0020..0x0033 : response header (20 B)
  ;;   0x0040..0x0047 : iovec (ptr:u32, len:u32)
  ;;   0x0050..0x0053 : nread / nwritten

  ;; Read exactly `len` bytes from stdin into `dst`.
  ;; Returns: 1 = read `len` bytes, 0 = clean EOF at byte 0, -1 = error / truncated EOF.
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

  ;; Write exactly `len` bytes from `src` to stdout. Returns 1 on success, -1 on error.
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
    (local $mode i32)
    (local $in_len i32)
    (local $state_len i32)
    (local $packed i32)
    (local $out_len i32)
    (local $eff_len i32)

    (block $eof
      (loop $frame_loop
        (local.set $rc (call $read_exact (i32.const 0x0000) (i32.const 16)))
        (br_if $eof (i32.eqz (local.get $rc)))
        (if (i32.lt_s (local.get $rc) (i32.const 0))
          (then (call $proc_exit (i32.const 2))))

        (local.set $magic (i32.load (i32.const 0x0000)))
        (if (i32.ne (local.get $magic) (i32.const 0x57524631))
          (then (call $proc_exit (i32.const 3))))

        (local.set $mode (i32.load (i32.const 0x0004)))
        (local.set $in_len (i32.load (i32.const 0x0008)))
        (local.set $state_len (i32.load (i32.const 0x000c)))

        ;; Validate framing bounds strictly against standardPrivateLayout before reading
        (if (i32.gt_u (local.get $in_len) (i32.const 1048576))
          (then (call $proc_exit (i32.const 4))))
        (if (i32.gt_u (local.get $state_len) (i32.const 4096))
          (then (call $proc_exit (i32.const 5))))

        ;; Read optional public state frame into stateRegion (0x001000)
        (if (i32.gt_u (local.get $state_len) (i32.const 0))
          (then
            (if (i32.ne (call $read_exact (i32.const 0x001000) (local.get $state_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 6))))))

        ;; Read input payload directly into inputRegion (0x002000)
        (if (i32.gt_u (local.get $in_len) (i32.const 0))
          (then
            (if (i32.ne (call $read_exact (i32.const 0x002000) (local.get $in_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 7))))))

        ;; Invoke import-free application entry point
        (local.set $packed (call $handle_frame (local.get $mode) (local.get $in_len)))
        (if (i32.lt_s (local.get $packed) (i32.const 0))
          (then
            (i32.store (i32.const 0x0020) (i32.const 0x57524631))
            (i32.store (i32.const 0x0024) (local.get $packed))
            (i32.store (i32.const 0x0028) (i32.const 0))
            (i32.store (i32.const 0x002c) (i32.const 0))
            (i32.store (i32.const 0x0030) (i32.const 0))
            (if (i32.ne (call $write_exact (i32.const 0x0020) (i32.const 20)) (i32.const 1))
              (then (call $proc_exit (i32.const 8))))
            (br $frame_loop)))

        (local.set $out_len (i32.and (local.get $packed) (i32.const 0x00ffffff)))
        (local.set $eff_len (i32.shr_u (local.get $packed) (i32.const 24)))
        (if (i32.or (i32.gt_u (local.get $out_len) (i32.const 1048576))
                    (i32.gt_u (local.get $eff_len) (i32.const 16384)))
          (then (call $proc_exit (i32.const 9))))

        ;; Write 20-byte response header + public state + output + effects (NEVER secretRegion)
        (i32.store (i32.const 0x0020) (i32.const 0x57524631))
        (i32.store (i32.const 0x0024) (i32.const 0))
        (i32.store (i32.const 0x0028) (local.get $out_len))
        (i32.store (i32.const 0x002c) (local.get $state_len))
        (i32.store (i32.const 0x0030) (local.get $eff_len))

        (if (i32.ne (call $write_exact (i32.const 0x0020) (i32.const 20)) (i32.const 1))
          (then (call $proc_exit (i32.const 10))))
        (if (i32.gt_u (local.get $state_len) (i32.const 0))
          (then
            (if (i32.ne (call $write_exact (i32.const 0x001000) (local.get $state_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 11))))))
        (if (i32.gt_u (local.get $out_len) (i32.const 0))
          (then
            (if (i32.ne (call $write_exact (i32.const 0x104000) (local.get $out_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 12))))))
        (if (i32.gt_u (local.get $eff_len) (i32.const 0))
          (then
            (if (i32.ne (call $write_exact (i32.const 0x206000) (local.get $eff_len)) (i32.const 1))
              (then (call $proc_exit (i32.const 13))))))

        (br $frame_loop)))
    (call $proc_exit (i32.const 0)))
)
