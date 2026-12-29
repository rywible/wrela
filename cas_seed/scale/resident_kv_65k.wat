;; Import-free private-memory wasm_int O(1) resident keyed-map service (up to 65,536 keys).
;; Profile: wasm_int_bulk_64m (1,024 pages = 64 MiB non-shared bounded linear memory).
;; ZERO imports, ZERO floats, ZERO SIMD, ZERO threads/shared memory, ZERO start function.
;;
;; Memory map (exact match to WrelaScale.wasmIntBulk64m):
;;   0x0000_0000 .. 0x0000_FFFF : Adapter scratch (64 KiB, untouched by app)
;;   0x0001_0000 .. 0x0020_FFFF : PUBLIC_IN_BASE    (2 MiB)
;;   0x0021_0000 .. 0x0040_FFFF : PUBLIC_OUT_BASE   (2 MiB)
;;   0x0041_0000 .. 0x0044_FFFF : EFFECT_DELTA_BASE (256 KiB; 29-byte canonical MapDeltaOp.put)
;;   0x0045_0000 .. 0x0144_FFFF : RESIDENT_BASE     (16 MiB):
;;       +0x0000: occupied: u64
;;       +0x0008: seq: u64
;;       +0x0010: epoch: u64 (default 1)
;;       +0x0018: schema_version: u64 (default 1)
;;       +0x0040 + 16*k (0 <= k < 65536): [present: u64, value: u64]  (1 MiB direct-indexed table)
;;   0x0145_0000 .. 0x0244_FFFF : CHECKPOINT_BUF    (16 MiB; canonical [count:u32, (k:u64, v:u64)*])
;;   0x0245_0000 .. 0x0248_FFFF : SECRET_GUARD_GAP  (256 KiB, never touched)
;;   0x0249_0000 .. 0x024C_FFFF : SECRET_BASE       (256 KiB, isolated secret canary)
;;
;; Operations:
;;   op == 1 (replace_key): in_len == 16 ([key:u64, val:u64] at PUBLIC_IN_BASE).
;;       Rejects key >= 65536 with -1.
;;       O(1) direct-indexed slot update: touches EXACTLY 1 resident slot (16 bytes),
;;       NO full-state scan and NO full-state copy!
;;       Writes 16-byte reply [seq':u64, touched_slots:u64 (=1)] at PUBLIC_OUT_BASE.
;;       Writes 29-byte canonical delta (schema:u32=1, epoch:u32, seq':u32, tag:u8=1, key:u64, val:u64)
;;       at EFFECT_DELTA_BASE matching WrelaCore.Core.ResidentDelta.encodeMapDeltaBytes byte-for-byte.
;;       Returns (29 << 24) | 16.
;;   op == 2 (get_key): in_len == 8 ([key:u64] at PUBLIC_IN_BASE).
;;       Rejects key >= 65536 with -1.
;;       Writes 16-byte reply [present:u64, val:u64] at PUBLIC_OUT_BASE. Returns 16.
;;   op == 3 (export_checkpoint): in_len == 0.
;;       Exports canonical sorted [count:u32_le] || [(key:u64_le, val:u64_le); count] into CHECKPOINT_BUF.
;;       Returns out_len = 4 + 16 * occupied (delta_len = 0).
;;   op == 4 (import_checkpoint): canonical bytes at CHECKPOINT_BUF (length == in_len).
;;       Validates in_len >= 4, count <= 65536, in_len == 4 + 16 * count, strictly ascending keys < 65536.
;;       Populates direct-indexed resident table cleanly, sets occupied = count, seq = 0, epoch = 1, schema = 1.
;;       Returns 0 on success, -1 on count > 65536, -2 on malformed/truncated/unsorted checkpoint.
;;   op == 6 (set_secret_canary): in_len == 8 ([canary:u64] at PUBLIC_IN_BASE -> SECRET_BASE).
;;       Returns 0. Never leaked into PUBLIC_OUT, EFFECT_DELTA, or CHECKPOINT_BUF.
(module
  (memory (export "memory") 1024 1024)

  (func (export "handle_op") (param $op i32) (param $in_len i32) (result i32)
    (local $key i64)
    (local $val i64)
    (local $slot_addr i32)
    (local $present i64)
    (local $occ i64)
    (local $seq i64)
    (local $epoch i64)
    (local $schema i64)
    (local $k i32)
    (local $count i32)
    (local $expected_len i32)
    (local $prev_key i64)
    (local $has_prev i32)
    (local $ptr i32)

    ;; op == 1: O(1) single-key fixed-width replacement
    (if (i32.eq (local.get $op) (i32.const 1))
      (then
        (if (i32.ne (local.get $in_len) (i32.const 16))
          (then (return (i32.const -2))))
        (local.set $key (i64.load (i32.const 0x00010000)))
        (local.set $val (i64.load (i32.const 0x00010008)))
        (if (i64.ge_u (local.get $key) (i64.const 65536))
          (then (return (i32.const -1))))

        ;; Initialize epoch/schema defaults on first write if zero
        (local.set $epoch (i64.load (i32.const 0x00450010)))
        (if (i64.eqz (local.get $epoch))
          (then
            (local.set $epoch (i64.const 1))
            (i64.store (i32.const 0x00450010) (local.get $epoch))))
        (local.set $schema (i64.load (i32.const 0x00450018)))
        (if (i64.eqz (local.get $schema))
          (then
            (local.set $schema (i64.const 1))
            (i64.store (i32.const 0x00450018) (local.get $schema))))

        ;; Direct-indexed slot address: 0x00450040 + 16 * key (EXACTLY 1 slot touched!)
        (local.set $slot_addr
          (i32.add (i32.const 0x00450040) (i32.shl (i32.wrap_i64 (local.get $key)) (i32.const 4))))
        (local.set $present (i64.load (local.get $slot_addr)))
        (if (i64.eqz (local.get $present))
          (then
            (local.set $occ (i64.load (i32.const 0x00450000)))
            (if (i64.ge_u (local.get $occ) (i64.const 65536))
              (then (return (i32.const -1))))
            (i64.store (i32.const 0x00450000) (i64.add (local.get $occ) (i64.const 1)))
            (i64.store (local.get $slot_addr) (i64.const 1))))
        (i64.store (i32.add (local.get $slot_addr) (i32.const 8)) (local.get $val))

        ;; Advance monotonic seq
        (local.set $seq (i64.add (i64.load (i32.const 0x00450008)) (i64.const 1)))
        (i64.store (i32.const 0x00450008) (local.get $seq))

        ;; Public reply (16 B at PUBLIC_OUT_BASE = 0x00210000): [seq': u64, touched_slots: u64 = 1]
        (i64.store (i32.const 0x00210000) (local.get $seq))
        (i64.store (i32.const 0x00210008) (i64.const 1))

        ;; Canonical 29-byte MapDeltaOp.put at EFFECT_DELTA_BASE = 0x00410000:
        ;;   +0..4  : schemaVersion (u32 LE)
        ;;   +4..8  : epoch (u32 LE)
        ;;   +8..12 : seq (u32 LE)
        ;;   +12    : opTag = 1 (put)
        ;;   +13..21: key (u64 LE, unaligned byte-safe store)
        ;;   +21..29: val (u64 LE, unaligned byte-safe store)
        (i32.store (i32.const 0x00410000) (i32.wrap_i64 (local.get $schema)))
        (i32.store (i32.const 0x00410004) (i32.wrap_i64 (local.get $epoch)))
        (i32.store (i32.const 0x00410008) (i32.wrap_i64 (local.get $seq)))
        (i32.store8 (i32.const 0x0041000c) (i32.const 1))
        (i64.store align=1 (i32.const 0x0041000d) (local.get $key))
        (i64.store align=1 (i32.const 0x00410015) (local.get $val))

        ;; Return packed (delta_len=29 << 24) | out_len=16
        (return (i32.or (i32.shl (i32.const 29) (i32.const 24)) (i32.const 16)))))

    ;; op == 2: O(1) single-key lookup
    (if (i32.eq (local.get $op) (i32.const 2))
      (then
        (if (i32.ne (local.get $in_len) (i32.const 8))
          (then (return (i32.const -2))))
        (local.set $key (i64.load (i32.const 0x00010000)))
        (if (i64.ge_u (local.get $key) (i64.const 65536))
          (then (return (i32.const -1))))
        (local.set $slot_addr
          (i32.add (i32.const 0x00450040) (i32.shl (i32.wrap_i64 (local.get $key)) (i32.const 4))))
        (i64.store (i32.const 0x00210000) (i64.load (local.get $slot_addr)))
        (i64.store (i32.const 0x00210008) (i64.load (i32.add (local.get $slot_addr) (i32.const 8))))
        (return (i32.const 16))))

    ;; op == 3: Canonical full-checkpoint export into CHECKPOINT_BUF (0x01450000)
    (if (i32.eq (local.get $op) (i32.const 3))
      (then
        (if (i32.ne (local.get $in_len) (i32.const 0))
          (then (return (i32.const -2))))
        (local.set $count (i32.const 0))
        (local.set $ptr (i32.const 0x01450004))
        (local.set $k (i32.const 0))
        (block $exp_done
          (loop $exp_loop
            (br_if $exp_done (i32.ge_u (local.get $k) (i32.const 65536)))
            (local.set $slot_addr (i32.add (i32.const 0x00450040) (i32.shl (local.get $k) (i32.const 4))))
            (if (i64.ne (i64.load (local.get $slot_addr)) (i64.const 0))
              (then
                (i64.store align=4 (local.get $ptr) (i64.extend_i32_u (local.get $k)))
                (i64.store align=4 (i32.add (local.get $ptr) (i32.const 8))
                  (i64.load (i32.add (local.get $slot_addr) (i32.const 8))))
                (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
                (local.set $count (i32.add (local.get $count) (i32.const 1)))))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $exp_loop)))
        (i32.store (i32.const 0x01450000) (local.get $count))
        (return (i32.add (i32.const 4) (i32.shl (local.get $count) (i32.const 4))))))

    ;; op == 4: Canonical full-checkpoint import from CHECKPOINT_BUF (0x01450000)
    (if (i32.eq (local.get $op) (i32.const 4))
      (then
        (if (i32.lt_s (local.get $in_len) (i32.const 4))
          (then (return (i32.const -2))))
        (local.set $count (i32.load (i32.const 0x01450000)))
        (if (i32.gt_u (local.get $count) (i32.const 65536))
          (then (return (i32.const -1))))
        (local.set $expected_len (i32.add (i32.const 4) (i32.shl (local.get $count) (i32.const 4))))
        (if (i32.ne (local.get $in_len) (local.get $expected_len))
          (then (return (i32.const -2))))

        ;; Validate strictly ascending keys < 65536 BEFORE mutating resident state
        (local.set $has_prev (i32.const 0))
        (local.set $prev_key (i64.const 0))
        (local.set $ptr (i32.const 0x01450004))
        (local.set $k (i32.const 0))
        (block $val_done
          (loop $val_loop
            (br_if $val_done (i32.ge_u (local.get $k) (local.get $count)))
            (local.set $key (i64.load align=4 (local.get $ptr)))
            (if (i64.ge_u (local.get $key) (i64.const 65536))
              (then (return (i32.const -1))))
            (if (i32.ne (local.get $has_prev) (i32.const 0))
              (then
                (if (i64.le_u (local.get $key) (local.get $prev_key))
                  (then (return (i32.const -2))))))
            (local.set $prev_key (local.get $key))
            (local.set $has_prev (i32.const 1))
            (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $val_loop)))

        ;; Clear all 65,536 slots cleanly (never touches SECRET_BASE)
        (local.set $k (i32.const 0))
        (block $clr_done
          (loop $clr_loop
            (br_if $clr_done (i32.ge_u (local.get $k) (i32.const 65536)))
            (local.set $slot_addr (i32.add (i32.const 0x00450040) (i32.shl (local.get $k) (i32.const 4))))
            (i64.store (local.get $slot_addr) (i64.const 0))
            (i64.store (i32.add (local.get $slot_addr) (i32.const 8)) (i64.const 0))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $clr_loop)))

        ;; Populate validated entries
        (local.set $ptr (i32.const 0x01450004))
        (local.set $k (i32.const 0))
        (block $pop_done
          (loop $pop_loop
            (br_if $pop_done (i32.ge_u (local.get $k) (local.get $count)))
            (local.set $key (i64.load align=4 (local.get $ptr)))
            (local.set $val (i64.load align=4 (i32.add (local.get $ptr) (i32.const 8))))
            (local.set $slot_addr
              (i32.add (i32.const 0x00450040) (i32.shl (i32.wrap_i64 (local.get $key)) (i32.const 4))))
            (i64.store (local.get $slot_addr) (i64.const 1))
            (i64.store (i32.add (local.get $slot_addr) (i32.const 8)) (local.get $val))
            (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $pop_loop)))

        (i64.store (i32.const 0x00450000) (i64.extend_i32_u (local.get $count)))
        (i64.store (i32.const 0x00450008) (i64.const 0))
        (i64.store (i32.const 0x00450010) (i64.const 1))
        (i64.store (i32.const 0x00450018) (i64.const 1))
        (return (i32.const 0))))

    ;; op == 6: install 8-byte secret canary in SECRET_BASE (0x02490000)
    (if (i32.eq (local.get $op) (i32.const 6))
      (then
        (if (i32.ne (local.get $in_len) (i32.const 8))
          (then (return (i32.const -2))))
        (i64.store (i32.const 0x02490000) (i64.load (i32.const 0x00010000)))
        (return (i32.const 0))))

    (i32.const -3))
)
