;; Wrela Lease Authorization Gate — `wasm_int` Witness Module
;;
;; Strictly adheres to the `wasm_int` private-memory profile:
;;   - Zero imports (import-free, zero WASI, zero ambient host calls)
;;   - Integer-only (`i64` / `i32`), zero floats, zero SIMD, zero threads/atomics
;;   - Fixed 1-page non-shared linear memory (min=1, max=1)
;;
;; Semantics (identical to `specs/machines/lease_timer.wrela` and RV64IM `leaseAuthRv64Words`):
;;   Returns 0 (ACCEPT) iff:
;;     auth_valid != 0
;;     && active_holder != 0
;;     && clock_epoch != 0
;;     && active_holder == req_holder
;;     && active_epoch == req_epoch
;;     && req_epoch == clock_epoch
;;     && u64_lt(clock_tick, expiry_tick)   ;; strictly rejects clock_tick == expiry_tick!
;;   Otherwise returns 1 (REJECT).

(module
  (memory (export "memory") 1 1)

  (func $lease_authorize (export "lease_authorize")
    (param $auth_valid i64)
    (param $active_holder i64)
    (param $active_epoch i64)
    (param $expiry_tick i64)
    (param $req_holder i64)
    (param $req_epoch i64)
    (param $clock_epoch i64)
    (param $clock_tick i64)
    (result i64)
    (if (i64.eqz (local.get $auth_valid))
      (then (return (i64.const 1))))
    (if (i64.eqz (local.get $active_holder))
      (then (return (i64.const 1))))
    (if (i64.eqz (local.get $clock_epoch))
      (then (return (i64.const 1))))
    (if (i64.ne (local.get $active_holder) (local.get $req_holder))
      (then (return (i64.const 1))))
    (if (i64.ne (local.get $active_epoch) (local.get $req_epoch))
      (then (return (i64.const 1))))
    (if (i64.ne (local.get $req_epoch) (local.get $clock_epoch))
      (then (return (i64.const 1))))
    (if (i64.ge_u (local.get $clock_tick) (local.get $expiry_tick))
      (then (return (i64.const 1))))
    (i64.const 0)
  )

  ;; Flat-memory ABI entry matching RV64IM `IN_BASE[0..8]` (8 x little-endian u64)
  (func (export "lease_authorize_mem") (param $ptr i32) (result i64)
    (call $lease_authorize
      (i64.load offset=0 (local.get $ptr))
      (i64.load offset=8 (local.get $ptr))
      (i64.load offset=16 (local.get $ptr))
      (i64.load offset=24 (local.get $ptr))
      (i64.load offset=32 (local.get $ptr))
      (i64.load offset=40 (local.get $ptr))
      (i64.load offset=48 (local.get $ptr))
      (i64.load offset=56 (local.get $ptr))
    )
  )
)
