#![forbid(unsafe_code)]

//! Wrela core verified gatekeeper library (pure-verified `.cas/`, 6-kernel parallel
//! comparator, RV64IM+Zbb+RVV+A+Zkr ELF64 runner, cone-scoped `wrela.kernel_id.v4`
//! (`CoreKernelId`, `TargetConeId`, `RuntimeId`), minimal receipt data types in `tcb_policy`,
//! zstd cone codec, ephemeral `.scratch/`, and non-TCB `policy` / `procgen` / `intent` modules).

pub mod cas;
pub mod comparator;
pub mod elf;
pub mod intent;
pub mod json;
pub mod kernel_id;
pub mod policy;
pub mod procgen;
pub mod scratch;
pub mod tcb_policy;
pub mod zstd_codec;
