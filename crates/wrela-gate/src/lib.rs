#![forbid(unsafe_code)]

//! Wrela core verified gatekeeper library (pure-verified `.cas/`, 6-kernel parallel
//! comparator, RV64IM ELF64 runner, `kernel_id` v3, zstd cone codec, ephemeral `.scratch/`,
//! and non-TCB `policy` / `procgen` modules).

pub mod cas;
pub mod comparator;
pub mod elf;
pub mod json;
pub mod kernel_id;
pub mod policy;
pub mod procgen;
pub mod scratch;
pub mod zstd_codec;
