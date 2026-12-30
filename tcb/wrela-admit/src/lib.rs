#![forbid(unsafe_code)]

//! Tier 0A standalone zero-dependency Wrela admission core library.
//!
//! Exports only read-only/core primitives (`canon_roundtrip`, `cas`, `elf`, `json`, `kernel_id`, `sha256`).
//! Six-kernel Lean comparator and challenge verification modules remain strictly private to
//! the `wrela-admit` binary (`src/main.rs`).

pub mod bootstrap;
pub mod canon_roundtrip;
pub mod cas;
pub mod elf;
pub mod evidence;
pub mod json;
pub mod kernel_id;
pub mod sha256;
