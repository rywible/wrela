//! Tier 2A non-TCB Wrela policy, search, promotion, distillation, held-out procgen,
//! Intent Engine bridge, and CAS administrative query/GC tooling.
//!
//! Strictly excluded from `CoreKernelId`: bugs here can degrade search or UX,
//! never admit an unsound binary into `.cas/`.

pub mod bridge;
pub mod cas_admin;
pub mod challenge;
pub mod evidence_index;
pub mod fleet;
pub mod intent;
pub mod lineage;
pub mod mining;
pub mod policy;
pub mod procgen;
pub mod ranking;
pub mod scratch;
pub mod search;
pub mod zstd_codec;
