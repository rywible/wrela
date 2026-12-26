//! External backward-compatibility re-export shim for `crate::tcb_policy`.
//!
//! All TCB-used archive, niche classification, monotone cost-bound dominance, MDL
//! distillation, and statistical promotion gate (`evaluate_critic_eval_json`) definitions
//! live in `kernel_id`-hashed `crate::tcb_policy`. No TCB module in `wrela-gate`,
//! `wrela-serve`, or `wrela-cli` may import through this excluded file (enforced by
//! automated TCB import audit test).

pub use crate::tcb_policy::*;
