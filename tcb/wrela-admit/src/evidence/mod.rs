//! Tier 0A canonical evidence graph records, deterministic TLV codec, and bounded read-only
//! forward closure validator (`AU-E1` + `AU-E2`).

pub mod codec;
pub mod records;
pub mod validator;

pub use codec::{decode_object, encode_object, verify_and_decode_object};
pub use records::*;
pub use validator::{
    AuthenticatedConeManifest, EvidenceStore, TrustedBasis, ValidatedClosure, ValidationMetrics,
    validate_activation, validate_admission_root, validate_evidence_node,
};
