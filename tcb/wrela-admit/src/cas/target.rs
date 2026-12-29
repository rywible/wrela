//! Timeless Tier 0A target descriptors (`TargetId`), memory mode contracts (`MemoryMode`),
//! and execution plan descriptors (`ExecutionPlanId`).
//!
//! All domain tags are clean and timeless: `"wrela.target"`, `"wrela.exec_plan"`,
//! `"wrela.receipt"`, `"wrela.install_record"`, and `"wrela.candidate_index"`.

use std::fmt;
use std::str::FromStr;

use crate::canon_roundtrip::CanonMemoryMode;
use crate::cas::records::{parse_str_vec, req_dig};
use crate::elf::{
    BULK_64M_MAX_PROGRAM_WORDS, BULK_64M_RAM_SIZE, MAX_PROGRAM_WORDS, RAM_SIZE, Rv64ElfProfile,
    STANDARD_16M_MAX_PROGRAM_WORDS, STANDARD_16M_RAM_SIZE, decode_program_bytes_for_limit,
};
use crate::json::JsonValue;
use crate::sha256::{Digest, DigestParseError, Hasher};

pub const TARGET_ID_DOMAIN: &str = "wrela.target";
pub const EXEC_PLAN_ID_DOMAIN: &str = "wrela.exec_plan";
pub const RECEIPT_SCHEMA_KIND: &str = "wrela.receipt";
pub const INSTALL_RECORD_SCHEMA_KIND: &str = "wrela.install_record";
pub const CANDIDATE_INDEX_SCHEMA_KIND: &str = "wrela.candidate_index";

pub const ARTIFACT_FORMAT_RV64_RAW_WORDS: &str = "rv64_raw_words";
pub const ARTIFACT_FORMAT_WASM_MODULE_BYTES: &str = "wasm_module_bytes";
pub const RV64_OBS_MODEL: &str = "rv64_step_obs";
pub const RV64_COST_MODEL: &str = "rv64_4axis_cost";
pub const WASM_OBS_MODEL: &str = "wasm_step_obs";
pub const WASM_COST_MODEL: &str = "wasm_5axis_cost";
pub const WASM_SIMD_OBS_MODEL: &str = "wasm_simd_step_obs";
pub const WASM_SIMD_COST_MODEL: &str = "wasm_simd_6axis_cost";
pub const WASM_ADAPTER_OBS_MODEL: &str = "wasm_adapter_transport";
pub const WASM_ADAPTER_COST_MODEL: &str = "wasm_adapter_fixed";
pub const WASM_STANDARD_MAX_CODE_BYTES: u64 = 1_048_576;
pub const WASM_STANDARD_MEM_BYTES: u64 = 36 * 65_536;
pub const WASM_ADAPTER_MAX_CODE_BYTES: u64 = 65_536;
pub const WASM_BINARY_HEADER: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
pub const EXEC_PLAN_KIND_SERIAL: &str = "serial";

pub const REGISTERED_TARGET_NAMES: &[&str] = &[
    "rv64im",
    "rv64im_zbb",
    "rv64imv",
    "rv64ima_zkr",
    "rv64im_standard_16m",
    "rv64im_bulk_64m",
    "wasm_int",
    "wasm_simd128",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisteredTargetKind {
    Rv64(Rv64ElfProfile),
    WasmPrivate,
    WasmSimdPrivate,
}

macro_rules! impl_cas_id {
    ($name:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub Digest);
        impl $name {
            pub const fn new(digest: Digest) -> Self {
                Self(digest)
            }
            pub const fn digest(self) -> Digest {
                self.0
            }
            pub fn to_hex(self) -> String {
                self.0.to_hex()
            }
            pub fn from_hex(hex: &str) -> Result<Self, DigestParseError> {
                Digest::from_hex(hex).map(Self)
            }
        }
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.fmt(f)
            }
        }
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", stringify!($name), self.0.to_hex())
            }
        }
        impl FromStr for $name {
            type Err = DigestParseError;
            fn from_str(s: &str) -> Result<Self, Self::Err> {
                Self::from_hex(s)
            }
        }
    };
}

impl_cas_id!(TargetId);
impl_cas_id!(ExecutionPlanId);

/// Permitted runtime memory contract. Only `Private` (`"private"`) is supported;
/// any other value (including `"shared_regions"`) is rejected fail-closed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum MemoryMode {
    #[default]
    Private,
}

impl MemoryMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Private => "private",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "private" => Ok(Self::Private),
            "shared_regions" => Err(
                "memory_mode 'shared_regions' is unsupported and rejected fail-closed (only 'private' is permitted)".into(),
            ),
            other => Err(format!(
                "unsupported memory_mode '{other}' (only 'private' is permitted)"
            )),
        }
    }

    pub fn from_canon(mode: CanonMemoryMode) -> Result<Self, String> {
        match mode {
            CanonMemoryMode::Private => Ok(Self::Private),
            CanonMemoryMode::SharedRegions => Err(
                "memory_mode 'shared_regions' is unsupported and rejected fail-closed (only 'private' is permitted)".into(),
            ),
        }
    }
}

impl fmt::Display for MemoryMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for MemoryMode {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// Canonical execution target contract bound into every executable receipt via `TargetId`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetDescriptor {
    pub target_arch: String,
    pub isa_profile: String,
    pub mem_profile: String,
    pub artifact_format: String,
    pub guest_abi: String,
    pub memory_mode: MemoryMode,
    pub max_code_bytes: u64,
    pub max_mem_bytes: u64,
    pub required_engine_features: Vec<String>,
    pub obs_model: String,
    pub cost_model: String,
}

impl TargetDescriptor {
    /// Returns the registered canonical `TargetDescriptor` for a supported target profile name.
    /// Any unrecognized target (including future targets without a registered Tier 0B loader/policy)
    /// is rejected fail-closed.
    pub fn for_registered_target(target_name: &str) -> Result<Self, String> {
        let mut desc = match target_name.trim() {
            "rv64im" => Self {
                target_arch: "rv64".into(),
                isa_profile: "rv64im".into(),
                mem_profile: "standard_64k".into(),
                artifact_format: ARTIFACT_FORMAT_RV64_RAW_WORDS.into(),
                guest_abi: "rv64_flat_ram_64k".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: (MAX_PROGRAM_WORDS as u64) * 4,
                max_mem_bytes: RAM_SIZE,
                required_engine_features: vec!["rv64im".into()],
                obs_model: RV64_OBS_MODEL.into(),
                cost_model: RV64_COST_MODEL.into(),
            },
            "rv64im_zbb" => Self {
                target_arch: "rv64".into(),
                isa_profile: "rv64im_zbb".into(),
                mem_profile: "standard_64k".into(),
                artifact_format: ARTIFACT_FORMAT_RV64_RAW_WORDS.into(),
                guest_abi: "rv64_flat_ram_64k".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: (MAX_PROGRAM_WORDS as u64) * 4,
                max_mem_bytes: RAM_SIZE,
                required_engine_features: vec!["rv64im".into(), "zbb".into()],
                obs_model: RV64_OBS_MODEL.into(),
                cost_model: RV64_COST_MODEL.into(),
            },
            "rv64imv" => Self {
                target_arch: "rv64".into(),
                isa_profile: "rv64imv".into(),
                mem_profile: "standard_64k".into(),
                artifact_format: ARTIFACT_FORMAT_RV64_RAW_WORDS.into(),
                guest_abi: "rv64_flat_ram_64k".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: (MAX_PROGRAM_WORDS as u64) * 4,
                max_mem_bytes: RAM_SIZE,
                required_engine_features: vec!["rv64im".into(), "rvv128".into(), "zbb".into()],
                obs_model: RV64_OBS_MODEL.into(),
                cost_model: RV64_COST_MODEL.into(),
            },
            "rv64ima_zkr" => Self {
                target_arch: "rv64".into(),
                isa_profile: "rv64ima_zkr".into(),
                mem_profile: "standard_64k".into(),
                artifact_format: ARTIFACT_FORMAT_RV64_RAW_WORDS.into(),
                guest_abi: "rv64_flat_ram_64k".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: (MAX_PROGRAM_WORDS as u64) * 4,
                max_mem_bytes: RAM_SIZE,
                required_engine_features: vec!["rv64a".into(), "rv64im".into(), "zkr".into()],
                obs_model: RV64_OBS_MODEL.into(),
                cost_model: RV64_COST_MODEL.into(),
            },
            "rv64im_standard_16m" => Self {
                target_arch: "rv64".into(),
                isa_profile: "rv64im".into(),
                mem_profile: "standard_16m".into(),
                artifact_format: ARTIFACT_FORMAT_RV64_RAW_WORDS.into(),
                guest_abi: "rv64_flat_ram_16m".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: (STANDARD_16M_MAX_PROGRAM_WORDS as u64) * 4,
                max_mem_bytes: STANDARD_16M_RAM_SIZE,
                required_engine_features: vec!["rv64im".into()],
                obs_model: RV64_OBS_MODEL.into(),
                cost_model: RV64_COST_MODEL.into(),
            },
            "rv64im_bulk_64m" => Self {
                target_arch: "rv64".into(),
                isa_profile: "rv64im".into(),
                mem_profile: "bulk_64m".into(),
                artifact_format: ARTIFACT_FORMAT_RV64_RAW_WORDS.into(),
                guest_abi: "rv64_flat_ram_64m".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: (BULK_64M_MAX_PROGRAM_WORDS as u64) * 4,
                max_mem_bytes: BULK_64M_RAM_SIZE,
                required_engine_features: vec!["rv64im".into()],
                obs_model: RV64_OBS_MODEL.into(),
                cost_model: RV64_COST_MODEL.into(),
            },
            "wasm_int" => Self {
                target_arch: "wasm32".into(),
                isa_profile: "wasm_int".into(),
                mem_profile: "wasm_standard".into(),
                artifact_format: ARTIFACT_FORMAT_WASM_MODULE_BYTES.into(),
                guest_abi: "wasm_private_frame".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: WASM_STANDARD_MAX_CODE_BYTES,
                max_mem_bytes: WASM_STANDARD_MEM_BYTES,
                required_engine_features: Vec::new(),
                obs_model: WASM_OBS_MODEL.into(),
                cost_model: WASM_COST_MODEL.into(),
            },
            "wasm_simd128" => Self {
                target_arch: "wasm32".into(),
                isa_profile: "wasm_simd128".into(),
                mem_profile: "wasm_standard".into(),
                artifact_format: ARTIFACT_FORMAT_WASM_MODULE_BYTES.into(),
                guest_abi: "wasm_private_frame".into(),
                memory_mode: MemoryMode::Private,
                max_code_bytes: WASM_STANDARD_MAX_CODE_BYTES,
                max_mem_bytes: WASM_STANDARD_MEM_BYTES,
                required_engine_features: vec!["simd128".into()],
                obs_model: WASM_SIMD_OBS_MODEL.into(),
                cost_model: WASM_SIMD_COST_MODEL.into(),
            },
            "wasm_frame_adapter" => {
                return Err(
                    "target 'wasm_frame_adapter' is a restricted host adapter profile and cannot be requested by applications (fail-closed)".into(),
                );
            }
            other => {
                return Err(format!(
                    "unrecognized or unsupported target '{other}' (fail-closed; registered targets: {})",
                    REGISTERED_TARGET_NAMES.join(", ")
                ));
            }
        };
        desc.required_engine_features.sort();
        desc.required_engine_features.dedup();
        Ok(desc)
    }

    pub fn rv64im_default() -> Self {
        Self::for_registered_target("rv64im").unwrap()
    }

    pub fn wasm_int_default() -> Self {
        Self::for_registered_target("wasm_int").unwrap()
    }

    pub fn wasm_simd128_default() -> Self {
        Self::for_registered_target("wasm_simd128").unwrap()
    }

    /// Restricted fixed host frame-adapter profile (`wasm_frame_adapter`).
    /// Strictly separated from application targets: NEVER accepted by
    /// `for_registered_target`, `validate_registered_target`, or `AppAdmission`.
    pub fn wasm_frame_adapter() -> Self {
        Self {
            target_arch: "wasm32".into(),
            isa_profile: "wasm_frame_adapter".into(),
            mem_profile: "wasm_standard".into(),
            artifact_format: ARTIFACT_FORMAT_WASM_MODULE_BYTES.into(),
            guest_abi: "wasm_frame_adapter_transport".into(),
            memory_mode: MemoryMode::Private,
            max_code_bytes: WASM_ADAPTER_MAX_CODE_BYTES,
            max_mem_bytes: WASM_STANDARD_MEM_BYTES,
            required_engine_features: vec!["wasmtime_preload".into()],
            obs_model: WASM_ADAPTER_OBS_MODEL.into(),
            cost_model: WASM_ADAPTER_COST_MODEL.into(),
        }
    }

    pub fn is_wasm(&self) -> bool {
        self.target_arch == "wasm32" && self.artifact_format == ARTIFACT_FORMAT_WASM_MODULE_BYTES
    }

    pub fn is_wasm_simd(&self) -> bool {
        self.is_wasm() && self.isa_profile == "wasm_simd128"
    }

    pub fn is_wasm_adapter(&self) -> bool {
        self.target_id() == Self::wasm_frame_adapter().target_id()
    }

    /// Canonical domain-separated `TargetId = sha256("wrela.target", canonical_fields)`.
    pub fn target_id(&self) -> TargetId {
        let mut features = self.required_engine_features.clone();
        features.sort();
        features.dedup();
        let mut h = Hasher::new();
        h.update_domain(TARGET_ID_DOMAIN);
        h.update_len_prefixed(self.target_arch.as_bytes());
        h.update_len_prefixed(self.isa_profile.as_bytes());
        h.update_len_prefixed(self.mem_profile.as_bytes());
        h.update_len_prefixed(self.artifact_format.as_bytes());
        h.update_len_prefixed(self.guest_abi.as_bytes());
        h.update_len_prefixed(self.memory_mode.as_str().as_bytes());
        h.update(&self.max_code_bytes.to_le_bytes());
        h.update(&self.max_mem_bytes.to_le_bytes());
        h.update(&(features.len() as u64).to_le_bytes());
        for feat in &features {
            h.update_len_prefixed(feat.as_bytes());
        }
        h.update_len_prefixed(self.obs_model.as_bytes());
        h.update_len_prefixed(self.cost_model.as_bytes());
        TargetId::new(h.finalize())
    }

    /// Verifies that this descriptor matches a registered supported application target
    /// (RV64 or `wasm_int`), strictly rejecting the restricted `wasm_frame_adapter` profile
    /// and any unrecognized target fail-closed.
    pub fn validate_registered_target(&self) -> Result<RegisteredTargetKind, String> {
        let tid = self.target_id();
        if tid == Self::wasm_frame_adapter().target_id() {
            return Err(
                "restricted host profile 'wasm_frame_adapter' cannot be admitted or selected as an application target (fail-closed)".into(),
            );
        }
        for &name in REGISTERED_TARGET_NAMES {
            let reg = Self::for_registered_target(name)?;
            if reg.target_id() == tid {
                if name == "wasm_int" {
                    return Ok(RegisteredTargetKind::WasmPrivate);
                }
                if name == "wasm_simd128" {
                    return Ok(RegisteredTargetKind::WasmSimdPrivate);
                }
                return Rv64ElfProfile::from_target(name)
                    .map(RegisteredTargetKind::Rv64)
                    .map_err(|e| e.to_string());
            }
        }
        Err(format!(
            "unrecognized target descriptor (arch='{}', isa='{}', mem='{}', format='{}', abi='{}', id={tid}); rejected fail-closed",
            self.target_arch,
            self.isa_profile,
            self.mem_profile,
            self.artifact_format,
            self.guest_abi
        ))
    }

    /// Verifies that this descriptor matches a registered supported RV64 target exactly,
    /// returning its canonical `Rv64ElfProfile` for binary decoding and runner dispatch.
    pub fn validate_registered(&self) -> Result<Rv64ElfProfile, String> {
        match self.validate_registered_target()? {
            RegisteredTargetKind::Rv64(profile) => Ok(profile),
            RegisteredTargetKind::WasmPrivate | RegisteredTargetKind::WasmSimdPrivate => {
                Err(format!(
                    "target descriptor '{}' is wasm32, not an RV64 ELF profile",
                    self.isa_profile
                ))
            }
        }
    }

    /// Verifies that this descriptor matches the restricted fixed `wasm_frame_adapter` profile.
    pub fn validate_registered_adapter(&self) -> Result<(), String> {
        let expected = Self::wasm_frame_adapter();
        if self.target_id() != expected.target_id() {
            return Err(format!(
                "adapter receipt must use restricted profile 'wasm_frame_adapter' (expected target_id={}, found {} [{}/{}/{}])",
                expected.target_id(),
                self.target_id(),
                self.target_arch,
                self.isa_profile,
                self.guest_abi
            ));
        }
        Ok(())
    }

    pub fn registered_name(&self) -> Option<&'static str> {
        let tid = self.target_id();
        for &name in REGISTERED_TARGET_NAMES {
            if let Ok(reg) = Self::for_registered_target(name)
                && reg.target_id() == tid
            {
                return Some(name);
            }
        }
        None
    }

    pub fn allows_zkr(&self) -> bool {
        self.isa_profile == "rv64ima_zkr"
            && self.required_engine_features.iter().any(|f| f == "zkr")
    }

    /// Validates raw executable artifact bytes against this target descriptor's registered
    /// format and size bounds, returning decoded RV64 instruction words.
    pub fn decode_rv64_artifact(
        &self,
        raw_bytes: &[u8],
    ) -> Result<(Rv64ElfProfile, Vec<u32>), String> {
        let profile = self.validate_registered()?;
        if self.artifact_format != ARTIFACT_FORMAT_RV64_RAW_WORDS {
            return Err(format!(
                "unsupported artifact_format '{}' for RV64 decoder",
                self.artifact_format
            ));
        }
        if (raw_bytes.len() as u64) > self.max_code_bytes {
            return Err(format!(
                "artifact length ({} bytes) exceeds target max_code_bytes ({})",
                raw_bytes.len(),
                self.max_code_bytes
            ));
        }
        let words = decode_program_bytes_for_limit(
            raw_bytes,
            self.allows_zkr(),
            profile.max_program_words(),
        )
        .map_err(|e| format!("invalid RV64 artifact for '{}': {e}", self.mem_profile))?;
        Ok((profile, words))
    }

    /// Generic raw executable artifact validation for any registered application target.
    /// RV64 targets decode instruction words; Wasm targets validate raw module framing
    /// (non-empty, within `max_code_bytes`, canonical `\0asm\x01\0\0\0` header) while full
    /// profile/import/export/memory validation is proved by Tier 0B `WrelaTargets.Isa.WasmTarget`.
    pub fn validate_raw_artifact(
        &self,
        raw_bytes: &[u8],
    ) -> Result<(Option<Rv64ElfProfile>, Vec<u32>), String> {
        match self.validate_registered_target()? {
            RegisteredTargetKind::Rv64(_) => {
                let (profile, words) = self.decode_rv64_artifact(raw_bytes)?;
                Ok((Some(profile), words))
            }
            RegisteredTargetKind::WasmPrivate | RegisteredTargetKind::WasmSimdPrivate => {
                if self.artifact_format != ARTIFACT_FORMAT_WASM_MODULE_BYTES {
                    return Err(format!(
                        "unsupported artifact_format '{}' for Wasm target",
                        self.artifact_format
                    ));
                }
                if raw_bytes.is_empty() || (raw_bytes.len() as u64) > self.max_code_bytes {
                    return Err(format!(
                        "Wasm artifact length ({} bytes) outside 1..={}",
                        raw_bytes.len(),
                        self.max_code_bytes
                    ));
                }
                if raw_bytes.len() < WASM_BINARY_HEADER.len()
                    || raw_bytes[..WASM_BINARY_HEADER.len()] != WASM_BINARY_HEADER
                {
                    return Err(
                        "invalid Wasm artifact: missing canonical \\0asm version-1 binary header"
                            .into(),
                    );
                }
                Ok((None, Vec::new()))
            }
        }
    }

    /// Validates raw module bytes for the restricted fixed frame adapter (`wasm_frame_adapter`).
    pub fn validate_adapter_artifact(&self, raw_bytes: &[u8]) -> Result<(), String> {
        self.validate_registered_adapter()?;
        if raw_bytes.is_empty() || (raw_bytes.len() as u64) > self.max_code_bytes {
            return Err(format!(
                "Wasm adapter length ({} bytes) outside 1..={}",
                raw_bytes.len(),
                self.max_code_bytes
            ));
        }
        if raw_bytes.len() < WASM_BINARY_HEADER.len()
            || raw_bytes[..WASM_BINARY_HEADER.len()] != WASM_BINARY_HEADER
        {
            return Err(
                "invalid Wasm adapter artifact: missing canonical \\0asm version-1 binary header"
                    .into(),
            );
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut features = self.required_engine_features.clone();
        features.sort();
        features.dedup();
        JsonValue::object(vec![
            ("record_type", JsonValue::from(TARGET_ID_DOMAIN)),
            ("target_id", JsonValue::Str(self.target_id().to_hex())),
            ("target_arch", JsonValue::from(self.target_arch.as_str())),
            ("isa_profile", JsonValue::from(self.isa_profile.as_str())),
            ("mem_profile", JsonValue::from(self.mem_profile.as_str())),
            (
                "artifact_format",
                JsonValue::from(self.artifact_format.as_str()),
            ),
            ("guest_abi", JsonValue::from(self.guest_abi.as_str())),
            ("memory_mode", JsonValue::from(self.memory_mode.as_str())),
            ("max_code_bytes", JsonValue::Uint(self.max_code_bytes)),
            ("max_mem_bytes", JsonValue::Uint(self.max_mem_bytes)),
            (
                "required_engine_features",
                JsonValue::Array(features.into_iter().map(JsonValue::Str).collect()),
            ),
            ("obs_model", JsonValue::from(self.obs_model.as_str())),
            ("cost_model", JsonValue::from(self.cost_model.as_str())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != TARGET_ID_DOMAIN {
            return Err(format!("expected record_type '{TARGET_ID_DOMAIN}'"));
        }
        let mut features = parse_str_vec(v, "required_engine_features")?;
        features.sort();
        features.dedup();
        let desc = Self {
            target_arch: v.req_str("target_arch")?.into(),
            isa_profile: v.req_str("isa_profile")?.into(),
            mem_profile: v.req_str("mem_profile")?.into(),
            artifact_format: v.req_str("artifact_format")?.into(),
            guest_abi: v.req_str("guest_abi")?.into(),
            memory_mode: MemoryMode::parse(v.req_str("memory_mode")?)?,
            max_code_bytes: v.req_u64("max_code_bytes")?,
            max_mem_bytes: v.req_u64("max_mem_bytes")?,
            required_engine_features: features,
            obs_model: v.req_str("obs_model")?.into(),
            cost_model: v.req_str("cost_model")?.into(),
        };
        let claimed = TargetId::new(req_dig(v, "target_id")?);
        let actual = desc.target_id();
        if claimed != actual {
            return Err(format!(
                "TargetDescriptor target_id mismatch: claimed {claimed}, computed {actual}"
            ));
        }
        Ok(desc)
    }
}

/// Resource ceilings bound into an `ExecutionPlanDescriptor`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct ResourceLimits {
    pub max_mem_bytes: u64,
    pub max_code_bytes: u64,
    pub max_effects: u64,
}

impl ResourceLimits {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("max_mem_bytes", JsonValue::Uint(self.max_mem_bytes)),
            ("max_code_bytes", JsonValue::Uint(self.max_code_bytes)),
            ("max_effects", JsonValue::Uint(self.max_effects)),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            max_mem_bytes: v.req_u64("max_mem_bytes")?,
            max_code_bytes: v.req_u64("max_code_bytes")?,
            max_effects: v.req_u64("max_effects")?,
        })
    }
}

/// Canonical execution plan contract bound into every executable receipt via `ExecutionPlanId`.
///
/// Only the `"serial"` base case (`worker_range == (1, 1)`, `component_receipts == []`,
/// zero self-reference) is supported; parallel plans, missing component receipts, or
/// substituted plans are rejected fail-closed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionPlanDescriptor {
    pub kind: String,
    pub target_id: TargetId,
    pub artifact_digest: Digest,
    pub worker_min: u32,
    pub worker_max: u32,
    pub retry_limit: u32,
    pub resource_limits: ResourceLimits,
    pub obs_policy: String,
    pub component_receipts: Vec<Digest>,
}

impl ExecutionPlanDescriptor {
    pub fn serial_for_target(
        target: &TargetDescriptor,
        artifact_digest: Digest,
        max_effects: u64,
    ) -> Self {
        Self {
            kind: EXEC_PLAN_KIND_SERIAL.into(),
            target_id: target.target_id(),
            artifact_digest,
            worker_min: 1,
            worker_max: 1,
            retry_limit: 0,
            resource_limits: ResourceLimits {
                max_mem_bytes: target.max_mem_bytes,
                max_code_bytes: target.max_code_bytes,
                max_effects,
            },
            obs_policy: target.obs_model.clone(),
            component_receipts: Vec::new(),
        }
    }

    /// Canonical domain-separated `ExecutionPlanId = sha256("wrela.exec_plan", canonical_fields)`.
    pub fn execution_plan_id(&self) -> ExecutionPlanId {
        let mut h = Hasher::new();
        h.update_domain(EXEC_PLAN_ID_DOMAIN);
        h.update_len_prefixed(self.kind.as_bytes());
        h.update(self.target_id.digest().as_bytes());
        h.update(self.artifact_digest.as_bytes());
        h.update(&self.worker_min.to_le_bytes());
        h.update(&self.worker_max.to_le_bytes());
        h.update(&self.retry_limit.to_le_bytes());
        h.update(&self.resource_limits.max_mem_bytes.to_le_bytes());
        h.update(&self.resource_limits.max_code_bytes.to_le_bytes());
        h.update(&self.resource_limits.max_effects.to_le_bytes());
        h.update_len_prefixed(self.obs_policy.as_bytes());
        h.update(&(self.component_receipts.len() as u64).to_le_bytes());
        for comp in &self.component_receipts {
            h.update(comp.as_bytes());
        }
        ExecutionPlanId::new(h.finalize())
    }

    pub fn is_supported_serial(&self) -> bool {
        self.kind == EXEC_PLAN_KIND_SERIAL
            && self.worker_min == 1
            && self.worker_max == 1
            && self.component_receipts.is_empty()
    }

    /// Strict fail-closed validation for admission and execution.
    pub fn validate_serial(
        &self,
        expected_target_id: TargetId,
        expected_artifact_digest: Digest,
        target: &TargetDescriptor,
    ) -> Result<(), String> {
        if self.kind != EXEC_PLAN_KIND_SERIAL {
            return Err(format!(
                "unsupported execution plan kind '{}' (only '{}' is supported; parallel plans are rejected fail-closed)",
                self.kind, EXEC_PLAN_KIND_SERIAL
            ));
        }
        if self.worker_min != 1 || self.worker_max != 1 {
            return Err(format!(
                "unsupported worker_range ({}, {}) for serial execution plan (must be (1, 1))",
                self.worker_min, self.worker_max
            ));
        }
        if !self.component_receipts.is_empty() {
            return Err(format!(
                "serial execution plan must have empty component_receipts (found {})",
                self.component_receipts.len()
            ));
        }
        if self.target_id != expected_target_id {
            return Err(format!(
                "substituted execution plan: plan target_id ({}) != receipt target_id ({expected_target_id})",
                self.target_id
            ));
        }
        if self.artifact_digest != expected_artifact_digest {
            return Err(format!(
                "substituted execution plan: plan artifact_digest ({}) != receipt artifact_sha256 ({expected_artifact_digest})",
                self.artifact_digest
            ));
        }
        if self.resource_limits.max_code_bytes > target.max_code_bytes {
            return Err(format!(
                "execution plan max_code_bytes ({}) exceeds target max_code_bytes ({})",
                self.resource_limits.max_code_bytes, target.max_code_bytes
            ));
        }
        if self.resource_limits.max_mem_bytes > target.max_mem_bytes {
            return Err(format!(
                "execution plan max_mem_bytes ({}) exceeds target max_mem_bytes ({})",
                self.resource_limits.max_mem_bytes, target.max_mem_bytes
            ));
        }
        if self.obs_policy != target.obs_model {
            return Err(format!(
                "execution plan obs_policy '{}' != target obs_model '{}'",
                self.obs_policy, target.obs_model
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from(EXEC_PLAN_ID_DOMAIN)),
            (
                "execution_plan_id",
                JsonValue::Str(self.execution_plan_id().to_hex()),
            ),
            ("kind", JsonValue::from(self.kind.as_str())),
            ("target_id", JsonValue::Str(self.target_id.to_hex())),
            (
                "artifact_digest",
                JsonValue::Str(self.artifact_digest.to_hex()),
            ),
            (
                "worker_range",
                JsonValue::Array(vec![
                    JsonValue::Uint(self.worker_min as u64),
                    JsonValue::Uint(self.worker_max as u64),
                ]),
            ),
            ("retry_limit", JsonValue::Uint(self.retry_limit as u64)),
            ("resource_limits", self.resource_limits.to_json()),
            ("obs_policy", JsonValue::from(self.obs_policy.as_str())),
            (
                "component_receipts",
                JsonValue::Array(
                    self.component_receipts
                        .iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != EXEC_PLAN_ID_DOMAIN {
            return Err(format!("expected record_type '{EXEC_PLAN_ID_DOMAIN}'"));
        }
        let wr = v.req_array("worker_range")?;
        if wr.len() != 2 {
            return Err("execution plan worker_range must have 2 elements [min, max]".into());
        }
        let worker_min = u32::try_from(
            wr[0]
                .as_u64()
                .ok_or_else(|| "worker_range[0] must be u64".to_string())?,
        )
        .map_err(|_| "worker_min overflow".to_string())?;
        let worker_max = u32::try_from(
            wr[1]
                .as_u64()
                .ok_or_else(|| "worker_range[1] must be u64".to_string())?,
        )
        .map_err(|_| "worker_max overflow".to_string())?;
        let retry_limit =
            u32::try_from(v.req_u64("retry_limit")?).map_err(|_| "retry_limit overflow")?;
        let component_receipts = parse_str_vec(v, "component_receipts")?
            .into_iter()
            .map(|s| Digest::from_hex(&s).map_err(|e| format!("invalid component_receipt: {e}")))
            .collect::<Result<Vec<_>, _>>()?;
        let plan = Self {
            kind: v.req_str("kind")?.into(),
            target_id: TargetId::new(req_dig(v, "target_id")?),
            artifact_digest: req_dig(v, "artifact_digest")?,
            worker_min,
            worker_max,
            retry_limit,
            resource_limits: ResourceLimits::from_json(v.req_object("resource_limits")?)?,
            obs_policy: v.req_str("obs_policy")?.into(),
            component_receipts,
        };
        let claimed = ExecutionPlanId::new(req_dig(v, "execution_plan_id")?);
        let actual = plan.execution_plan_id();
        if claimed != actual {
            return Err(format!(
                "ExecutionPlanDescriptor execution_plan_id mismatch: claimed {claimed}, computed {actual}"
            ));
        }
        Ok(plan)
    }
}
