//! Timeless Tier 0A target descriptors (`TargetId`), memory mode contracts (`MemoryMode`),
//! and execution plan descriptors (`ExecutionPlanId`).
//!
//! All domain tags are clean and timeless: `"wrela.target"`, `"wrela.exec_plan"`,
//! `"wrela.receipt"`, `"wrela.install_record"`, and `"wrela.candidate_index"`.

use std::collections::BTreeSet;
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
pub const WASM_SHARED_REGIONS_OBS_MODEL: &str = "wasm_shared_regions_obs";
pub const WASM_SHARED_REGIONS_COST_MODEL: &str = "wasm_shared_regions_6axis_cost";
pub const WASM_ADAPTER_OBS_MODEL: &str = "wasm_adapter_transport";
pub const WASM_ADAPTER_COST_MODEL: &str = "wasm_adapter_fixed";
pub const WASM_STANDARD_MAX_CODE_BYTES: u64 = 1_048_576;
pub const WASM_STANDARD_MEM_BYTES: u64 = 36 * 65_536;
pub const WASM_SHARED_REGIONS_DEFAULT_PAGES: u32 = 1024;
pub const WASM_SHARED_REGIONS_MAX_PAGES: u32 = 1200;
pub const WASM_SHARED_REGIONS_MEM_BYTES: u64 = (WASM_SHARED_REGIONS_DEFAULT_PAGES as u64) * 65_536;
pub const WASM_ADAPTER_MAX_CODE_BYTES: u64 = 65_536;
pub const WASM_BINARY_HEADER: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
pub const EXEC_PLAN_KIND_SERIAL: &str = "serial";
pub const EXEC_PLAN_KIND_INDEPENDENT: &str = "independent";
pub const EXEC_PLAN_KIND_PARTITIONED: &str = "partitioned";
pub const EXEC_PLAN_KIND_SPLIT_JOIN: &str = "split_join";
pub const EXEC_PLAN_KIND_SHARED_REGIONS: &str = "shared_regions";
pub const SUPPORTED_EXEC_PLAN_KINDS: &[&str] = &[
    EXEC_PLAN_KIND_SERIAL,
    EXEC_PLAN_KIND_INDEPENDENT,
    EXEC_PLAN_KIND_PARTITIONED,
    EXEC_PLAN_KIND_SPLIT_JOIN,
    EXEC_PLAN_KIND_SHARED_REGIONS,
];

pub const REGISTERED_TARGET_NAMES: &[&str] = &[
    "rv64im",
    "rv64im_zbb",
    "rv64imv",
    "rv64ima_zkr",
    "rv64im_standard_16m",
    "rv64im_bulk_64m",
    "wasm_int",
    "wasm_simd128",
    "wasm_shared_regions",
    "wasm_shared_regions_simd128",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisteredTargetKind {
    Rv64(Rv64ElfProfile),
    WasmPrivate,
    WasmSimdPrivate,
    WasmSharedRegionsScalar,
    WasmSharedRegionsSimd,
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

/// Permitted runtime memory contract (`"private"` or checked Level 3 `"shared_regions"`).
/// Any unrecognized mode is rejected fail-closed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum MemoryMode {
    #[default]
    Private,
    SharedRegions,
}

impl MemoryMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Private => "private",
            Self::SharedRegions => "shared_regions",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "private" => Ok(Self::Private),
            "shared_regions" => Ok(Self::SharedRegions),
            other => Err(format!(
                "unsupported memory_mode '{other}' (expected 'private' or 'shared_regions')"
            )),
        }
    }

    pub fn from_canon(mode: CanonMemoryMode) -> Result<Self, String> {
        match mode {
            CanonMemoryMode::Private => Ok(Self::Private),
            CanonMemoryMode::SharedRegions => Ok(Self::SharedRegions),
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
            "wasm_shared_regions" => Self {
                target_arch: "wasm32".into(),
                isa_profile: "wasm_shared_regions".into(),
                mem_profile: "wasm_shared_64m".into(),
                artifact_format: ARTIFACT_FORMAT_WASM_MODULE_BYTES.into(),
                guest_abi: "wasm_shared_regions".into(),
                memory_mode: MemoryMode::SharedRegions,
                max_code_bytes: WASM_STANDARD_MAX_CODE_BYTES,
                max_mem_bytes: WASM_SHARED_REGIONS_MEM_BYTES,
                required_engine_features: vec!["shared_regions".into()],
                obs_model: WASM_SHARED_REGIONS_OBS_MODEL.into(),
                cost_model: WASM_SHARED_REGIONS_COST_MODEL.into(),
            },
            "wasm_shared_regions_simd128" => Self {
                target_arch: "wasm32".into(),
                isa_profile: "wasm_shared_regions_simd128".into(),
                mem_profile: "wasm_shared_64m".into(),
                artifact_format: ARTIFACT_FORMAT_WASM_MODULE_BYTES.into(),
                guest_abi: "wasm_shared_regions".into(),
                memory_mode: MemoryMode::SharedRegions,
                max_code_bytes: WASM_STANDARD_MAX_CODE_BYTES,
                max_mem_bytes: WASM_SHARED_REGIONS_MEM_BYTES,
                required_engine_features: vec!["shared_regions".into(), "simd128".into()],
                obs_model: WASM_SHARED_REGIONS_OBS_MODEL.into(),
                cost_model: WASM_SHARED_REGIONS_COST_MODEL.into(),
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

    pub fn wasm_shared_regions_default() -> Self {
        Self::for_registered_target("wasm_shared_regions").unwrap()
    }

    pub fn wasm_shared_regions_simd128_default() -> Self {
        Self::for_registered_target("wasm_shared_regions_simd128").unwrap()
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

    pub fn is_wasm_shared_regions(&self) -> bool {
        self.is_wasm()
            && self.memory_mode == MemoryMode::SharedRegions
            && (self.isa_profile == "wasm_shared_regions"
                || self.isa_profile == "wasm_shared_regions_simd128")
    }

    pub fn is_wasm_shared_regions_simd(&self) -> bool {
        self.is_wasm()
            && self.memory_mode == MemoryMode::SharedRegions
            && self.isa_profile == "wasm_shared_regions_simd128"
    }

    /// Validates an optional CLI `--plan-kind` argument against this target descriptor.
    /// Level 3 `shared_regions` targets MUST use `shared_regions` (rejecting any explicit
    /// conflicting `--plan-kind` such as `serial`, `split_join`, `independent`, or `partitioned`
    /// fail-closed).
    pub fn validate_requested_plan_kind(
        &self,
        plan_kind: Option<&str>,
    ) -> Result<Option<ExecutionPlanMode>, String> {
        let Some(raw) = plan_kind else {
            return Ok(None);
        };
        let mode = ExecutionPlanMode::parse(raw)?;
        if self.is_wasm_shared_regions() && mode != ExecutionPlanMode::SharedRegions {
            return Err(format!(
                "target '{}' requires execution plan kind 'shared_regions'; explicit --plan-kind '{}' is forbidden (fail-closed)",
                self.isa_profile,
                mode.as_str()
            ));
        }
        Ok(Some(mode))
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
                if name == "wasm_shared_regions" {
                    return Ok(RegisteredTargetKind::WasmSharedRegionsScalar);
                }
                if name == "wasm_shared_regions_simd128" {
                    return Ok(RegisteredTargetKind::WasmSharedRegionsSimd);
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
            RegisteredTargetKind::WasmPrivate
            | RegisteredTargetKind::WasmSimdPrivate
            | RegisteredTargetKind::WasmSharedRegionsScalar
            | RegisteredTargetKind::WasmSharedRegionsSimd => Err(format!(
                "target descriptor '{}' is wasm32, not an RV64 ELF profile",
                self.isa_profile
            )),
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
                validate_private_wasm_binary_sections(raw_bytes)?;
                Ok((None, Vec::new()))
            }
            RegisteredTargetKind::WasmSharedRegionsScalar
            | RegisteredTargetKind::WasmSharedRegionsSimd => {
                if self.artifact_format != ARTIFACT_FORMAT_WASM_MODULE_BYTES {
                    return Err(format!(
                        "unsupported artifact_format '{}' for Wasm shared_regions target",
                        self.artifact_format
                    ));
                }
                if raw_bytes.is_empty() || (raw_bytes.len() as u64) > self.max_code_bytes {
                    return Err(format!(
                        "Wasm shared_regions artifact length ({} bytes) outside 1..={}",
                        raw_bytes.len(),
                        self.max_code_bytes
                    ));
                }
                if raw_bytes.len() < WASM_BINARY_HEADER.len()
                    || raw_bytes[..WASM_BINARY_HEADER.len()] != WASM_BINARY_HEADER
                {
                    return Err(
                        "invalid Wasm shared_regions artifact: missing canonical \\0asm version-1 binary header"
                            .into(),
                    );
                }
                let allow_simd = self.is_wasm_shared_regions_simd();
                let _ = validate_shared_regions_wasm_binary_sections_for_profile(
                    raw_bytes, allow_simd,
                )?;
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

/// Canonical execution plan mode bound into `ExecutionPlanId`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutionPlanMode {
    Serial,
    Independent,
    Partitioned,
    SplitJoin,
    SharedRegions,
}

impl ExecutionPlanMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Serial => EXEC_PLAN_KIND_SERIAL,
            Self::Independent => EXEC_PLAN_KIND_INDEPENDENT,
            Self::Partitioned => EXEC_PLAN_KIND_PARTITIONED,
            Self::SplitJoin => EXEC_PLAN_KIND_SPLIT_JOIN,
            Self::SharedRegions => EXEC_PLAN_KIND_SHARED_REGIONS,
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            EXEC_PLAN_KIND_SERIAL => Ok(Self::Serial),
            EXEC_PLAN_KIND_INDEPENDENT => Ok(Self::Independent),
            EXEC_PLAN_KIND_PARTITIONED => Ok(Self::Partitioned),
            EXEC_PLAN_KIND_SPLIT_JOIN => Ok(Self::SplitJoin),
            EXEC_PLAN_KIND_SHARED_REGIONS => Ok(Self::SharedRegions),
            other => Err(format!(
                "unsupported execution plan kind '{other}' (supported kinds: {})",
                SUPPORTED_EXEC_PLAN_KINDS.join(", ")
            )),
        }
    }

    pub const fn is_parallel(self) -> bool {
        !matches!(self, Self::Serial)
    }
}

impl fmt::Display for ExecutionPlanMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for ExecutionPlanMode {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// Role of a verified component receipt in a composite parallel execution plan DAG.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ComponentRole {
    Worker,
    Mapper,
    Reducer,
    Joiner,
    Owner,
}

impl ComponentRole {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Worker => "worker",
            Self::Mapper => "mapper",
            Self::Reducer => "reducer",
            Self::Joiner => "joiner",
            Self::Owner => "owner",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "worker" => Ok(Self::Worker),
            "mapper" => Ok(Self::Mapper),
            "reducer" => Ok(Self::Reducer),
            "joiner" => Ok(Self::Joiner),
            "owner" => Ok(Self::Owner),
            other => Err(format!("unknown execution plan component role '{other}'")),
        }
    }
}

/// Explicit verified component receipt + role binding in a composite execution plan DAG.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ComponentBinding {
    pub receipt_id: Digest,
    pub role: ComponentRole,
}

impl ComponentBinding {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("role", JsonValue::from(self.role.as_str())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            receipt_id: req_dig(v, "receipt_id")?,
            role: ComponentRole::parse(v.req_str("role")?)?,
        })
    }
}

/// Aggregate resource bounds enforced across the entire parallel execution plan
/// (never per-worker-only!).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct ParallelBudgetBounds {
    pub max_total_work: u64,
    pub max_span: u64,
    pub max_aggregate_memory_bytes: u64,
    pub max_total_messages: u64,
    pub max_cross_partition_effects: u64,
}

impl ParallelBudgetBounds {
    pub fn validate(&self, per_worker_mem: u64, worker_min: u32) -> Result<(), String> {
        if self.max_total_work == 0 {
            return Err("parallel budget max_total_work must be >= 1".into());
        }
        if self.max_span == 0 {
            return Err("parallel budget max_span must be >= 1".into());
        }
        if self.max_span > self.max_total_work {
            return Err(format!(
                "parallel budget max_span ({}) exceeds max_total_work ({})",
                self.max_span, self.max_total_work
            ));
        }
        let min_agg_mem = per_worker_mem.saturating_mul(worker_min as u64);
        if self.max_aggregate_memory_bytes == 0 || self.max_aggregate_memory_bytes < min_agg_mem {
            return Err(format!(
                "parallel budget max_aggregate_memory_bytes ({}) is below minimum required aggregate memory ({min_agg_mem}) for {worker_min} worker(s)",
                self.max_aggregate_memory_bytes
            ));
        }
        if self.max_total_messages == 0 {
            return Err("parallel budget max_total_messages must be >= 1".into());
        }
        if self.max_cross_partition_effects != 0 {
            return Err(format!(
                "parallel budget max_cross_partition_effects ({}) must be 0 (cross-partition effects are forbidden)",
                self.max_cross_partition_effects
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("max_total_work", JsonValue::Uint(self.max_total_work)),
            ("max_span", JsonValue::Uint(self.max_span)),
            (
                "max_aggregate_memory_bytes",
                JsonValue::Uint(self.max_aggregate_memory_bytes),
            ),
            (
                "max_total_messages",
                JsonValue::Uint(self.max_total_messages),
            ),
            (
                "max_cross_partition_effects",
                JsonValue::Uint(self.max_cross_partition_effects),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            max_total_work: v.req_u64("max_total_work")?,
            max_span: v.req_u64("max_span")?,
            max_aggregate_memory_bytes: v.req_u64("max_aggregate_memory_bytes")?,
            max_total_messages: v.req_u64("max_total_messages")?,
            max_cross_partition_effects: v.req_u64("max_cross_partition_effects")?,
        })
    }
}

/// Checked split-join contract bound into `ExecutionPlanId` for `split_join` plans.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SplitJoinContract {
    pub ordered_gather: bool,
    pub allow_uneven_splits: bool,
    pub allow_more_slots_than_items: bool,
}

impl SplitJoinContract {
    pub const fn canonical() -> Self {
        Self {
            ordered_gather: true,
            allow_uneven_splits: true,
            allow_more_slots_than_items: true,
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        if !self.ordered_gather {
            return Err("split_join contract requires ordered_gather == true".into());
        }
        if !self.allow_uneven_splits {
            return Err("split_join contract requires allow_uneven_splits == true".into());
        }
        if !self.allow_more_slots_than_items {
            return Err("split_join contract requires allow_more_slots_than_items == true".into());
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("ordered_gather", JsonValue::Bool(self.ordered_gather)),
            (
                "allow_uneven_splits",
                JsonValue::Bool(self.allow_uneven_splits),
            ),
            (
                "allow_more_slots_than_items",
                JsonValue::Bool(self.allow_more_slots_than_items),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            ordered_gather: v.req_bool("ordered_gather")?,
            allow_uneven_splits: v.req_bool("allow_uneven_splits")?,
            allow_more_slots_than_items: v.req_bool("allow_more_slots_than_items")?,
        })
    }
}

/// Checked partitioned-service contract bound into `ExecutionPlanId` for `partitioned` plans.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PartitionedContract {
    pub same_key_serialized: bool,
    pub cross_partition_effects_forbidden: bool,
}

impl PartitionedContract {
    pub const fn canonical() -> Self {
        Self {
            same_key_serialized: true,
            cross_partition_effects_forbidden: true,
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        if !self.same_key_serialized {
            return Err("partitioned contract requires same_key_serialized == true".into());
        }
        if !self.cross_partition_effects_forbidden {
            return Err(
                "partitioned contract requires cross_partition_effects_forbidden == true".into(),
            );
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "same_key_serialized",
                JsonValue::Bool(self.same_key_serialized),
            ),
            (
                "cross_partition_effects_forbidden",
                JsonValue::Bool(self.cross_partition_effects_forbidden),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            same_key_serialized: v.req_bool("same_key_serialized")?,
            cross_partition_effects_forbidden: v.req_bool("cross_partition_effects_forbidden")?,
        })
    }
}

/// Checked Level 3 `shared_regions` execution contract bound into `ExecutionPlanId`.
///
/// Enforces:
/// - Strictly ONE designated shared memory import (`"env"."memory"`, `min == max == shared_pages`),
/// - Fixed host-supplied scalar worker entry (`"run_slice"` with exact 7-`i32` arity),
/// - Checked region layout function (`"matrix_balanced_host_partition"`),
/// - Ordered gather, one frozen input backing, disjoint per-worker output/scratch regions,
///   full zero-scrub on retire, and zero guest atomic instructions.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SharedRegionsContract {
    pub shared_import_module: String,
    pub shared_import_field: String,
    pub shared_pages: u32,
    pub entry_name: String,
    pub entry_arity: u32,
    pub layout_fn: String,
    pub ordered_gather: bool,
    pub one_frozen_input_backing: bool,
    pub disjoint_output_scratch: bool,
    pub scrub_on_retire: bool,
    pub forbid_guest_atomics: bool,
}

impl SharedRegionsContract {
    pub fn canonical(shared_pages: u32) -> Self {
        Self {
            shared_import_module: "env".into(),
            shared_import_field: "memory".into(),
            shared_pages,
            entry_name: "run_slice".into(),
            entry_arity: 7,
            layout_fn: "matrix_balanced_host_partition".into(),
            ordered_gather: true,
            one_frozen_input_backing: true,
            disjoint_output_scratch: true,
            scrub_on_retire: true,
            forbid_guest_atomics: true,
        }
    }

    pub fn shared_mem_bytes(&self) -> u64 {
        (self.shared_pages as u64).saturating_mul(65_536)
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.shared_import_module != "env" || self.shared_import_field != "memory" {
            return Err(format!(
                "shared_regions contract allows only 'env.memory' shared import, got '{}.{}'",
                self.shared_import_module, self.shared_import_field
            ));
        }
        if self.shared_pages < 1 || self.shared_pages > WASM_SHARED_REGIONS_MAX_PAGES {
            return Err(format!(
                "shared_regions contract shared_pages ({}) outside 1..={WASM_SHARED_REGIONS_MAX_PAGES}",
                self.shared_pages
            ));
        }
        if self.entry_name != "run_slice" || self.entry_arity != 7 {
            return Err(format!(
                "shared_regions contract requires entry 'run_slice' with arity 7, got '{}'/{}",
                self.entry_name, self.entry_arity
            ));
        }
        if self.layout_fn != "matrix_balanced_host_partition" {
            return Err(format!(
                "shared_regions contract unsupported layout_fn '{}' (expected 'matrix_balanced_host_partition')",
                self.layout_fn
            ));
        }
        if !self.ordered_gather {
            return Err("shared_regions contract requires ordered_gather == true".into());
        }
        if !self.one_frozen_input_backing {
            return Err("shared_regions contract requires one_frozen_input_backing == true".into());
        }
        if !self.disjoint_output_scratch {
            return Err("shared_regions contract requires disjoint_output_scratch == true".into());
        }
        if !self.scrub_on_retire {
            return Err("shared_regions contract requires scrub_on_retire == true".into());
        }
        if !self.forbid_guest_atomics {
            return Err("shared_regions contract requires forbid_guest_atomics == true".into());
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "shared_import_module",
                JsonValue::from(self.shared_import_module.as_str()),
            ),
            (
                "shared_import_field",
                JsonValue::from(self.shared_import_field.as_str()),
            ),
            ("shared_pages", JsonValue::Uint(self.shared_pages as u64)),
            ("entry_name", JsonValue::from(self.entry_name.as_str())),
            ("entry_arity", JsonValue::Uint(self.entry_arity as u64)),
            ("layout_fn", JsonValue::from(self.layout_fn.as_str())),
            ("ordered_gather", JsonValue::Bool(self.ordered_gather)),
            (
                "one_frozen_input_backing",
                JsonValue::Bool(self.one_frozen_input_backing),
            ),
            (
                "disjoint_output_scratch",
                JsonValue::Bool(self.disjoint_output_scratch),
            ),
            ("scrub_on_retire", JsonValue::Bool(self.scrub_on_retire)),
            (
                "forbid_guest_atomics",
                JsonValue::Bool(self.forbid_guest_atomics),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let shared_pages = u32::try_from(v.req_u64("shared_pages")?)
            .map_err(|_| "shared_pages overflow".to_string())?;
        let entry_arity = u32::try_from(v.req_u64("entry_arity")?)
            .map_err(|_| "entry_arity overflow".to_string())?;
        Ok(Self {
            shared_import_module: v.req_str("shared_import_module")?.into(),
            shared_import_field: v.req_str("shared_import_field")?.into(),
            shared_pages,
            entry_name: v.req_str("entry_name")?.into(),
            entry_arity,
            layout_fn: v.req_str("layout_fn")?.into(),
            ordered_gather: v.req_bool("ordered_gather")?,
            one_frozen_input_backing: v.req_bool("one_frozen_input_backing")?,
            disjoint_output_scratch: v.req_bool("disjoint_output_scratch")?,
            scrub_on_retire: v.req_bool("scrub_on_retire")?,
            forbid_guest_atomics: v.req_bool("forbid_guest_atomics")?,
        })
    }
}

/// Canonical execution plan contract bound into every executable receipt via `ExecutionPlanId`.
///
/// Supports the strict `"serial"` base case (default, `worker_range == (1, 1)`,
/// `component_receipts == []`, zero self-reference), checked composite parallel
/// DAG plans (`"independent"`, `"partitioned"`, `"split_join"`), and checked Level 3
/// `"shared_regions"` plans. Unknown plan kinds, missing or unverified component
/// receipts, cycles, violated aggregate bounds, or substituted plans are rejected fail-closed.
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
    pub component_roles: Vec<ComponentBinding>,
    pub parallel_budget: Option<ParallelBudgetBounds>,
    pub split_join: Option<SplitJoinContract>,
    pub partitioned: Option<PartitionedContract>,
    pub shared_regions: Option<SharedRegionsContract>,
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
            component_roles: Vec::new(),
            parallel_budget: None,
            split_join: None,
            partitioned: None,
            shared_regions: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn independent_for_target(
        target: &TargetDescriptor,
        artifact_digest: Digest,
        components: Vec<ComponentBinding>,
        worker_min: u32,
        worker_max: u32,
        retry_limit: u32,
        max_effects: u64,
        budget: ParallelBudgetBounds,
    ) -> Self {
        let component_receipts = components.iter().map(|c| c.receipt_id).collect();
        Self {
            kind: EXEC_PLAN_KIND_INDEPENDENT.into(),
            target_id: target.target_id(),
            artifact_digest,
            worker_min,
            worker_max,
            retry_limit,
            resource_limits: ResourceLimits {
                max_mem_bytes: target.max_mem_bytes,
                max_code_bytes: target.max_code_bytes,
                max_effects,
            },
            obs_policy: target.obs_model.clone(),
            component_receipts,
            component_roles: components,
            parallel_budget: Some(budget),
            split_join: None,
            partitioned: None,
            shared_regions: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn partitioned_for_target(
        target: &TargetDescriptor,
        artifact_digest: Digest,
        components: Vec<ComponentBinding>,
        worker_min: u32,
        worker_max: u32,
        retry_limit: u32,
        max_effects: u64,
        budget: ParallelBudgetBounds,
    ) -> Self {
        let component_receipts = components.iter().map(|c| c.receipt_id).collect();
        Self {
            kind: EXEC_PLAN_KIND_PARTITIONED.into(),
            target_id: target.target_id(),
            artifact_digest,
            worker_min,
            worker_max,
            retry_limit,
            resource_limits: ResourceLimits {
                max_mem_bytes: target.max_mem_bytes,
                max_code_bytes: target.max_code_bytes,
                max_effects,
            },
            obs_policy: target.obs_model.clone(),
            component_receipts,
            component_roles: components,
            parallel_budget: Some(budget),
            split_join: None,
            partitioned: Some(PartitionedContract::canonical()),
            shared_regions: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn split_join_for_target(
        target: &TargetDescriptor,
        artifact_digest: Digest,
        components: Vec<ComponentBinding>,
        worker_min: u32,
        worker_max: u32,
        retry_limit: u32,
        max_effects: u64,
        budget: ParallelBudgetBounds,
    ) -> Self {
        let component_receipts = components.iter().map(|c| c.receipt_id).collect();
        Self {
            kind: EXEC_PLAN_KIND_SPLIT_JOIN.into(),
            target_id: target.target_id(),
            artifact_digest,
            worker_min,
            worker_max,
            retry_limit,
            resource_limits: ResourceLimits {
                max_mem_bytes: target.max_mem_bytes,
                max_code_bytes: target.max_code_bytes,
                max_effects,
            },
            obs_policy: target.obs_model.clone(),
            component_receipts,
            component_roles: components,
            parallel_budget: Some(budget),
            split_join: Some(SplitJoinContract::canonical()),
            partitioned: None,
            shared_regions: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn shared_regions_for_target(
        target: &TargetDescriptor,
        artifact_digest: Digest,
        components: Vec<ComponentBinding>,
        worker_min: u32,
        worker_max: u32,
        retry_limit: u32,
        max_effects: u64,
        budget: ParallelBudgetBounds,
        contract: SharedRegionsContract,
    ) -> Self {
        let component_receipts = components.iter().map(|c| c.receipt_id).collect();
        Self {
            kind: EXEC_PLAN_KIND_SHARED_REGIONS.into(),
            target_id: target.target_id(),
            artifact_digest,
            worker_min,
            worker_max,
            retry_limit,
            resource_limits: ResourceLimits {
                max_mem_bytes: contract.shared_mem_bytes().min(target.max_mem_bytes),
                max_code_bytes: target.max_code_bytes,
                max_effects,
            },
            obs_policy: target.obs_model.clone(),
            component_receipts,
            component_roles: components,
            parallel_budget: Some(budget),
            split_join: None,
            partitioned: None,
            shared_regions: Some(contract),
        }
    }

    pub fn mode(&self) -> Result<ExecutionPlanMode, String> {
        ExecutionPlanMode::parse(&self.kind)
    }

    pub fn is_parallel(&self) -> bool {
        self.mode().is_ok_and(ExecutionPlanMode::is_parallel)
    }

    fn has_composite_extensions(&self) -> bool {
        !self.component_roles.is_empty()
            || self.parallel_budget.is_some()
            || self.split_join.is_some()
            || self.partitioned.is_some()
            || self.shared_regions.is_some()
    }

    /// Canonical domain-separated `ExecutionPlanId = sha256("wrela.exec_plan", canonical_fields)`.
    ///
    /// Serial base plans without composite extensions hash the exact canonical base fields,
    /// while composite parallel plans deterministically fold every component role, aggregate
    /// budget ceiling, and mode contract into the same domain-separated digest.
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
        if self.has_composite_extensions() {
            h.update_domain("wrela.exec_plan.composite");
            h.update(&(self.component_roles.len() as u64).to_le_bytes());
            for binding in &self.component_roles {
                h.update(binding.receipt_id.as_bytes());
                h.update_len_prefixed(binding.role.as_str().as_bytes());
            }
            if let Some(b) = self.parallel_budget {
                h.update(&[1u8]);
                h.update(&b.max_total_work.to_le_bytes());
                h.update(&b.max_span.to_le_bytes());
                h.update(&b.max_aggregate_memory_bytes.to_le_bytes());
                h.update(&b.max_total_messages.to_le_bytes());
                h.update(&b.max_cross_partition_effects.to_le_bytes());
            } else {
                h.update(&[0u8]);
            }
            if let Some(sj) = self.split_join {
                h.update(&[
                    1u8,
                    u8::from(sj.ordered_gather),
                    u8::from(sj.allow_uneven_splits),
                    u8::from(sj.allow_more_slots_than_items),
                ]);
            } else {
                h.update(&[0u8]);
            }
            if let Some(pt) = self.partitioned {
                h.update(&[
                    1u8,
                    u8::from(pt.same_key_serialized),
                    u8::from(pt.cross_partition_effects_forbidden),
                ]);
            } else {
                h.update(&[0u8]);
            }
            if let Some(ref sr) = self.shared_regions {
                h.update_domain("wrela.exec_plan.shared_regions");
                h.update_len_prefixed(sr.shared_import_module.as_bytes());
                h.update_len_prefixed(sr.shared_import_field.as_bytes());
                h.update(&sr.shared_pages.to_le_bytes());
                h.update_len_prefixed(sr.entry_name.as_bytes());
                h.update(&sr.entry_arity.to_le_bytes());
                h.update_len_prefixed(sr.layout_fn.as_bytes());
                h.update(&[
                    u8::from(sr.ordered_gather),
                    u8::from(sr.one_frozen_input_backing),
                    u8::from(sr.disjoint_output_scratch),
                    u8::from(sr.scrub_on_retire),
                    u8::from(sr.forbid_guest_atomics),
                ]);
            }
        }
        ExecutionPlanId::new(h.finalize())
    }

    pub fn is_supported_serial(&self) -> bool {
        self.kind == EXEC_PLAN_KIND_SERIAL
            && self.worker_min == 1
            && self.worker_max == 1
            && self.component_receipts.is_empty()
            && !self.has_composite_extensions()
    }

    pub fn is_supported_kind(&self) -> bool {
        self.mode().is_ok()
    }

    /// Strict fail-closed validation for serial base-case plans.
    pub fn validate_serial(
        &self,
        expected_target_id: TargetId,
        expected_artifact_digest: Digest,
        target: &TargetDescriptor,
    ) -> Result<(), String> {
        if self.kind != EXEC_PLAN_KIND_SERIAL {
            return Err(format!(
                "unsupported execution plan kind '{}' (expected '{}')",
                self.kind, EXEC_PLAN_KIND_SERIAL
            ));
        }
        if self.worker_min != 1 || self.worker_max != 1 {
            return Err(format!(
                "unsupported worker_range ({}, {}) for serial execution plan (must be (1, 1))",
                self.worker_min, self.worker_max
            ));
        }
        if !self.component_receipts.is_empty() || self.has_composite_extensions() {
            return Err(format!(
                "serial execution plan must have empty component_receipts and no parallel extensions (found {} components)",
                self.component_receipts.len()
            ));
        }
        self.validate_common_target_bindings(expected_target_id, expected_artifact_digest, target)
    }

    fn validate_common_target_bindings(
        &self,
        expected_target_id: TargetId,
        expected_artifact_digest: Digest,
        target: &TargetDescriptor,
    ) -> Result<(), String> {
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

    /// Validates mode-specific structural invariants (canonical kind string, worker range,
    /// non-empty unique component bindings matching `component_receipts` 1:1, mode-allowed roles,
    /// and required mode contracts) for composite parallel plans.
    pub fn validate_parallel_structure(
        &self,
    ) -> Result<(ExecutionPlanMode, ParallelBudgetBounds), String> {
        let mode = self.mode()?;
        if self.kind != mode.as_str() {
            return Err(format!(
                "non-canonical execution plan kind '{}' (expected '{}')",
                self.kind,
                mode.as_str()
            ));
        }
        if !mode.is_parallel() {
            return Err(format!(
                "execution plan kind '{}' is not a composite parallel mode",
                self.kind
            ));
        }
        if self.worker_min < 1 || self.worker_min > self.worker_max {
            return Err(format!(
                "invalid parallel worker_range ({}, {}): require 1 <= min_workers <= max_workers",
                self.worker_min, self.worker_max
            ));
        }
        if mode != ExecutionPlanMode::SharedRegions
            && (self.component_receipts.is_empty() || self.component_roles.is_empty())
        {
            return Err(format!(
                "composite parallel plan '{}' must bind at least one verified component receipt",
                mode.as_str()
            ));
        }
        if self.component_roles.len() != self.component_receipts.len() {
            return Err(format!(
                "composite parallel plan '{}' component_roles length ({}) != component_receipts length ({})",
                mode.as_str(),
                self.component_roles.len(),
                self.component_receipts.len()
            ));
        }
        let mut seen_roles = BTreeSet::new();
        let mut seen_receipts = BTreeSet::new();
        for (i, (rid, binding)) in self
            .component_receipts
            .iter()
            .zip(self.component_roles.iter())
            .enumerate()
        {
            if *rid != binding.receipt_id {
                return Err(format!(
                    "composite parallel plan component_roles[{i}] receipt_id ({}) != component_receipts[{i}] ({rid})",
                    binding.receipt_id
                ));
            }
            if !seen_roles.insert(binding.role) {
                return Err(format!(
                    "composite parallel plan '{}' contains duplicate component role '{}'",
                    mode.as_str(),
                    binding.role.as_str()
                ));
            }
            if !seen_receipts.insert(binding.receipt_id) {
                return Err(format!(
                    "composite parallel plan '{}' contains duplicate component receipt_id {}",
                    mode.as_str(),
                    binding.receipt_id
                ));
            }
        }
        let budget = self.parallel_budget.ok_or_else(|| {
            format!(
                "composite parallel plan '{}' missing required aggregate parallel_budget",
                mode.as_str()
            )
        })?;

        match mode {
            ExecutionPlanMode::Independent => {
                if self.split_join.is_some()
                    || self.partitioned.is_some()
                    || self.shared_regions.is_some()
                {
                    return Err(
                        "independent plan must not attach split_join, partitioned, or shared_regions contracts"
                            .into(),
                    );
                }
                for c in &self.component_roles {
                    if !matches!(c.role, ComponentRole::Worker) {
                        return Err(format!(
                            "independent plan forbids component role '{}' (allowed: worker)",
                            c.role.as_str()
                        ));
                    }
                }
                if !self
                    .component_roles
                    .iter()
                    .any(|c| matches!(c.role, ComponentRole::Worker))
                {
                    return Err(
                        "independent plan must include at least one 'worker' component".into(),
                    );
                }
            }
            ExecutionPlanMode::Partitioned => {
                if self.split_join.is_some() || self.shared_regions.is_some() {
                    return Err(
                        "partitioned plan must not attach split_join or shared_regions contracts"
                            .into(),
                    );
                }
                let pt = self.partitioned.ok_or_else(|| {
                    "partitioned plan missing required partitioned contract".to_string()
                })?;
                pt.validate()?;
                for c in &self.component_roles {
                    if !matches!(c.role, ComponentRole::Owner | ComponentRole::Worker) {
                        return Err(format!(
                            "partitioned plan forbids component role '{}' (allowed: owner, worker)",
                            c.role.as_str()
                        ));
                    }
                }
                if !self
                    .component_roles
                    .iter()
                    .any(|c| matches!(c.role, ComponentRole::Owner | ComponentRole::Worker))
                {
                    return Err(
                        "partitioned plan must include at least one 'owner' or 'worker' component"
                            .into(),
                    );
                }
            }
            ExecutionPlanMode::SplitJoin => {
                if self.partitioned.is_some() || self.shared_regions.is_some() {
                    return Err(
                        "split_join plan must not attach partitioned or shared_regions contracts"
                            .into(),
                    );
                }
                let sj = self.split_join.ok_or_else(|| {
                    "split_join plan missing required split_join contract".to_string()
                })?;
                sj.validate()?;
                for c in &self.component_roles {
                    if !matches!(
                        c.role,
                        ComponentRole::Worker
                            | ComponentRole::Mapper
                            | ComponentRole::Reducer
                            | ComponentRole::Joiner
                    ) {
                        return Err(format!(
                            "split_join plan forbids component role '{}' (allowed: worker, mapper, reducer, joiner)",
                            c.role.as_str()
                        ));
                    }
                }
                if !self
                    .component_roles
                    .iter()
                    .any(|c| matches!(c.role, ComponentRole::Worker | ComponentRole::Mapper))
                {
                    return Err(
                        "split_join plan must include at least one 'worker' or 'mapper' component"
                            .into(),
                    );
                }
            }
            ExecutionPlanMode::SharedRegions => {
                if self.split_join.is_some() || self.partitioned.is_some() {
                    return Err(
                        "shared_regions plan must not attach split_join or partitioned contracts"
                            .into(),
                    );
                }
                let sr = self.shared_regions.as_ref().ok_or_else(|| {
                    "shared_regions plan missing required shared_regions contract".to_string()
                })?;
                sr.validate()?;
                for c in &self.component_roles {
                    if !matches!(c.role, ComponentRole::Worker | ComponentRole::Joiner) {
                        return Err(format!(
                            "shared_regions plan forbids component role '{}' (allowed: worker, joiner)",
                            c.role.as_str()
                        ));
                    }
                }
            }
            ExecutionPlanMode::Serial => unreachable!(),
        }

        Ok((mode, budget))
    }

    /// Strict fail-closed validation for serial base plans, checked composite parallel plans
    /// (`independent`, `partitioned`, `split_join`), and Level 3 `shared_regions` plans.
    pub fn validate_checked(
        &self,
        expected_target_id: TargetId,
        expected_artifact_digest: Digest,
        target: &TargetDescriptor,
    ) -> Result<ExecutionPlanMode, String> {
        let mode = self.mode()?;
        if self.kind != mode.as_str() {
            return Err(format!(
                "non-canonical execution plan kind '{}' (expected '{}')",
                self.kind,
                mode.as_str()
            ));
        }
        match mode {
            ExecutionPlanMode::Serial => {
                if target.memory_mode != MemoryMode::Private {
                    return Err(format!(
                        "serial plan requires memory_mode 'private', got '{}'",
                        target.memory_mode
                    ));
                }
                self.validate_serial(expected_target_id, expected_artifact_digest, target)?;
                Ok(mode)
            }
            ExecutionPlanMode::Independent
            | ExecutionPlanMode::Partitioned
            | ExecutionPlanMode::SplitJoin => {
                if target.memory_mode != MemoryMode::Private {
                    return Err(format!(
                        "plan kind '{}' requires memory_mode 'private', got '{}'",
                        mode.as_str(),
                        target.memory_mode
                    ));
                }
                self.validate_common_target_bindings(
                    expected_target_id,
                    expected_artifact_digest,
                    target,
                )?;
                let (validated_mode, budget) = self.validate_parallel_structure()?;
                budget.validate(target.max_mem_bytes, self.worker_min)?;
                Ok(validated_mode)
            }
            ExecutionPlanMode::SharedRegions => {
                if target.memory_mode != MemoryMode::SharedRegions {
                    return Err(format!(
                        "shared_regions plan requires target memory_mode 'shared_regions', got '{}'",
                        target.memory_mode
                    ));
                }
                self.validate_common_target_bindings(
                    expected_target_id,
                    expected_artifact_digest,
                    target,
                )?;
                let (validated_mode, budget) = self.validate_parallel_structure()?;
                let sr = self
                    .shared_regions
                    .as_ref()
                    .ok_or("shared_regions plan missing contract")?;
                let shared_bytes = sr.shared_mem_bytes();
                if shared_bytes > target.max_mem_bytes {
                    return Err(format!(
                        "shared_regions shared_mem_bytes ({shared_bytes}) exceeds target max_mem_bytes ({})",
                        target.max_mem_bytes
                    ));
                }
                // Level 3 allocates ONE shared linear memory backing (1x), not Wx private copies.
                budget.validate(shared_bytes, 1)?;
                Ok(validated_mode)
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut fields = vec![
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
        ];
        if !self.component_roles.is_empty() {
            fields.push((
                "component_roles",
                JsonValue::Array(
                    self.component_roles
                        .iter()
                        .map(ComponentBinding::to_json)
                        .collect(),
                ),
            ));
        }
        if let Some(budget) = self.parallel_budget {
            fields.push(("parallel_budget", budget.to_json()));
        }
        if let Some(sj) = self.split_join {
            fields.push(("split_join", sj.to_json()));
        }
        if let Some(pt) = self.partitioned {
            fields.push(("partitioned", pt.to_json()));
        }
        if let Some(ref sr) = self.shared_regions {
            fields.push(("shared_regions", sr.to_json()));
        }
        JsonValue::object(fields)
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
        let component_roles = match v.get("component_roles") {
            None | Some(JsonValue::Null) => Vec::new(),
            Some(arr) => arr
                .as_array()
                .ok_or("field 'component_roles' must be an array")?
                .iter()
                .map(ComponentBinding::from_json)
                .collect::<Result<Vec<_>, _>>()?,
        };
        let parallel_budget = match v.get("parallel_budget") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(ParallelBudgetBounds::from_json(obj)?),
        };
        let split_join = match v.get("split_join") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(SplitJoinContract::from_json(obj)?),
        };
        let partitioned = match v.get("partitioned") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(PartitionedContract::from_json(obj)?),
        };
        let shared_regions = match v.get("shared_regions") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(SharedRegionsContract::from_json(obj)?),
        };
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
            component_roles,
            parallel_budget,
            split_join,
            partitioned,
            shared_regions,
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

fn read_wasm_u32_leb(bytes: &[u8], pos: &mut usize) -> Result<u32, String> {
    let mut result: u32 = 0;
    let mut shift: u32 = 0;
    for _ in 0..5 {
        let b = *bytes
            .get(*pos)
            .ok_or_else(|| "truncated Wasm LEB128".to_string())?;
        *pos += 1;
        let low = (b & 0x7f) as u32;
        if shift == 28 && low >= 16 {
            return Err("Wasm u32 LEB128 overflow".into());
        }
        result |= low << shift;
        if (b & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err("overlong Wasm u32 LEB128".into())
}

fn read_wasm_str<'a>(bytes: &'a [u8], pos: &mut usize) -> Result<&'a str, String> {
    let len = read_wasm_u32_leb(bytes, pos)? as usize;
    let end = pos
        .checked_add(len)
        .ok_or_else(|| "Wasm string length overflow".to_string())?;
    let slice = bytes
        .get(*pos..end)
        .ok_or_else(|| "truncated Wasm string".to_string())?;
    *pos = end;
    std::str::from_utf8(slice).map_err(|_| "invalid UTF-8 in Wasm string".to_string())
}

/// Defense-in-depth binary section check for private Wasm profiles (`wasm_int`, `wasm_simd128`):
/// strictly forbids import sections (including shared memory imports) and shared memory flags.
pub fn validate_private_wasm_binary_sections(raw_bytes: &[u8]) -> Result<(), String> {
    let mut pos = WASM_BINARY_HEADER.len();
    while pos < raw_bytes.len() {
        let sec_id = raw_bytes[pos];
        pos += 1;
        let sec_len = read_wasm_u32_leb(raw_bytes, &mut pos)? as usize;
        let end = pos
            .checked_add(sec_len)
            .ok_or_else(|| "Wasm section length overflow".to_string())?;
        let payload = raw_bytes
            .get(pos..end)
            .ok_or_else(|| "truncated Wasm section payload".to_string())?;
        pos = end;
        match sec_id {
            2 => {
                return Err(
                    "private Wasm profile forbids import section (shared memory imports are rejected fail-closed)"
                        .into(),
                );
            }
            5 => {
                let mut p = 0usize;
                let count = read_wasm_u32_leb(payload, &mut p)?;
                if count != 1 {
                    return Err(format!(
                        "private Wasm profile requires exactly 1 internal memory, got {count}"
                    ));
                }
                let flags = *payload
                    .get(p)
                    .ok_or_else(|| "truncated Wasm memory limits".to_string())?;
                if (flags & 0x02) != 0 {
                    return Err(
                        "private Wasm profile forbids shared memory limits (flags & 0x02 != 0)"
                            .into(),
                    );
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn skip_wasm_sleb(bytes: &[u8], pos: &mut usize, max_bytes: usize) -> Result<(), String> {
    for _ in 0..max_bytes {
        let b = *bytes
            .get(*pos)
            .ok_or_else(|| "truncated Wasm signed LEB128".to_string())?;
        *pos += 1;
        if (b & 0x80) == 0 {
            return Ok(());
        }
    }
    Err(format!(
        "overlong Wasm signed LEB128 (exceeded {max_bytes} bytes)"
    ))
}

fn validate_shared_regions_valtype(b: u8, allow_simd: bool, ctx: &str) -> Result<(), String> {
    match b {
        0x7f | 0x7e => Ok(()),
        0x7b => {
            if allow_simd {
                Ok(())
            } else {
                Err(format!(
                    "shared_regions scalar profile forbids SIMD v128 {ctx} type (0x7b)"
                ))
            }
        }
        0x7d | 0x7c => Err(format!(
            "shared_regions module forbids floating-point {ctx} type (0x{b:02x})"
        )),
        other => Err(format!(
            "shared_regions module invalid {ctx} value type (0x{other:02x})"
        )),
    }
}

fn validate_shared_regions_blocktype(b: u8, allow_simd: bool) -> Result<(), String> {
    if b == 0x40 {
        return Ok(());
    }
    validate_shared_regions_valtype(b, allow_simd, "block")
}

fn is_wasm_float_opcode(op: u8) -> bool {
    op == 0x43
        || op == 0x44
        || (0x5b..=0x66).contains(&op)
        || (0x8b..=0xa6).contains(&op)
        || (0xa8..=0xab).contains(&op)
        || (0xae..=0xbf).contains(&op)
        || op == 0x2a
        || op == 0x2b
        || op == 0x38
        || op == 0x39
}

fn is_wasm_float_simd_subop(sub_op: u32) -> bool {
    sub_op == 0x13
        || sub_op == 0x14
        || (0x1f..=0x22).contains(&sub_op)
        || (0x41..=0x4c).contains(&sub_op)
        || sub_op == 0x5e
        || sub_op == 0x5f
        || (0x67..=0x6a).contains(&sub_op)
        || sub_op == 0x74
        || sub_op == 0x75
        || sub_op == 0x7a
        || sub_op == 0x94
        || (0xe0..=0xff).contains(&sub_op)
}

fn validate_shared_regions_wasm_type_section(
    payload: &[u8],
    allow_simd: bool,
) -> Result<(), String> {
    let mut p = 0usize;
    let count = read_wasm_u32_leb(payload, &mut p)?;
    for _ in 0..count {
        let tag = *payload
            .get(p)
            .ok_or_else(|| "truncated shared_regions type section".to_string())?;
        p += 1;
        if tag != 0x60 {
            return Err(format!(
                "shared_regions type section invalid func type tag 0x{tag:02x}"
            ));
        }
        let param_cnt = read_wasm_u32_leb(payload, &mut p)?;
        for _ in 0..param_cnt {
            let b = *payload
                .get(p)
                .ok_or_else(|| "truncated shared_regions param type".to_string())?;
            p += 1;
            validate_shared_regions_valtype(b, allow_simd, "param")?;
        }
        let res_cnt = read_wasm_u32_leb(payload, &mut p)?;
        for _ in 0..res_cnt {
            let b = *payload
                .get(p)
                .ok_or_else(|| "truncated shared_regions result type".to_string())?;
            p += 1;
            validate_shared_regions_valtype(b, allow_simd, "result")?;
        }
    }
    if p != payload.len() {
        return Err("trailing bytes in shared_regions type section".into());
    }
    Ok(())
}

/// Structurally parses Wasm code-section function bodies (locals + opcode immediates) so literal
/// immediate payloads (e.g. `i32.const 0xFE` or `v128.const` bytes) never false-positive, while
/// strictly rejecting guest atomics (`0xFE`), relaxed-SIMD (`0xFD` sub-opcode `>= 0x100`),
/// SIMD opcodes (`0xFD`) in scalar `wasm_shared_regions`, float ops, `memory.grow`, and
/// `call_indirect`.
fn validate_shared_regions_wasm_code_section(
    payload: &[u8],
    allow_simd: bool,
) -> Result<(), String> {
    let mut p = 0usize;
    let func_count = read_wasm_u32_leb(payload, &mut p)?;
    for _ in 0..func_count {
        let body_size = read_wasm_u32_leb(payload, &mut p)? as usize;
        let body_end = p
            .checked_add(body_size)
            .ok_or_else(|| "shared_regions code body size overflow".to_string())?;
        let body = payload
            .get(p..body_end)
            .ok_or_else(|| "truncated shared_regions function body".to_string())?;
        p = body_end;

        let mut bp = 0usize;
        let local_decls = read_wasm_u32_leb(body, &mut bp)?;
        for _ in 0..local_decls {
            let _cnt = read_wasm_u32_leb(body, &mut bp)?;
            let ty = *body
                .get(bp)
                .ok_or_else(|| "truncated shared_regions local decl".to_string())?;
            bp += 1;
            validate_shared_regions_valtype(ty, allow_simd, "local")?;
        }

        let mut depth: usize = 1;
        while depth > 0 {
            let op = *body
                .get(bp)
                .ok_or_else(|| "unterminated shared_regions function body".to_string())?;
            bp += 1;
            match op {
                0x02..=0x04 => {
                    let bt = *body
                        .get(bp)
                        .ok_or_else(|| "truncated shared_regions block type".to_string())?;
                    bp += 1;
                    validate_shared_regions_blocktype(bt, allow_simd)?;
                    depth = depth
                        .checked_add(1)
                        .ok_or_else(|| "shared_regions block depth overflow".to_string())?;
                }
                0x05 => {
                    if depth <= 1 {
                        return Err("unexpected else (0x05) at top level of function body".into());
                    }
                }
                0x0b => {
                    depth -= 1;
                }
                0x00 | 0x01 | 0x0f | 0x1a | 0x1b => {}
                0x0c | 0x0d | 0x10 | 0x20..=0x22 => {
                    let _ = read_wasm_u32_leb(body, &mut bp)?;
                }
                0x11 => {
                    return Err("shared_regions module forbids call_indirect (0x11)".into());
                }
                0x28 | 0x29 | 0x2c..=0x37 | 0x3a..=0x3e => {
                    let _align = read_wasm_u32_leb(body, &mut bp)?;
                    let _offset = read_wasm_u32_leb(body, &mut bp)?;
                }
                0x3f => {
                    let mem_idx = *body
                        .get(bp)
                        .ok_or_else(|| "truncated memory.size immediate".to_string())?;
                    bp += 1;
                    if mem_idx != 0x00 {
                        return Err(format!(
                            "shared_regions memory.size requires memory index 0x00, got 0x{mem_idx:02x}"
                        ));
                    }
                }
                0x40 => {
                    return Err("shared_regions module forbids memory.grow (0x40)".into());
                }
                0x41 => skip_wasm_sleb(body, &mut bp, 5)?,
                0x42 => skip_wasm_sleb(body, &mut bp, 10)?,
                0x45..=0x5a | 0x67..=0x8a | 0xa7 | 0xac | 0xad | 0xc0..=0xc4 => {}
                0xfe => {
                    return Err(
                        "shared_regions module forbids guest atomic opcode prefix 0xfe".into(),
                    );
                }
                0xfd => {
                    let sub_op = read_wasm_u32_leb(body, &mut bp)?;
                    if sub_op >= 0x100 {
                        return Err(format!(
                            "shared_regions module forbids relaxed-SIMD opcode 0xfd 0x{sub_op:x}"
                        ));
                    }
                    if !allow_simd {
                        return Err(format!(
                            "shared_regions scalar profile forbids SIMD opcode 0xfd 0x{sub_op:x}"
                        ));
                    }
                    match sub_op {
                        0 | 11 => {
                            let _align = read_wasm_u32_leb(body, &mut bp)?;
                            let _offset = read_wasm_u32_leb(body, &mut bp)?;
                        }
                        12 => {
                            let end = bp
                                .checked_add(16)
                                .ok_or_else(|| "v128.const offset overflow".to_string())?;
                            if end > body.len() {
                                return Err("truncated v128.const 16-byte immediate".into());
                            }
                            bp = end;
                        }
                        27 | 29 | 30 => {
                            let lane = *body
                                .get(bp)
                                .ok_or_else(|| "truncated SIMD lane immediate".to_string())?;
                            bp += 1;
                            let max_lanes = if sub_op == 27 { 4 } else { 2 };
                            if lane >= max_lanes {
                                return Err(format!(
                                    "SIMD lane index {lane} out of range 0..{max_lanes}"
                                ));
                            }
                        }
                        18 | 55 | 77..=81 | 203 | 205 | 206 | 209 | 213 => {}
                        other => {
                            if is_wasm_float_simd_subop(other) {
                                return Err(format!(
                                    "shared_regions module forbids floating-point SIMD opcode 0xfd 0x{other:x}"
                                ));
                            }
                            return Err(format!(
                                "shared_regions module forbids unsupported SIMD opcode 0xfd 0x{other:x}"
                            ));
                        }
                    }
                }
                other => {
                    if is_wasm_float_opcode(other) {
                        return Err(format!(
                            "shared_regions module forbids floating-point opcode 0x{other:02x}"
                        ));
                    }
                    return Err(format!(
                        "shared_regions module forbids unsupported opcode 0x{other:02x}"
                    ));
                }
            }
        }
        if bp != body.len() {
            return Err("trailing bytes in shared_regions function body".into());
        }
    }
    if p != payload.len() {
        return Err("trailing bytes in shared_regions code section".into());
    }
    Ok(())
}

/// Defense-in-depth binary section and opcode check for Level 3 `shared_regions` Wasm profiles
/// (`wasm_shared_regions` with `allow_simd = false`, `wasm_shared_regions_simd128` with
/// `allow_simd = true`):
/// - Strictly ONE import: `"env"."memory"` shared linear memory (`flags == 0x03`, `min == max`, `1..=1200`),
/// - Strictly forbids internal memory (section 5), table (4), global (6), start (8), elem (9),
///   data (11), and data-count (12) sections,
/// - Structurally screens type and code sections to forbid guest atomics (`0xFE`), relaxed-SIMD
///   (`0xFD` sub-opcode `>= 0x100`), SIMD (`0xFD`/`v128`) in scalar `wasm_shared_regions`, floats,
///   `memory.grow`, and `call_indirect`.
pub fn validate_shared_regions_wasm_binary_sections_for_profile(
    raw_bytes: &[u8],
    allow_simd: bool,
) -> Result<u32, String> {
    let mut pos = WASM_BINARY_HEADER.len();
    let mut saw_shared_import: Option<u32> = None;
    while pos < raw_bytes.len() {
        let sec_id = raw_bytes[pos];
        pos += 1;
        let sec_len = read_wasm_u32_leb(raw_bytes, &mut pos)? as usize;
        let end = pos
            .checked_add(sec_len)
            .ok_or_else(|| "Wasm shared_regions section length overflow".to_string())?;
        let payload = raw_bytes
            .get(pos..end)
            .ok_or_else(|| "truncated Wasm shared_regions section payload".to_string())?;
        pos = end;
        match sec_id {
            1 => validate_shared_regions_wasm_type_section(payload, allow_simd)?,
            3 | 7 => {}
            10 => validate_shared_regions_wasm_code_section(payload, allow_simd)?,
            2 => {
                if saw_shared_import.is_some() {
                    return Err("duplicate Wasm import section in shared_regions module".into());
                }
                let mut p = 0usize;
                let count = read_wasm_u32_leb(payload, &mut p)?;
                if count != 1 {
                    return Err(format!(
                        "shared_regions module must declare exactly 1 import ('env.memory'), got {count}"
                    ));
                }
                let mod_name = read_wasm_str(payload, &mut p)?;
                let field_name = read_wasm_str(payload, &mut p)?;
                if mod_name != "env" || field_name != "memory" {
                    return Err(format!(
                        "shared_regions module forbids import '{mod_name}.{field_name}' (only 'env.memory' allowed)"
                    ));
                }
                let kind = *payload
                    .get(p)
                    .ok_or_else(|| "truncated shared_regions import descriptor".to_string())?;
                p += 1;
                if kind != 0x02 {
                    return Err(format!(
                        "shared_regions import 'env.memory' must be memory kind 0x02, got 0x{kind:02x}"
                    ));
                }
                let flags = *payload
                    .get(p)
                    .ok_or_else(|| "truncated shared_regions memory flags".to_string())?;
                p += 1;
                if flags != 0x03 {
                    return Err(format!(
                        "shared_regions import 'env.memory' must declare bounded shared limits (flags 0x03), got 0x{flags:02x}"
                    ));
                }
                let min_p = read_wasm_u32_leb(payload, &mut p)?;
                let max_p = read_wasm_u32_leb(payload, &mut p)?;
                if min_p != max_p || min_p < 1 || max_p > WASM_SHARED_REGIONS_MAX_PAGES {
                    return Err(format!(
                        "shared_regions import 'env.memory' requires 1 <= min == max <= {WASM_SHARED_REGIONS_MAX_PAGES}, got ({min_p}, {max_p})"
                    ));
                }
                if p != payload.len() {
                    return Err("trailing bytes in shared_regions import section".into());
                }
                saw_shared_import = Some(min_p);
            }
            5 => {
                return Err(
                    "shared_regions module forbids internal memory section (section 5); must import shared 'env.memory'"
                        .into(),
                );
            }
            4 | 6 | 8 | 9 | 11 | 12 => {
                return Err(format!(
                    "shared_regions module forbids Wasm section {sec_id}"
                ));
            }
            other => {
                return Err(format!(
                    "shared_regions module forbids unknown/custom Wasm section {other}"
                ));
            }
        }
    }
    match saw_shared_import {
        Some(pages) => Ok(pages),
        None => Err("shared_regions module missing required 'env.memory' shared import".into()),
    }
}

/// Defense-in-depth binary section check for Level 3 `shared_regions` Wasm modules
/// (permits integer SIMD128 opcodes; use `validate_shared_regions_wasm_binary_sections_for_profile`
/// to enforce scalar-only screening).
pub fn validate_shared_regions_wasm_binary_sections(raw_bytes: &[u8]) -> Result<u32, String> {
    validate_shared_regions_wasm_binary_sections_for_profile(raw_bytes, true)
}

/// Validates a `shared_regions` Wasm module binary AND enforces exact equality between the
/// module's imported shared `env.memory` page count and the requested execution-plan page count.
pub fn validate_shared_regions_wasm_binary_pages(
    raw_bytes: &[u8],
    expected_pages: u32,
) -> Result<(), String> {
    let imported_pages = validate_shared_regions_wasm_binary_sections(raw_bytes)?;
    if imported_pages != expected_pages {
        return Err(format!(
            "shared_regions Wasm binary imports {imported_pages} shared pages, but execution plan requested {expected_pages} shared pages"
        ));
    }
    Ok(())
}
