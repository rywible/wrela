//! Data models, error types, and canonical JSON codecs for the crash-safe CAS.

use std::collections::BTreeSet;
use std::fmt;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_spec::{BehaviorId, CostBound, CostVec, DeployId, Digest, Hasher, sha256};

use crate::comparator::validate_stdlib_module_name;
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{CoreKernelId, TargetConeId, validate_target_module_name};
use crate::tcb_policy::{
    ArchiveInsertOutcome, ArchiveReceiptRef, CandidateMetrics, CompositionStyle, DominanceVerdict,
    NicheKey,
};

const HEAD_CHECKSUM_DOMAIN: &str = "wrela.cas.head.v1";

/// Error returned by CAS operations (always fail-closed on integrity or recovery violations).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CasError {
    Io {
        path: PathBuf,
        message: String,
    },
    NotFound {
        what: String,
    },
    CorruptObject {
        expected: Digest,
        actual: Digest,
        path: PathBuf,
    },
    CorruptHead {
        path: PathBuf,
        reason: String,
    },
    CorruptReceipt {
        path: PathBuf,
        reason: String,
    },
    CorruptRecord {
        digest: Digest,
        reason: String,
    },
    CoreKernelIdMismatch {
        expected: CoreKernelId,
        actual: CoreKernelId,
        context: String,
    },
    TargetConeIdMismatch {
        expected: TargetConeId,
        actual: TargetConeId,
        target_modules: Vec<String>,
        context: String,
    },
    RecoveryRequired {
        reason: String,
        behavior_id: Option<BehaviorId>,
        orphan_receipts: Vec<Digest>,
    },
    PromotionRejected {
        verdict: DominanceVerdict,
        reason: String,
    },
    MissingCompiler,
    InvalidInput(String),
}

impl fmt::Display for CasError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, message } => {
                write!(f, "CAS I/O error at {}: {message}", path.display())
            }
            Self::NotFound { what } => write!(f, "CAS item not found: {what}"),
            Self::CorruptObject {
                expected,
                actual,
                path,
            } => write!(
                f,
                "corrupt verified object {}: expected SHA-256 {expected}, found {actual}",
                path.display()
            ),
            Self::CorruptHead { path, reason } => {
                write!(f, "corrupt verified head {}: {reason}", path.display())
            }
            Self::CorruptReceipt { path, reason } => {
                write!(f, "corrupt verified receipt {}: {reason}", path.display())
            }
            Self::CorruptRecord { digest, reason } => {
                write!(f, "corrupt InstallRecord {digest}: {reason}")
            }
            Self::CoreKernelIdMismatch {
                expected,
                actual,
                context,
            } => write!(
                f,
                "core_kernel_id mismatch ({context}): current core TCB is {expected}, artifact bound to {actual}"
            ),
            Self::TargetConeIdMismatch {
                expected,
                actual,
                target_modules,
                context,
            } => write!(
                f,
                "target_cone_id mismatch ({context}, modules={target_modules:?}): current target cone is {expected}, artifact bound to {actual}"
            ),
            Self::RecoveryRequired {
                reason,
                behavior_id,
                orphan_receipts,
            } => {
                write!(f, "RecoveryRequired: {reason}")?;
                if let Some(bid) = behavior_id {
                    write!(f, " (behavior_id={bid})")?;
                }
                write!(f, " [{} orphan receipt(s)]", orphan_receipts.len())
            }
            Self::PromotionRejected { verdict, reason } => {
                write!(f, "promotion rejected ({verdict:?}): {reason}")
            }
            Self::MissingCompiler => f.write_str(
                "no verified Stage-2 compiler installed in .cas/heads/compiler (pass `--compiler <cmd>` to run an external Stage-1 compiler)",
            ),
            Self::InvalidInput(msg) => write!(f, "invalid CAS input: {msg}"),
        }
    }
}

impl std::error::Error for CasError {}

/// Verified head slot discriminator matching `.cas/heads/*`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeadSlot {
    App(BehaviorId),
    Archive(BehaviorId),
    Refutation(BehaviorId),
    Lift(BehaviorId),
    Checker(Digest),
    Compiler,
    Stdlib,
}

impl HeadSlot {
    pub fn kind(&self) -> InstallKind {
        match self {
            Self::App(_) => InstallKind::App,
            Self::Archive(_) => InstallKind::Archive,
            Self::Refutation(_) => InstallKind::Refutation,
            Self::Lift(_) => InstallKind::Lift,
            Self::Checker(_) => InstallKind::Checker,
            Self::Compiler => InstallKind::Compiler,
            Self::Stdlib => InstallKind::Stdlib,
        }
    }

    pub fn canonical_slot_key(&self) -> String {
        match self {
            Self::App(bid) => format!("app/{bid}"),
            Self::Archive(bid) => format!("archive/{bid}"),
            Self::Refutation(bid) => format!("refutation/{bid}"),
            Self::Lift(bid) => format!("lift/{bid}"),
            Self::Checker(bin) => format!("checker/{bin}"),
            Self::Compiler => "compiler".to_string(),
            Self::Stdlib => "stdlib".to_string(),
        }
    }

    pub fn rel_path(&self) -> PathBuf {
        match self {
            Self::App(bid) => PathBuf::from("app").join(bid.to_hex()),
            Self::Archive(bid) => PathBuf::from("archive").join(bid.to_hex()),
            Self::Refutation(bid) => PathBuf::from("refutation").join(bid.to_hex()),
            Self::Lift(bid) => PathBuf::from("lift").join(bid.to_hex()),
            Self::Checker(bin) => PathBuf::from("checker").join(bin.to_hex()),
            Self::Compiler => PathBuf::from("compiler"),
            Self::Stdlib => PathBuf::from("stdlib"),
        }
    }

    pub fn parse_slot_key(raw: &str) -> Result<Self, CasError> {
        let s = raw.trim();
        if s == "compiler" {
            return Ok(Self::Compiler);
        }
        if s == "stdlib" {
            return Ok(Self::Stdlib);
        }
        if let Some(hex) = s.strip_prefix("app/") {
            let bid = BehaviorId::from_hex(hex)
                .map_err(|e| CasError::InvalidInput(format!("invalid app behavior_id: {e}")))?;
            return Ok(Self::App(bid));
        }
        if let Some(hex) = s.strip_prefix("archive/") {
            let bid = BehaviorId::from_hex(hex).map_err(|e| {
                CasError::InvalidInput(format!("invalid archive behavior_id: {e}"))
            })?;
            return Ok(Self::Archive(bid));
        }
        if let Some(hex) = s.strip_prefix("refutation/") {
            let bid = BehaviorId::from_hex(hex).map_err(|e| {
                CasError::InvalidInput(format!("invalid refutation behavior_id: {e}"))
            })?;
            return Ok(Self::Refutation(bid));
        }
        if let Some(hex) = s.strip_prefix("lift/") {
            let bid = BehaviorId::from_hex(hex)
                .map_err(|e| CasError::InvalidInput(format!("invalid lift behavior_id: {e}")))?;
            return Ok(Self::Lift(bid));
        }
        if let Some(hex) = s.strip_prefix("checker/") {
            let dig = Digest::from_hex(hex)
                .map_err(|e| CasError::InvalidInput(format!("invalid checker digest: {e}")))?;
            return Ok(Self::Checker(dig));
        }
        Err(CasError::InvalidInput(format!(
            "unrecognized verified head slot '{s}'"
        )))
    }
}

/// Kind of immutable `InstallRecord` stored in `.cas/objects/<sha256>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstallKind {
    App,
    Archive,
    Refutation,
    Lift,
    Checker,
    Compiler,
    Stdlib,
}

impl InstallKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::App => "app_head",
            Self::Archive => "archive_head",
            Self::Refutation => "refutation_head",
            Self::Lift => "lift_head",
            Self::Checker => "checker_head",
            Self::Compiler => "compiler_head",
            Self::Stdlib => "stdlib_head",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "app_head" => Ok(Self::App),
            "archive_head" => Ok(Self::Archive),
            "refutation_head" => Ok(Self::Refutation),
            "lift_head" => Ok(Self::Lift),
            "checker_head" => Ok(Self::Checker),
            "compiler_head" => Ok(Self::Compiler),
            "stdlib_head" => Ok(Self::Stdlib),
            other => Err(format!("unknown InstallKind '{other}'")),
        }
    }
}

/// Immutable hash-linked lineage record stored in `.cas/objects/<record_digest>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallRecord {
    pub schema_version: u64,
    pub kind: InstallKind,
    pub slot: String,
    pub target_digest: Digest,
    pub prev_record_digest: Option<Digest>,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub reason: String,
}

impl InstallRecord {
    pub fn to_json(&self) -> JsonValue {
        let prev = match self.prev_record_digest {
            Some(d) => JsonValue::Str(d.to_hex()),
            None => JsonValue::Null,
        };
        JsonValue::object(vec![
            ("record_type", JsonValue::from("install_record")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("kind", JsonValue::from(self.kind.as_str())),
            ("slot", JsonValue::from(self.slot.as_str())),
            ("target_digest", JsonValue::Str(self.target_digest.to_hex())),
            ("prev_record_digest", prev),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            ("reason", JsonValue::from(self.reason.as_str())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if val.req_str("record_type")? != "install_record" {
            return Err("not an install_record".to_string());
        }
        let schema_version = val.req_u64("schema_version")?;
        let kind = InstallKind::parse(val.req_str("kind")?)?;
        let slot = val.req_str("slot")?.to_string();
        let target_digest = Digest::from_hex(val.req_str("target_digest")?)
            .map_err(|e| format!("invalid target_digest: {e}"))?;
        let prev_record_digest = match val.get("prev_record_digest") {
            Some(JsonValue::Null) | None => None,
            Some(JsonValue::Str(s)) => Some(
                Digest::from_hex(s).map_err(|e| format!("invalid prev_record_digest: {e}"))?,
            ),
            Some(_) => return Err("prev_record_digest must be string or null".to_string()),
        };
        let core_kernel_id = CoreKernelId::from_hex(val.req_str("core_kernel_id")?)
            .map_err(|e| format!("invalid core_kernel_id: {e}"))?;
        let target_cone_id = TargetConeId::from_hex(val.req_str("target_cone_id")?)
            .map_err(|e| format!("invalid target_cone_id: {e}"))?;
        let reason = val.req_str("reason")?.to_string();
        Ok(Self {
            schema_version,
            kind,
            slot,
            target_digest,
            prev_record_digest,
            core_kernel_id,
            target_cone_id,
            reason,
        })
    }
}

/// Checksummed head file format stored at `.cas/heads/<slot>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChecksummedHead {
    pub record_digest: Digest,
    pub head_sha256: Digest,
}

impl ChecksummedHead {
    pub fn compute_checksum(slot_key: &str, record_digest: Digest) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(HEAD_CHECKSUM_DOMAIN);
        h.update_len_prefixed(slot_key.as_bytes());
        h.update_len_prefixed(record_digest.as_bytes());
        h.finalize()
    }

    pub fn new(slot_key: &str, record_digest: Digest) -> Self {
        Self {
            record_digest,
            head_sha256: Self::compute_checksum(slot_key, record_digest),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_digest", JsonValue::Str(self.record_digest.to_hex())),
            ("head_sha256", JsonValue::Str(self.head_sha256.to_hex())),
        ])
    }

    pub fn parse_and_verify(slot_key: &str, bytes: &[u8], path: &Path) -> Result<Self, CasError> {
        let text = std::str::from_utf8(bytes).map_err(|e| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason: format!("non-UTF-8 head file: {e}"),
        })?;
        let val = parse_json(text).map_err(|e| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason: format!("malformed head JSON: {e}"),
        })?;
        let record_hex = val.req_str("record_digest").map_err(|reason| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason,
        })?;
        let checksum_hex = val.req_str("head_sha256").map_err(|reason| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason,
        })?;
        let record_digest = Digest::from_hex(record_hex).map_err(|e| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason: format!("invalid record_digest hex: {e}"),
        })?;
        let head_sha256 = Digest::from_hex(checksum_hex).map_err(|e| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason: format!("invalid head_sha256 hex: {e}"),
        })?;
        let expected = Self::compute_checksum(slot_key, record_digest);
        if head_sha256 != expected {
            return Err(CasError::CorruptHead {
                path: path.to_path_buf(),
                reason: format!(
                    "head_sha256 mismatch for slot '{slot_key}': expected {expected}, found {head_sha256}"
                ),
            });
        }
        Ok(Self {
            record_digest,
            head_sha256,
        })
    }
}

/// Kind of immutable verified admission receipt.
#[allow(clippy::enum_variant_names)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReceiptKind {
    AppAdmission,
    RefutationAdmission,
    LiftAdmission,
    CheckerAdmission,
    CompilerAdmission,
    StdlibAdmission,
}

impl ReceiptKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AppAdmission => "app_admission",
            Self::RefutationAdmission => "refutation_admission",
            Self::LiftAdmission => "lift_admission",
            Self::CheckerAdmission => "checker_admission",
            Self::CompilerAdmission => "compiler_admission",
            Self::StdlibAdmission => "stdlib_admission",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "app_admission" => Ok(Self::AppAdmission),
            "refutation_admission" => Ok(Self::RefutationAdmission),
            "lift_admission" => Ok(Self::LiftAdmission),
            "checker_admission" => Ok(Self::CheckerAdmission),
            "compiler_admission" => Ok(Self::CompilerAdmission),
            "stdlib_admission" => Ok(Self::StdlibAdmission),
            other => Err(format!("unknown receipt kind '{other}'")),
        }
    }
}

/// Deterministic canonical body of a verified admission receipt.
/// Its canonical JSON SHA-256 IS the immutable `receipt_id`.
///
/// Binds `(core_kernel_id, target_cone_id, target_modules)` so editing a `WrelaTargets`
/// module invalidates ONLY receipts whose target cone imports that module, while leaving
/// pure `WrelaCore` and disjoint-target receipts valid. Export digests hash the
/// **uncompressed** NDJSON bytes so `receipt_id` is independent of zstd compression level.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptBody {
    pub schema_version: u64,
    pub kind: ReceiptKind,
    pub behavior_id: Option<BehaviorId>,
    pub deploy_id: Option<DeployId>,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub checker_mode: String,
    pub sandboxed: bool,
    pub spec_digest: Option<Digest>,
    pub bin_digest: Digest,
    pub challenge_export_digest: Option<Digest>,
    pub proof_export_digest: Option<Digest>,
    pub solution_source_digest: Option<Digest>,
    pub stdlib_digest: Option<Digest>,
    pub cost_bound: CostBound,
    pub min_n: u64,
    pub representative_n: u64,
    pub representative_cost: CostVec,
    pub code_bytes: u64,
    pub composition_style: CompositionStyle,
    pub niche: NicheKey,
    pub kernels_ok: u64,
    pub kernels_total: u64,
    pub kernel_names: Vec<String>,
}

impl ReceiptBody {
    pub fn canonical_json_bytes(&self) -> Vec<u8> {
        self.to_json().to_canonical_string().into_bytes()
    }

    pub fn receipt_id(&self) -> Digest {
        sha256(&self.canonical_json_bytes())
    }

    /// Validates strict structural consistency between `target_modules` and `target_cone_id`:
    /// - empty `target_modules` <=> `target_cone_id == TargetConeId::empty()`,
    /// - every module in `target_modules` is a valid `WrelaTargets.*` identifier.
    pub fn validate_target_cone_fields(&self) -> Result<(), String> {
        for m in &self.target_modules {
            validate_target_module_name(m).map_err(|e| e.to_string())?;
        }
        if self.target_modules.is_empty() && !self.target_cone_id.is_empty() {
            return Err(format!(
                "receipt with empty target_modules must bind TargetConeId::empty(), found {}",
                self.target_cone_id
            ));
        }
        if !self.target_modules.is_empty() && self.target_cone_id.is_empty() {
            return Err(format!(
                "receipt with non-empty target_modules {:?} cannot bind TargetConeId::empty()",
                self.target_modules
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let opt_dig = |d: Option<Digest>| match d {
            Some(v) => JsonValue::Str(v.to_hex()),
            None => JsonValue::Null,
        };
        let mut names = self.kernel_names.clone();
        names.sort();
        let mut target_mods = self.target_modules.clone();
        target_mods.sort();
        target_mods.dedup();
        JsonValue::object(vec![
            ("record_type", JsonValue::from("receipt_body")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("kind", JsonValue::from(self.kind.as_str())),
            (
                "behavior_id",
                opt_dig(self.behavior_id.map(|b| b.digest())),
            ),
            ("deploy_id", opt_dig(self.deploy_id.map(|d| d.digest()))),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            (
                "target_modules",
                JsonValue::Array(target_mods.into_iter().map(JsonValue::Str).collect()),
            ),
            ("checker_mode", JsonValue::from(self.checker_mode.as_str())),
            ("sandboxed", JsonValue::Bool(self.sandboxed)),
            ("spec_digest", opt_dig(self.spec_digest)),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            (
                "challenge_export_digest",
                opt_dig(self.challenge_export_digest),
            ),
            ("proof_export_digest", opt_dig(self.proof_export_digest)),
            (
                "solution_source_digest",
                opt_dig(self.solution_source_digest),
            ),
            ("stdlib_digest", opt_dig(self.stdlib_digest)),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            ("min_n", JsonValue::Uint(self.min_n)),
            ("representative_n", JsonValue::Uint(self.representative_n)),
            (
                "representative_cost",
                JsonValue::object(vec![
                    ("alu", JsonValue::Uint(self.representative_cost.alu)),
                    ("mem", JsonValue::Uint(self.representative_cost.mem)),
                    ("branch", JsonValue::Uint(self.representative_cost.branch)),
                    ("mul_div", JsonValue::Uint(self.representative_cost.mul_div)),
                ]),
            ),
            ("code_bytes", JsonValue::Uint(self.code_bytes)),
            (
                "composition_style",
                JsonValue::from(self.composition_style.as_str()),
            ),
            ("niche", self.niche.to_json()),
            ("kernels_ok", JsonValue::Uint(self.kernels_ok)),
            ("kernels_total", JsonValue::Uint(self.kernels_total)),
            (
                "kernel_names",
                JsonValue::Array(names.into_iter().map(JsonValue::Str).collect()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if val.req_str("record_type")? != "receipt_body" {
            return Err("not a receipt_body".to_string());
        }
        let opt_dig = |key: &str| -> Result<Option<Digest>, String> {
            match val.get(key) {
                None | Some(JsonValue::Null) => Ok(None),
                Some(JsonValue::Str(s)) => {
                    Digest::from_hex(s).map(Some).map_err(|e| format!("invalid {key}: {e}"))
                }
                Some(_) => Err(format!("field '{key}' must be string or null")),
            }
        };
        let schema_version = val.req_u64("schema_version")?;
        let kind = ReceiptKind::parse(val.req_str("kind")?)?;
        let behavior_id = opt_dig("behavior_id")?.map(BehaviorId::new);
        let deploy_id = opt_dig("deploy_id")?.map(DeployId::new);
        let core_kernel_id = CoreKernelId::from_hex(val.req_str("core_kernel_id")?)
            .map_err(|e| format!("invalid core_kernel_id: {e}"))?;
        let target_cone_id = TargetConeId::from_hex(val.req_str("target_cone_id")?)
            .map_err(|e| format!("invalid target_cone_id: {e}"))?;
        let mut target_modules = Vec::new();
        for item in val.req_array("target_modules")? {
            let s = item
                .as_str()
                .ok_or_else(|| "target_modules entries must be strings".to_string())?;
            target_modules.push(s.to_string());
        }
        target_modules.sort();
        target_modules.dedup();
        let checker_mode = val.req_str("checker_mode")?.to_string();
        let sandboxed = val.req_bool("sandboxed")?;
        let spec_digest = opt_dig("spec_digest")?;
        let bin_digest = Digest::from_hex(val.req_str("bin_digest")?)
            .map_err(|e| format!("invalid bin_digest: {e}"))?;
        let challenge_export_digest = opt_dig("challenge_export_digest")?;
        let proof_export_digest = opt_dig("proof_export_digest")?;
        let solution_source_digest = opt_dig("solution_source_digest")?;
        let stdlib_digest = opt_dig("stdlib_digest")?;
        let cost_bound = CostBound::parse(val.req_str("cost_bound_csv")?)
            .map_err(|e| format!("invalid cost_bound_csv: {e}"))?;
        let min_n = val.req_u64("min_n")?;
        let representative_n = val.req_u64("representative_n")?;
        let rc_obj = val.req_object("representative_cost")?;
        let representative_cost = CostVec {
            alu: rc_obj.req_u64("alu")?,
            mem: rc_obj.req_u64("mem")?,
            branch: rc_obj.req_u64("branch")?,
            mul_div: rc_obj.req_u64("mul_div")?,
        };
        let code_bytes = val.req_u64("code_bytes")?;
        let composition_style = CompositionStyle::parse(val.req_str("composition_style")?)?;
        let niche = NicheKey::from_json(val.req_object("niche")?)?;
        let kernels_ok = val.req_u64("kernels_ok")?;
        let kernels_total = val.req_u64("kernels_total")?;
        let mut kernel_names = Vec::new();
        for item in val.req_array("kernel_names")? {
            let s = item
                .as_str()
                .ok_or_else(|| "kernel_names entries must be strings".to_string())?;
            kernel_names.push(s.to_string());
        }
        let body = Self {
            schema_version,
            kind,
            behavior_id,
            deploy_id,
            core_kernel_id,
            target_cone_id,
            target_modules,
            checker_mode,
            sandboxed,
            spec_digest,
            bin_digest,
            challenge_export_digest,
            proof_export_digest,
            solution_source_digest,
            stdlib_digest,
            cost_bound,
            min_n,
            representative_n,
            representative_cost,
            code_bytes,
            composition_style,
            niche,
            kernels_ok,
            kernels_total,
            kernel_names,
        };
        body.validate_target_cone_fields()?;
        Ok(body)
    }

    /// Returns uncompressed export NDJSON digests referenced by this receipt (stored zstd-compressed
    /// on disk under `.cas/objects/<uncompressed_digest>` and verified via `get_verified_export_object`).
    pub fn export_object_digests(&self) -> Vec<Digest> {
        let mut out = Vec::new();
        if let Some(d) = self.challenge_export_digest {
            out.push(d);
        }
        if let Some(d) = self.proof_export_digest {
            out.push(d);
        }
        out
    }

    /// Returns non-export raw object digests verified directly via `get_verified_object`.
    pub fn non_export_object_digests(&self) -> Vec<Digest> {
        let mut out = vec![self.bin_digest];
        if let Some(d) = self.spec_digest {
            out.push(d);
        }
        if let Some(d) = self.solution_source_digest {
            out.push(d);
        }
        if let Some(d) = self.stdlib_digest {
            out.push(d);
        }
        out
    }

    pub fn referenced_object_digests(&self) -> Vec<Digest> {
        let mut out = self.non_export_object_digests();
        out.extend(self.export_object_digests());
        out
    }

    pub fn to_candidate_metrics(&self, receipt_id: Digest) -> ArchiveReceiptRef {
        CandidateMetrics {
            receipt_id,
            cost: self.representative_cost,
            cost_bound: self.cost_bound,
            min_n: self.min_n,
            max_n: self.representative_n,
            code_bytes: self.code_bytes as usize,
        }
    }
}

/// Non-deterministic execution telemetry separated from canonical `ReceiptBody`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptTelemetry {
    pub wall_time_ms: u64,
    pub recorded_unix_secs: u64,
}

impl ReceiptTelemetry {
    pub fn now(wall_time_ms: u64) -> Self {
        let secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        Self {
            wall_time_ms,
            recorded_unix_secs: secs,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("wall_time_ms", JsonValue::Uint(self.wall_time_ms)),
            ("recorded_unix_secs", JsonValue::Uint(self.recorded_unix_secs)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            wall_time_ms: val.req_u64("wall_time_ms")?,
            recorded_unix_secs: val.req_u64("recorded_unix_secs")?,
        })
    }
}

/// Complete immutable admission receipt stored at `.cas/receipts/<receipt_id>.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissionReceipt {
    pub receipt_id: Digest,
    pub body: ReceiptBody,
    pub telemetry: ReceiptTelemetry,
}

impl AdmissionReceipt {
    pub fn new(body: ReceiptBody, telemetry: ReceiptTelemetry) -> Self {
        let receipt_id = body.receipt_id();
        Self {
            receipt_id,
            body,
            telemetry,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("canonical_body", self.body.to_json()),
            ("telemetry", self.telemetry.to_json()),
        ])
    }

    pub fn parse_and_verify(
        expected_id: Digest,
        bytes: &[u8],
        path: &Path,
    ) -> Result<Self, CasError> {
        let text = std::str::from_utf8(bytes).map_err(|e| CasError::CorruptReceipt {
            path: path.to_path_buf(),
            reason: format!("non-UTF-8 receipt: {e}"),
        })?;
        let val = parse_json(text).map_err(|e| CasError::CorruptReceipt {
            path: path.to_path_buf(),
            reason: format!("malformed receipt JSON: {e}"),
        })?;
        let claimed_id = val
            .req_str("receipt_id")
            .and_then(|h| Digest::from_hex(h).map_err(|e| format!("invalid receipt_id: {e}")))
            .map_err(|reason| CasError::CorruptReceipt {
                path: path.to_path_buf(),
                reason,
            })?;
        let body_val = val
            .req_object("canonical_body")
            .map_err(|reason| CasError::CorruptReceipt {
                path: path.to_path_buf(),
                reason,
            })?;
        let body = ReceiptBody::from_json(body_val).map_err(|reason| CasError::CorruptReceipt {
            path: path.to_path_buf(),
            reason,
        })?;
        let tel_val = val
            .req_object("telemetry")
            .map_err(|reason| CasError::CorruptReceipt {
                path: path.to_path_buf(),
                reason,
            })?;
        let telemetry =
            ReceiptTelemetry::from_json(tel_val).map_err(|reason| CasError::CorruptReceipt {
                path: path.to_path_buf(),
                reason,
            })?;

        let actual_id = body.receipt_id();
        if claimed_id != expected_id || actual_id != expected_id {
            return Err(CasError::CorruptReceipt {
                path: path.to_path_buf(),
                reason: format!(
                    "receipt digest mismatch: filename={expected_id}, field={claimed_id}, computed={actual_id}"
                ),
            });
        }
        if !body.sandboxed {
            return Err(CasError::CorruptReceipt {
                path: path.to_path_buf(),
                reason: format!(
                    "receipt {actual_id} was not verified inside sandbox (sandboxed=false)"
                ),
            });
        }
        Ok(Self {
            receipt_id: actual_id,
            body,
            telemetry,
        })
    }
}

/// Single verified module node in a multi-module stdlib DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibModuleEntry {
    pub module_name: String,
    pub source_digest: Digest,
    pub olean_digest: Digest,
    pub export_digest: Digest,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub library_size: u64,
}

impl StdlibModuleEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut consts = self.const_names.clone();
        consts.sort();
        consts.dedup();
        let mut deps = self.deps.clone();
        deps.sort();
        deps.dedup();
        JsonValue::object(vec![
            ("module_name", JsonValue::from(self.module_name.as_str())),
            ("source_digest", JsonValue::Str(self.source_digest.to_hex())),
            ("olean_digest", JsonValue::Str(self.olean_digest.to_hex())),
            ("export_digest", JsonValue::Str(self.export_digest.to_hex())),
            (
                "const_names",
                JsonValue::Array(consts.into_iter().map(JsonValue::Str).collect()),
            ),
            (
                "deps",
                JsonValue::Array(deps.into_iter().map(JsonValue::Str).collect()),
            ),
            ("library_size", JsonValue::Uint(self.library_size)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let mut const_names = Vec::new();
        for item in val.req_array("const_names")? {
            let s = item
                .as_str()
                .ok_or_else(|| "const_names entry must be string".to_string())?;
            const_names.push(s.to_string());
        }
        let mut deps = Vec::new();
        for item in val.req_array("deps")? {
            let s = item
                .as_str()
                .ok_or_else(|| "deps entry must be string".to_string())?;
            deps.push(s.to_string());
        }
        Ok(Self {
            module_name: val.req_str("module_name")?.to_string(),
            source_digest: Digest::from_hex(val.req_str("source_digest")?)
                .map_err(|e| format!("invalid source_digest: {e}"))?,
            olean_digest: Digest::from_hex(val.req_str("olean_digest")?)
                .map_err(|e| format!("invalid olean_digest: {e}"))?,
            export_digest: Digest::from_hex(val.req_str("export_digest")?)
                .map_err(|e| format!("invalid export_digest: {e}"))?,
            const_names,
            deps,
            library_size: val.req_u64("library_size")?,
        })
    }

    pub fn blob_digests(&self) -> [Digest; 3] {
        [self.source_digest, self.olean_digest, self.export_digest]
    }
}

/// Verified multi-module distilled stdlib DAG manifest stored in
/// `.cas/objects/<manifest_digest>` (modules stored in strict topological order:
/// dependencies always precede dependents).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibManifest {
    pub schema_version: u64,
    pub modules: Vec<StdlibModuleEntry>,
    pub spec_behavior_ids: Vec<BehaviorId>,
    pub mdl_before_total: u64,
    pub mdl_after_total: u64,
    pub mdl_saved_units: u64,
}

impl StdlibManifest {
    /// Validates non-emptiness, module names, uniqueness, and strict topological DAG ordering.
    pub fn validate_dag(&self) -> Result<(), String> {
        if self.modules.is_empty() {
            return Err("StdlibManifest must contain at least one module".to_string());
        }
        let mut seen = BTreeSet::new();
        for m in &self.modules {
            validate_stdlib_module_name(&m.module_name).map_err(|e| e.to_string())?;
            for dep in &m.deps {
                if !seen.contains(dep.as_str()) {
                    return Err(format!(
                        "StdlibManifest DAG violation: module '{}' depends on '{}' which does not appear earlier in topological order",
                        m.module_name, dep
                    ));
                }
            }
            if !seen.insert(m.module_name.as_str()) {
                return Err(format!(
                    "StdlibManifest contains duplicate module '{}'",
                    m.module_name
                ));
            }
        }
        Ok(())
    }

    /// Returns all constant names exported across every module in the DAG.
    pub fn all_const_names(&self) -> Vec<String> {
        let mut out = BTreeSet::new();
        for m in &self.modules {
            for c in &m.const_names {
                out.insert(c.clone());
            }
        }
        out.into_iter().collect()
    }

    /// Returns all raw non-export blob digests (`source_digest`, `olean_digest`) across every
    /// module in `self.modules`.
    pub fn non_export_blob_digests(&self) -> Vec<Digest> {
        let mut out = Vec::with_capacity(self.modules.len() * 2);
        for m in &self.modules {
            out.push(m.source_digest);
            out.push(m.olean_digest);
        }
        out
    }

    /// Returns all uncompressed export NDJSON digests across every module in `self.modules`.
    pub fn export_blob_digests(&self) -> Vec<Digest> {
        self.modules.iter().map(|m| m.export_digest).collect()
    }

    /// Returns all blob digests (`source_digest`, `olean_digest`, `export_digest`) across every
    /// module in `self.modules` for canonical GC tracing.
    pub fn all_blob_digests(&self) -> Vec<Digest> {
        let mut out = Vec::with_capacity(self.modules.len() * 3);
        for m in &self.modules {
            out.extend_from_slice(&m.blob_digests());
        }
        out
    }

    pub fn to_json(&self) -> JsonValue {
        let mut ids = self.spec_behavior_ids.clone();
        ids.sort();
        ids.dedup();
        JsonValue::object(vec![
            ("record_type", JsonValue::from("stdlib_manifest")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            (
                "modules",
                JsonValue::Array(self.modules.iter().map(StdlibModuleEntry::to_json).collect()),
            ),
            (
                "spec_behavior_ids",
                JsonValue::Array(ids.into_iter().map(|b| JsonValue::Str(b.to_hex())).collect()),
            ),
            ("mdl_before_total", JsonValue::Uint(self.mdl_before_total)),
            ("mdl_after_total", JsonValue::Uint(self.mdl_after_total)),
            ("mdl_saved_units", JsonValue::Uint(self.mdl_saved_units)),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if val.req_str("record_type")? != "stdlib_manifest" {
            return Err("not a stdlib_manifest".to_string());
        }
        let mut modules = Vec::new();
        for item in val.req_array("modules")? {
            modules.push(StdlibModuleEntry::from_json(item)?);
        }
        let mut ids = Vec::new();
        for item in val.req_array("spec_behavior_ids")? {
            let s = item
                .as_str()
                .ok_or_else(|| "spec_behavior_ids entry must be string".to_string())?;
            ids.push(
                BehaviorId::from_hex(s)
                    .map_err(|e| format!("invalid spec_behavior_id: {e}"))?,
            );
        }
        let manifest = Self {
            schema_version: val.req_u64("schema_version")?,
            modules,
            spec_behavior_ids: ids,
            mdl_before_total: val.req_u64("mdl_before_total")?,
            mdl_after_total: val.req_u64("mdl_after_total")?,
            mdl_saved_units: val.req_u64("mdl_saved_units")?,
        };
        manifest.validate_dag()?;
        Ok(manifest)
    }
}

/// Verified payload for installing or appending one module into the stdlib DAG.
pub struct StdlibModulePayload<'a> {
    pub module_name: &'a str,
    pub source_bytes: &'a [u8],
    pub olean_bytes: &'a [u8],
    pub export_bytes: &'a [u8],
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub library_size: u64,
}

/// One resolved, SHA-256 verified stdlib module from `.cas/objects/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStdlibModule {
    pub entry: StdlibModuleEntry,
    pub source_bytes: Vec<u8>,
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
}

/// Resolved verified stdlib DAG record with its head `(core_kernel_id, target_cone_id)` and receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStdlibRecord {
    pub record_digest: Digest,
    pub receipt_id: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub manifest: StdlibManifest,
    pub modules: Vec<VerifiedStdlibModule>,
}

/// Optional Stage-2 formally proved compiler manifest stored in `.cas/objects/<digest>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCompilerManifest {
    pub schema_version: u64,
    pub name: String,
    pub bin_digest: Digest,
    pub proof_export_digest: Option<Digest>,
    pub cost_bound: CostBound,
}

impl VerifiedCompilerManifest {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from("verified_compiler_manifest")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("name", JsonValue::from(self.name.as_str())),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            (
                "proof_export_digest",
                match self.proof_export_digest {
                    Some(d) => JsonValue::Str(d.to_hex()),
                    None => JsonValue::Null,
                },
            ),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if val.req_str("record_type")? != "verified_compiler_manifest" {
            return Err("not a verified_compiler_manifest".to_string());
        }
        let proof_export_digest = match val.get("proof_export_digest") {
            None | Some(JsonValue::Null) => None,
            Some(JsonValue::Str(s)) => Some(
                Digest::from_hex(s)
                    .map_err(|e| format!("invalid proof_export_digest: {e}"))?,
            ),
            Some(_) => return Err("proof_export_digest must be string or null".to_string()),
        };
        let cost_bound = match val.get("cost_bound_csv").and_then(JsonValue::as_str) {
            Some(s) => CostBound::parse(s).map_err(|e| format!("invalid cost_bound_csv: {e}"))?,
            None => CostBound::zero(),
        };
        Ok(Self {
            schema_version: val.req_u64("schema_version")?,
            name: val.req_str("name")?.to_string(),
            bin_digest: Digest::from_hex(val.req_str("bin_digest")?)
                .map_err(|e| format!("invalid bin_digest: {e}"))?,
            proof_export_digest,
            cost_bound,
        })
    }
}

/// Resolved & cryptographically verified Stage-2 compiler record from `.cas/heads/compiler`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCompilerRecord {
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub name: String,
    pub receipt: AdmissionReceipt,
    pub binary_bytes: Vec<u8>,
    pub words: Vec<u32>,
}

/// Active verified compiler dispatch target resolved from `.cas/heads/compiler`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActiveCompiler {
    VerifiedStage2 {
        record_digest: Digest,
        manifest: VerifiedCompilerManifest,
        receipt: AdmissionReceipt,
        binary_bytes: Vec<u8>,
    },
}

/// Outcome of admitting a verified RV64IM application into `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppAdmissionOutcome {
    pub receipt_id: Digest,
    pub archive_outcome: ArchiveInsertOutcome,
    pub archive_record_digest: Digest,
    pub promoted_head_record: Option<Digest>,
    pub was_genesis: bool,
}

/// Verified executable resolved strictly from `.cas/` for `wrela run`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedExecutable {
    pub receipt: AdmissionReceipt,
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub bin_bytes: Vec<u8>,
    pub words: Vec<u32>,
}

/// Summary report returned by canonical blob-traced `CasStore::gc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GcReport {
    pub live_objects: usize,
    pub deleted_objects: usize,
    pub deleted_receipts: usize,
    pub reclaimed_bytes: u64,
    pub dry_run: bool,
}

/// Outcome of admitting a 6-kernel-verified `SpecImpossible` refutation proof into `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefutationAdmissionOutcome {
    pub receipt_id: Digest,
    pub record_digest: Digest,
}

/// Resolved & cryptographically verified CAS refutation record from `.cas/heads/refutation/<bid>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedRefutationRecord {
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub receipt: AdmissionReceipt,
    pub spec_bytes: Option<Vec<u8>>,
    pub challenge_export: Option<Vec<u8>>,
    pub proof_export: Option<Vec<u8>>,
    pub solution_source: Option<Vec<u8>>,
}

/// Canonical manifest chaining a verified prior-epoch `AppAdmission` receipt into a
/// lifted receipt via `WrelaCore.Constitution.Lift.totalCorrect_lift`, stored content-addressed
/// in `.cas/objects/<lift_manifest_digest>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiftReceipt {
    pub schema_version: u64,
    pub behavior_id: BehaviorId,
    pub source_receipt_id: Digest,
    pub source_core_kernel_id: CoreKernelId,
    pub source_target_cone_id: TargetConeId,
    pub target_core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub bin_digest: Digest,
    pub cost_bound: CostBound,
    pub lift_challenge_export_digest: Digest,
    pub lift_proof_export_digest: Digest,
    pub lift_solution_source_digest: Digest,
}

impl LiftReceipt {
    pub fn canonical_json_bytes(&self) -> Vec<u8> {
        self.to_json().to_canonical_string().into_bytes()
    }

    pub fn digest(&self) -> Digest {
        sha256(&self.canonical_json_bytes())
    }

    pub fn export_object_digests(&self) -> [Digest; 2] {
        [
            self.lift_challenge_export_digest,
            self.lift_proof_export_digest,
        ]
    }

    pub fn non_export_object_digests(&self) -> [Digest; 3] {
        [
            self.source_receipt_id,
            self.bin_digest,
            self.lift_solution_source_digest,
        ]
    }

    pub fn referenced_object_digests(&self) -> Vec<Digest> {
        vec![
            self.source_receipt_id,
            self.bin_digest,
            self.lift_challenge_export_digest,
            self.lift_proof_export_digest,
            self.lift_solution_source_digest,
        ]
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from("lift_receipt")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            (
                "source_receipt_id",
                JsonValue::Str(self.source_receipt_id.to_hex()),
            ),
            (
                "source_core_kernel_id",
                JsonValue::Str(self.source_core_kernel_id.to_hex()),
            ),
            (
                "source_target_cone_id",
                JsonValue::Str(self.source_target_cone_id.to_hex()),
            ),
            (
                "target_core_kernel_id",
                JsonValue::Str(self.target_core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            ("bin_digest", JsonValue::Str(self.bin_digest.to_hex())),
            ("cost_bound_csv", JsonValue::Str(self.cost_bound.to_csv())),
            (
                "lift_challenge_export_digest",
                JsonValue::Str(self.lift_challenge_export_digest.to_hex()),
            ),
            (
                "lift_proof_export_digest",
                JsonValue::Str(self.lift_proof_export_digest.to_hex()),
            ),
            (
                "lift_solution_source_digest",
                JsonValue::Str(self.lift_solution_source_digest.to_hex()),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if val.req_str("record_type")? != "lift_receipt" {
            return Err("not a lift_receipt".to_string());
        }
        Ok(Self {
            schema_version: val.req_u64("schema_version")?,
            behavior_id: BehaviorId::from_hex(val.req_str("behavior_id")?)
                .map_err(|e| format!("invalid behavior_id: {e}"))?,
            source_receipt_id: Digest::from_hex(val.req_str("source_receipt_id")?)
                .map_err(|e| format!("invalid source_receipt_id: {e}"))?,
            source_core_kernel_id: CoreKernelId::from_hex(val.req_str("source_core_kernel_id")?)
                .map_err(|e| format!("invalid source_core_kernel_id: {e}"))?,
            source_target_cone_id: TargetConeId::from_hex(val.req_str("source_target_cone_id")?)
                .map_err(|e| format!("invalid source_target_cone_id: {e}"))?,
            target_core_kernel_id: CoreKernelId::from_hex(val.req_str("target_core_kernel_id")?)
                .map_err(|e| format!("invalid target_core_kernel_id: {e}"))?,
            target_cone_id: TargetConeId::from_hex(val.req_str("target_cone_id")?)
                .map_err(|e| format!("invalid target_cone_id: {e}"))?,
            bin_digest: Digest::from_hex(val.req_str("bin_digest")?)
                .map_err(|e| format!("invalid bin_digest: {e}"))?,
            cost_bound: CostBound::parse(val.req_str("cost_bound_csv")?)
                .map_err(|e| format!("invalid cost_bound_csv: {e}"))?,
            lift_challenge_export_digest: Digest::from_hex(
                val.req_str("lift_challenge_export_digest")?,
            )
            .map_err(|e| format!("invalid lift_challenge_export_digest: {e}"))?,
            lift_proof_export_digest: Digest::from_hex(val.req_str("lift_proof_export_digest")?)
                .map_err(|e| format!("invalid lift_proof_export_digest: {e}"))?,
            lift_solution_source_digest: Digest::from_hex(
                val.req_str("lift_solution_source_digest")?,
            )
            .map_err(|e| format!("invalid lift_solution_source_digest: {e}"))?,
        })
    }
}

/// Outcome of admitting a 6-kernel-verified prior-epoch v2 -> v3 `LiftReceipt` into `.cas/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiftAdmissionOutcome {
    pub receipt_id: Digest,
    pub lift_manifest_digest: Digest,
    pub record_digest: Digest,
}

/// Resolved & cryptographically verified lifted receipt chain from `.cas/heads/lift/<bid>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedLiftRecord {
    pub record_digest: Digest,
    pub lineage_len: usize,
    pub receipt: AdmissionReceipt,
    pub lift_manifest: LiftReceipt,
    pub source_receipt: AdmissionReceipt,
    pub bin_bytes: Vec<u8>,
    pub words: Vec<u32>,
}
