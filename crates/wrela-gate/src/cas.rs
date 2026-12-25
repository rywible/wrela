//! Unified crash-safe Content-Addressed Store (`.cas/`) with explicit verified vs unverified
//! trust separation, OS advisory exclusive locking (`File::lock()`), atomic fsync+rename writes,
//! hash-linked `InstallRecord` lineage, `RecoveryRequired` fail-closed guard, and canonical
//! blob-traced garbage collection.
//!
//! Layout under `<cas_root>`:
//! - `lock`
//! - `verified/`
//!   - `objects/<sha256>`
//!   - `receipts/<sha256>.json`
//!   - `heads/app/<behavior_id>`
//!   - `heads/archive/<behavior_id>`
//!   - `heads/checker/<bin_sha256>`
//!   - `heads/compiler`
//!   - `heads/stdlib`
//! - `unverified/`
//!   - `staging/`
//!   - `compilers/` (`<sha256>`, `<sha256>.json`, `active.json`)
//!   - `tools/`

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_spec::{BehaviorId, CostBound, CostVec, DeployId, Digest, Hasher, sha256};

use crate::comparator::{MIN_PARANOID_KERNELS, validate_stdlib_module_name};
use crate::elf::decode_program_bytes;
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::KernelId;
use crate::policy::{
    ArchiveInsertOutcome, CandidateMetrics, CompositionStyle, ControlStyle, DominanceVerdict,
    IsaProfile, MapElitesArchive, MdlReport, NicheKey, ReuseBucket, SizeBucket,
    compare_5d_cost_bound_range, compare_cost_bound_range_with_rep,
};

const HEAD_CHECKSUM_DOMAIN: &str = "wrela.cas.head.v1";

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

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
    KernelIdMismatch {
        expected: KernelId,
        actual: KernelId,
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
            Self::KernelIdMismatch {
                expected,
                actual,
                context,
            } => write!(
                f,
                "kernel_id mismatch ({context}): current TCB is {expected}, artifact bound to {actual}"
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
                "no active compiler installed (run `wrela install-compiler <path>` or pass `--compiler`)",
            ),
            Self::InvalidInput(msg) => write!(f, "invalid CAS input: {msg}"),
        }
    }
}

impl std::error::Error for CasError {}

/// RAII exclusive OS advisory lock guard on `<cas_root>/lock` (zero `unsafe`).
pub struct CasLockGuard {
    file: File,
}

impl Drop for CasLockGuard {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

/// Crash-safe atomic write primitive:
/// writes to `<name>.<pid>.<seq>.tmp` in the same directory, calls `file.sync_all()`,
/// atomically renames into `path`, and fsyncs the parent directory.
pub fn atomic_write(path: &Path, bytes: &[u8]) -> Result<(), CasError> {
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        Some(_) => Path::new("."),
        None => {
            return Err(CasError::Io {
                path: path.to_path_buf(),
                message: "target path has no parent directory".to_string(),
            });
        }
    };
    fs::create_dir_all(parent).map_err(|e| CasError::Io {
        path: parent.to_path_buf(),
        message: e.to_string(),
    })?;

    let file_name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "blob".to_string());
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = parent.join(format!("{file_name}.{}.{seq}.tmp", std::process::id()));

    let write_res = (|| -> Result<(), CasError> {
        let mut f = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&tmp_path)
            .map_err(|e| CasError::Io {
                path: tmp_path.clone(),
                message: e.to_string(),
            })?;
        f.write_all(bytes).map_err(|e| CasError::Io {
            path: tmp_path.clone(),
            message: e.to_string(),
        })?;
        f.sync_all().map_err(|e| CasError::Io {
            path: tmp_path.clone(),
            message: e.to_string(),
        })?;
        Ok(())
    })();

    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }

    if let Err(e) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(CasError::Io {
            path: path.to_path_buf(),
            message: format!("atomic rename failed: {e}"),
        });
    }

    sync_dir(parent)?;
    Ok(())
}

fn sync_dir(dir: &Path) -> Result<(), CasError> {
    let d = File::open(dir).map_err(|e| CasError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })?;
    d.sync_all().map_err(|e| CasError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })?;
    Ok(())
}

/// Verified head slot discriminator matching `.cas/verified/heads/*`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeadSlot {
    App(BehaviorId),
    Archive(BehaviorId),
    Checker(Digest),
    Compiler,
    Stdlib,
}

impl HeadSlot {
    pub fn kind(&self) -> InstallKind {
        match self {
            Self::App(_) => InstallKind::App,
            Self::Archive(_) => InstallKind::Archive,
            Self::Checker(_) => InstallKind::Checker,
            Self::Compiler => InstallKind::Compiler,
            Self::Stdlib => InstallKind::Stdlib,
        }
    }

    pub fn canonical_slot_key(&self) -> String {
        match self {
            Self::App(bid) => format!("app/{bid}"),
            Self::Archive(bid) => format!("archive/{bid}"),
            Self::Checker(bin) => format!("checker/{bin}"),
            Self::Compiler => "compiler".to_string(),
            Self::Stdlib => "stdlib".to_string(),
        }
    }

    pub fn rel_path(&self) -> PathBuf {
        match self {
            Self::App(bid) => PathBuf::from("app").join(bid.to_hex()),
            Self::Archive(bid) => PathBuf::from("archive").join(bid.to_hex()),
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

/// Kind of immutable `InstallRecord` stored in `.cas/verified/objects/<sha256>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstallKind {
    App,
    Archive,
    Checker,
    Compiler,
    Stdlib,
}

impl InstallKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::App => "app_head",
            Self::Archive => "archive_head",
            Self::Checker => "checker_head",
            Self::Compiler => "compiler_head",
            Self::Stdlib => "stdlib_head",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "app_head" => Ok(Self::App),
            "archive_head" => Ok(Self::Archive),
            "checker_head" => Ok(Self::Checker),
            "compiler_head" => Ok(Self::Compiler),
            "stdlib_head" => Ok(Self::Stdlib),
            other => Err(format!("unknown InstallKind '{other}'")),
        }
    }
}

/// Immutable hash-linked lineage record stored in `.cas/verified/objects/<record_digest>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallRecord {
    pub schema_version: u64,
    pub kind: InstallKind,
    pub slot: String,
    pub target_digest: Digest,
    pub prev_record_digest: Option<Digest>,
    pub kernel_id: KernelId,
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
            ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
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
        let kernel_id = KernelId::from_hex(val.req_str("kernel_id")?)
            .map_err(|e| format!("invalid kernel_id: {e}"))?;
        let reason = val.req_str("reason")?.to_string();
        Ok(Self {
            schema_version,
            kind,
            slot,
            target_digest,
            prev_record_digest,
            kernel_id,
            reason,
        })
    }
}

/// Checksummed head file format stored at `.cas/verified/heads/<slot>`.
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
    CheckerAdmission,
    CompilerAdmission,
    StdlibAdmission,
}

impl ReceiptKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AppAdmission => "app_admission",
            Self::CheckerAdmission => "checker_admission",
            Self::CompilerAdmission => "compiler_admission",
            Self::StdlibAdmission => "stdlib_admission",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "app_admission" => Ok(Self::AppAdmission),
            "checker_admission" => Ok(Self::CheckerAdmission),
            "compiler_admission" => Ok(Self::CompilerAdmission),
            "stdlib_admission" => Ok(Self::StdlibAdmission),
            other => Err(format!("unknown receipt kind '{other}'")),
        }
    }
}

/// Deterministic canonical body of a verified admission receipt.
/// Its canonical JSON SHA-256 IS the immutable `receipt_id`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptBody {
    pub schema_version: u64,
    pub kind: ReceiptKind,
    pub behavior_id: Option<BehaviorId>,
    pub deploy_id: Option<DeployId>,
    pub kernel_id: KernelId,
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

    pub fn to_json(&self) -> JsonValue {
        let opt_dig = |d: Option<Digest>| match d {
            Some(v) => JsonValue::Str(v.to_hex()),
            None => JsonValue::Null,
        };
        let mut names = self.kernel_names.clone();
        names.sort();
        JsonValue::object(vec![
            ("record_type", JsonValue::from("receipt_body")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("kind", JsonValue::from(self.kind.as_str())),
            (
                "behavior_id",
                opt_dig(self.behavior_id.map(|b| b.digest())),
            ),
            ("deploy_id", opt_dig(self.deploy_id.map(|d| d.digest()))),
            ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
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
        let kernel_id = KernelId::from_hex(val.req_str("kernel_id")?)
            .map_err(|e| format!("invalid kernel_id: {e}"))?;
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
        Ok(Self {
            schema_version,
            kind,
            behavior_id,
            deploy_id,
            kernel_id,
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
        })
    }

    pub fn referenced_object_digests(&self) -> Vec<Digest> {
        let mut out = vec![self.bin_digest];
        if let Some(d) = self.spec_digest {
            out.push(d);
        }
        if let Some(d) = self.challenge_export_digest {
            out.push(d);
        }
        if let Some(d) = self.proof_export_digest {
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

    pub fn to_candidate_metrics(&self, receipt_id: Digest) -> CandidateMetrics {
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

/// Complete immutable admission receipt stored at `.cas/verified/receipts/<receipt_id>.json`.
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
/// `.cas/verified/objects/<manifest_digest>` (modules stored in strict topological order:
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

/// One resolved, SHA-256 verified stdlib module from `.cas/verified/objects/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStdlibModule {
    pub entry: StdlibModuleEntry,
    pub source_bytes: Vec<u8>,
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
}

/// Resolved verified stdlib DAG record with its head `InstallRecord.kernel_id` and receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStdlibRecord {
    pub record_digest: Digest,
    pub receipt_id: Digest,
    pub kernel_id: KernelId,
    pub manifest: StdlibManifest,
    pub modules: Vec<VerifiedStdlibModule>,
}

/// Optional Stage-2 formally proved compiler manifest stored in `.cas/verified/objects/<digest>`.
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

/// Stage-1 untrusted compiler metadata stored strictly under `.cas/unverified/compilers/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnverifiedCompilerRecord {
    pub name: String,
    pub sha256: Digest,
    pub source_path: String,
    pub size_bytes: u64,
    pub installed_unix_secs: u64,
}

impl UnverifiedCompilerRecord {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("name", JsonValue::from(self.name.as_str())),
            ("sha256", JsonValue::Str(self.sha256.to_hex())),
            ("source_path", JsonValue::from(self.source_path.as_str())),
            ("size_bytes", JsonValue::Uint(self.size_bytes)),
            (
                "installed_unix_secs",
                JsonValue::Uint(self.installed_unix_secs),
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        Ok(Self {
            name: val.req_str("name")?.to_string(),
            sha256: Digest::from_hex(val.req_str("sha256")?)
                .map_err(|e| format!("invalid compiler sha256: {e}"))?,
            source_path: val.req_str("source_path")?.to_string(),
            size_bytes: val.req_u64("size_bytes")?,
            installed_unix_secs: val.req_u64("installed_unix_secs")?,
        })
    }
}

/// Active compiler dispatch target resolved by `wrela compile`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActiveCompiler {
    VerifiedStage2 {
        record_digest: Digest,
        manifest: VerifiedCompilerManifest,
        binary_bytes: Vec<u8>,
    },
    UnverifiedStage1 {
        record: UnverifiedCompilerRecord,
        binary_path: PathBuf,
    },
}

/// Outcome of admitting a verified RV64IM application into `.cas/verified/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppAdmissionOutcome {
    pub receipt_id: Digest,
    pub archive_outcome: ArchiveInsertOutcome,
    pub archive_record_digest: Digest,
    pub promoted_head_record: Option<Digest>,
    pub was_genesis: bool,
}

/// Verified executable resolved strictly from `.cas/verified/` for `wrela run`.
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
    pub pruned_unverified_files: usize,
    pub pruned_unverified_bytes: u64,
}

/// Unified crash-safe Content-Addressed Store enforcing explicit `.cas/verified/` vs
/// `.cas/unverified/` isolation.
#[derive(Debug, Clone)]
pub struct CasStore {
    root: PathBuf,
}

impl CasStore {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn lock_path(&self) -> PathBuf {
        self.root.join("lock")
    }

    // --- Verified tree paths (Gatekeeper-only writes) ---
    pub fn verified_dir(&self) -> PathBuf {
        self.root.join("verified")
    }

    pub fn verified_objects_dir(&self) -> PathBuf {
        self.verified_dir().join("objects")
    }

    pub fn verified_receipts_dir(&self) -> PathBuf {
        self.verified_dir().join("receipts")
    }

    pub fn verified_heads_dir(&self) -> PathBuf {
        self.verified_dir().join("heads")
    }

    pub fn head_path(&self, slot: &HeadSlot) -> PathBuf {
        self.verified_heads_dir().join(slot.rel_path())
    }

    pub fn object_path(&self, digest: Digest) -> PathBuf {
        self.verified_objects_dir().join(digest.to_hex())
    }

    pub fn receipt_path(&self, receipt_id: Digest) -> PathBuf {
        self.verified_receipts_dir()
            .join(format!("{}.json", receipt_id.to_hex()))
    }

    // --- Unverified tree paths (Agent workspace, zero soundness trust) ---
    pub fn unverified_dir(&self) -> PathBuf {
        self.root.join("unverified")
    }

    pub fn unverified_staging_dir(&self) -> PathBuf {
        self.unverified_dir().join("staging")
    }

    pub fn unverified_compilers_dir(&self) -> PathBuf {
        self.unverified_dir().join("compilers")
    }

    pub fn unverified_tools_dir(&self) -> PathBuf {
        self.unverified_dir().join("tools")
    }

    /// Ensures the `.cas/verified/` directory tree exists (used only for verified gatekeeper writes).
    pub fn ensure_verified_layout(&self) -> Result<(), CasError> {
        for dir in [
            self.verified_objects_dir(),
            self.verified_receipts_dir(),
            self.verified_heads_dir().join("app"),
            self.verified_heads_dir().join("archive"),
            self.verified_heads_dir().join("checker"),
        ] {
            fs::create_dir_all(&dir).map_err(|e| CasError::Io {
                path: dir,
                message: e.to_string(),
            })?;
        }
        Ok(())
    }

    /// Ensures the `.cas/unverified/` workspace directory tree exists (never touches `.cas/verified/`).
    pub fn ensure_unverified_layout(&self) -> Result<(), CasError> {
        for dir in [
            self.unverified_staging_dir(),
            self.unverified_compilers_dir(),
            self.unverified_tools_dir(),
        ] {
            fs::create_dir_all(&dir).map_err(|e| CasError::Io {
                path: dir,
                message: e.to_string(),
            })?;
        }
        Ok(())
    }

    /// Acquires an OS advisory exclusive lock on `<cas_root>/lock` via `File::lock()`.
    pub fn lock_exclusive(&self) -> Result<CasLockGuard, CasError> {
        fs::create_dir_all(&self.root).map_err(|e| CasError::Io {
            path: self.root.clone(),
            message: e.to_string(),
        })?;
        let lp = self.lock_path();
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lp)
            .map_err(|e| CasError::Io {
                path: lp.clone(),
                message: e.to_string(),
            })?;
        file.lock().map_err(|e| CasError::Io {
            path: lp,
            message: format!("failed to acquire exclusive CAS lock: {e}"),
        })?;
        Ok(CasLockGuard { file })
    }

    // -----------------------------------------------------------------------
    // Verified object store (`.cas/verified/objects/<sha256>`)
    // -----------------------------------------------------------------------

    /// Atomically writes a verified content-addressed object into `.cas/verified/objects/<sha256>`.
    pub fn put_verified_object(&self, bytes: &[u8]) -> Result<Digest, CasError> {
        let digest = sha256(bytes);
        let path = self.object_path(digest);
        if path.exists() {
            // Verify existing object on disk is intact (defense in depth).
            let existing = fs::read(&path).map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            let actual = sha256(&existing);
            if actual != digest {
                return Err(CasError::CorruptObject {
                    expected: digest,
                    actual,
                    path,
                });
            }
            return Ok(digest);
        }
        atomic_write(&path, bytes)?;
        Ok(digest)
    }

    /// Reads an object from `.cas/verified/objects/<sha256>`, failing closed if tampered.
    pub fn get_verified_object(&self, digest: Digest) -> Result<Vec<u8>, CasError> {
        let path = self.object_path(digest);
        if !path.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified object {digest}"),
            });
        }
        let bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let actual = sha256(&bytes);
        if actual != digest {
            return Err(CasError::CorruptObject {
                expected: digest,
                actual,
                path,
            });
        }
        Ok(bytes)
    }

    /// Reads and parses a verified JSON object from `.cas/verified/objects/<digest>`.
    pub fn get_verified_json_object(&self, digest: Digest) -> Result<JsonValue, CasError> {
        let bytes = self.get_verified_object(digest)?;
        let text = std::str::from_utf8(&bytes).map_err(|e| CasError::CorruptRecord {
            digest,
            reason: format!("non-UTF-8 JSON object: {e}"),
        })?;
        parse_json(text).map_err(|e| CasError::CorruptRecord {
            digest,
            reason: format!("malformed JSON object: {e}"),
        })
    }

    // -----------------------------------------------------------------------
    // Verified receipts (`.cas/verified/receipts/<sha256>.json`)
    // -----------------------------------------------------------------------

    /// Persists an immutable admission receipt in `.cas/verified/receipts/<id>.json` AND stores
    /// its canonical body bytes in `.cas/verified/objects/<id>` so lineage tracing is self-contained.
    pub fn put_verified_receipt(&self, receipt: &AdmissionReceipt) -> Result<Digest, CasError> {
        let canonical_bytes = receipt.body.canonical_json_bytes();
        let computed = sha256(&canonical_bytes);
        if computed != receipt.receipt_id {
            return Err(CasError::InvalidInput(format!(
                "receipt_id {} does not match canonical body SHA-256 {computed}",
                receipt.receipt_id
            )));
        }
        self.put_verified_object(&canonical_bytes)?;
        let path = self.receipt_path(computed);
        if !path.exists() {
            let pretty = receipt.to_json().to_pretty_string();
            atomic_write(&path, pretty.as_bytes())?;
        } else {
            // Verify integrity of existing receipt on disk.
            let _ = self.get_verified_receipt(computed)?;
        }
        Ok(computed)
    }

    /// Reads and cryptographically verifies an admission receipt from `.cas/verified/receipts/`.
    pub fn get_verified_receipt(&self, receipt_id: Digest) -> Result<AdmissionReceipt, CasError> {
        let path = self.receipt_path(receipt_id);
        if !path.is_file() {
            return Err(CasError::NotFound {
                what: format!("verified receipt {receipt_id}"),
            });
        }
        let bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        AdmissionReceipt::parse_and_verify(receipt_id, &bytes, &path)
    }

    /// Lists and verifies all admission receipts in `.cas/verified/receipts/`.
    pub fn list_verified_receipts(&self) -> Result<Vec<AdmissionReceipt>, CasError> {
        let dir = self.verified_receipts_dir();
        if !dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut filenames = Vec::new();
        for entry_res in fs::read_dir(&dir).map_err(|e| CasError::Io {
            path: dir.clone(),
            message: e.to_string(),
        })? {
            let entry = entry_res.map_err(|e| CasError::Io {
                path: dir.clone(),
                message: e.to_string(),
            })?;
            let path = entry.path();
            if !path.is_file() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".tmp") {
                continue;
            }
            filenames.push((name, path));
        }
        filenames.sort_by(|a, b| a.0.cmp(&b.0));

        let mut receipts = Vec::with_capacity(filenames.len());
        for (name, path) in filenames {
            let hex = name
                .strip_suffix(".json")
                .ok_or_else(|| CasError::CorruptReceipt {
                    path: path.clone(),
                    reason: format!("unexpected non-.json file '{name}' in verified/receipts"),
                })?;
            let id = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt {
                path: path.clone(),
                reason: format!("invalid receipt filename digest: {e}"),
            })?;
            let bytes = fs::read(&path).map_err(|e| CasError::Io {
                path: path.clone(),
                message: e.to_string(),
            })?;
            receipts.push(AdmissionReceipt::parse_and_verify(id, &bytes, &path)?);
        }
        Ok(receipts)
    }

    // -----------------------------------------------------------------------
    // Checksummed verified heads & InstallRecord hash chains
    // -----------------------------------------------------------------------

    /// Reads and verifies a checksummed head under `.cas/verified/heads/<slot>`.
    pub fn read_head(&self, slot: &HeadSlot) -> Result<Option<ChecksummedHead>, CasError> {
        let path = self.head_path(slot);
        if !path.is_file() {
            return Ok(None);
        }
        let bytes = fs::read(&path).map_err(|e| CasError::Io {
            path: path.clone(),
            message: e.to_string(),
        })?;
        let head = ChecksummedHead::parse_and_verify(&slot.canonical_slot_key(), &bytes, &path)?;
        Ok(Some(head))
    }

    /// Writes a new `InstallRecord` into `.cas/verified/objects/` and atomically updates the
    /// checksummed head file `.cas/verified/heads/<slot>`. Caller MUST hold `lock_exclusive()`.
    fn write_install_head_locked(
        &self,
        slot: &HeadSlot,
        target_digest: Digest,
        prev_record_digest: Option<Digest>,
        kernel_id: KernelId,
        reason: impl Into<String>,
    ) -> Result<Digest, CasError> {
        self.ensure_verified_layout()?;
        let record = InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest,
            prev_record_digest,
            kernel_id,
            reason: reason.into(),
        };
        let rec_bytes = record.to_json().to_canonical_string().into_bytes();
        let rec_digest = self.put_verified_object(&rec_bytes)?;
        let head = ChecksummedHead::new(&slot.canonical_slot_key(), rec_digest);
        let head_bytes = head.to_json().to_pretty_string().into_bytes();
        atomic_write(&self.head_path(slot), &head_bytes)?;
        Ok(rec_digest)
    }

    /// Reads and cryptographically verifies the entire hash-linked `InstallRecord` chain
    /// starting at `head_record_digest` down to genesis (`prev_record_digest == None`).
    pub fn verify_install_chain(
        &self,
        slot: &HeadSlot,
        head_record_digest: Digest,
    ) -> Result<Vec<(Digest, InstallRecord)>, CasError> {
        let expected_slot = slot.canonical_slot_key();
        let expected_kind = slot.kind();
        let mut chain = Vec::new();
        let mut visited = BTreeSet::new();
        let mut cur = Some(head_record_digest);

        while let Some(digest) = cur {
            if !visited.insert(digest) {
                return Err(CasError::CorruptRecord {
                    digest,
                    reason: "cycle detected in InstallRecord prev_record_digest chain".to_string(),
                });
            }
            let val = self.get_verified_json_object(digest)?;
            let rec = InstallRecord::from_json(&val).map_err(|reason| CasError::CorruptRecord {
                digest,
                reason,
            })?;
            if rec.slot != expected_slot {
                return Err(CasError::CorruptRecord {
                    digest,
                    reason: format!(
                        "InstallRecord slot mismatch: expected '{expected_slot}', found '{}'",
                        rec.slot
                    ),
                });
            }
            if rec.kind != expected_kind {
                return Err(CasError::CorruptRecord {
                    digest,
                    reason: format!(
                        "InstallRecord kind mismatch: expected '{}', found '{}'",
                        expected_kind.as_str(),
                        rec.kind.as_str()
                    ),
                });
            }
            cur = rec.prev_record_digest;
            chain.push((digest, rec));
        }
        Ok(chain)
    }

    /// Reads the active `MapElitesArchive` snapshot from `.cas/verified/heads/archive/<behavior_id>`.
    pub fn read_archive(
        &self,
        behavior_id: BehaviorId,
    ) -> Result<Option<(Digest, MapElitesArchive)>, CasError> {
        let slot = HeadSlot::Archive(behavior_id);
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let target = chain[0].1.target_digest;
        let val = self.get_verified_json_object(target)?;
        let archive = MapElitesArchive::from_json(&val).map_err(|reason| CasError::CorruptRecord {
            digest: target,
            reason,
        })?;
        Ok(Some((head.record_digest, archive)))
    }

    // -----------------------------------------------------------------------
    // RecoveryRequired fail-closed guard
    // -----------------------------------------------------------------------

    /// Verifies that no verified receipt or authoritative head is missing its companion head.
    ///
    /// Fails closed with `CasError::RecoveryRequired` if:
    /// - any `AppAdmission` receipt's `behavior_id` lacks `.cas/verified/heads/app/<behavior_id>`
    ///   OR `.cas/verified/heads/archive/<behavior_id>`, OR
    /// - any existing `.cas/verified/heads/app/<behavior_id>` lacks `.cas/verified/heads/archive/<behavior_id>`, OR
    /// - any `CheckerAdmission` receipt's `bin_digest` lacks `.cas/verified/heads/checker/<bin_digest>`, OR
    /// - any `StdlibAdmission` receipt exists while `.cas/verified/heads/stdlib` is missing.
    pub fn check_recovery_invariant(&self) -> Result<(), CasError> {
        let receipts = self.list_verified_receipts()?;
        let mut missing_apps: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_archives: BTreeMap<BehaviorId, Vec<Digest>> = BTreeMap::new();
        let mut missing_checkers: Vec<Digest> = Vec::new();
        let mut missing_compilers: Vec<Digest> = Vec::new();
        let mut missing_stdlibs: Vec<Digest> = Vec::new();

        for r in &receipts {
            match r.body.kind {
                ReceiptKind::AppAdmission => {
                    let bid = r.body.behavior_id.ok_or_else(|| CasError::CorruptReceipt {
                        path: self.receipt_path(r.receipt_id),
                        reason: "AppAdmission receipt missing behavior_id".to_string(),
                    })?;
                    if !self.head_path(&HeadSlot::App(bid)).is_file() {
                        missing_apps.entry(bid).or_default().push(r.receipt_id);
                    }
                    if !self.head_path(&HeadSlot::Archive(bid)).is_file() {
                        missing_archives.entry(bid).or_default().push(r.receipt_id);
                    }
                }
                ReceiptKind::CheckerAdmission => {
                    if !self
                        .head_path(&HeadSlot::Checker(r.body.bin_digest))
                        .is_file()
                    {
                        missing_checkers.push(r.receipt_id);
                    }
                }
                ReceiptKind::CompilerAdmission => {
                    if !self.head_path(&HeadSlot::Compiler).is_file() {
                        missing_compilers.push(r.receipt_id);
                    }
                }
                ReceiptKind::StdlibAdmission => {
                    if !self.head_path(&HeadSlot::Stdlib).is_file() {
                        missing_stdlibs.push(r.receipt_id);
                    }
                }
            }
        }

        // Also guard every existing `heads/app/<bid>` head against missing `heads/archive/<bid>`.
        let heads = self.list_verified_heads()?;
        for (slot, _) in &heads {
            if let HeadSlot::App(bid) = slot
                && !self.head_path(&HeadSlot::Archive(*bid)).is_file()
            {
                missing_archives.entry(*bid).or_default();
            }
        }

        if let Some((bid, orphans)) = missing_apps.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified receipts exist in .cas/verified/receipts/ without an authoritative head in .cas/verified/heads/app/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if let Some((bid, orphans)) = missing_archives.into_iter().next() {
            return Err(CasError::RecoveryRequired {
                reason: "verified app head or receipts exist without an authoritative archive head in .cas/verified/heads/archive/".to_string(),
                behavior_id: Some(bid),
                orphan_receipts: orphans,
            });
        }
        if !missing_checkers.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified checker receipts exist without an authoritative head in .cas/verified/heads/checker/".to_string(),
                behavior_id: None,
                orphan_receipts: missing_checkers,
            });
        }
        if !missing_compilers.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified compiler receipts exist without an authoritative head in .cas/verified/heads/compiler".to_string(),
                behavior_id: None,
                orphan_receipts: missing_compilers,
            });
        }
        if !missing_stdlibs.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "verified stdlib receipts exist without an authoritative head in .cas/verified/heads/stdlib".to_string(),
                behavior_id: None,
                orphan_receipts: missing_stdlibs,
            });
        }
        Ok(())
    }

    fn check_app_head_not_orphaned(&self, behavior_id: BehaviorId) -> Result<(), CasError> {
        let app_exists = self.head_path(&HeadSlot::App(behavior_id)).is_file();
        let arch_exists = self.head_path(&HeadSlot::Archive(behavior_id)).is_file();
        if app_exists && arch_exists {
            return Ok(());
        }
        if app_exists && !arch_exists {
            let orphans: Vec<Digest> = self
                .list_verified_receipts()?
                .into_iter()
                .filter(|r| {
                    r.body.kind == ReceiptKind::AppAdmission
                        && r.body.behavior_id == Some(behavior_id)
                })
                .map(|r| r.receipt_id)
                .collect();
            return Err(CasError::RecoveryRequired {
                reason: "archive head file .cas/verified/heads/archive/<behavior_id> is missing while app head exists; refusing to silently reset archive".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        let receipts = self.list_verified_receipts()?;
        let orphans: Vec<Digest> = receipts
            .into_iter()
            .filter(|r| {
                r.body.kind == ReceiptKind::AppAdmission && r.body.behavior_id == Some(behavior_id)
            })
            .map(|r| r.receipt_id)
            .collect();
        if !orphans.is_empty() {
            return Err(CasError::RecoveryRequired {
                reason: "head file .cas/verified/heads/app/<behavior_id> is missing while prior verified receipts exist; refusing to silently reset to genesis".to_string(),
                behavior_id: Some(behavior_id),
                orphan_receipts: orphans,
            });
        }
        Ok(())
    }

    fn verify_receipt_kernel_quorum(&self, receipt: &AdmissionReceipt) -> Result<(), CasError> {
        if !receipt.body.sandboxed {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "receipt {} was not verified inside sandbox (sandboxed=false)",
                    receipt.receipt_id
                ),
            });
        }
        if receipt.body.kernels_total < MIN_PARANOID_KERNELS as u64
            || receipt.body.kernels_ok != receipt.body.kernels_total
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "receipt {} fails paranoid kernel quorum ({}/{}, required >= {MIN_PARANOID_KERNELS})",
                    receipt.receipt_id, receipt.body.kernels_ok, receipt.body.kernels_total
                ),
            });
        }
        Ok(())
    }

    /// Verifies receipt sandboxing, paranoid kernel quorum, and transitive `checker_mode` trust:
    /// - `"root"` passes directly after sandbox + quorum checks.
    /// - `"k1:<hex>"` is permitted ONLY for `AppAdmission` and MUST transitively resolve
    ///   `.cas/verified/heads/checker/<hex>` with matching `kernel_id`, `sandboxed == true`,
    ///   `checker_mode == "root"`, and 6/6 root kernels.
    fn verify_receipt_checker_trust(
        &self,
        receipt: &AdmissionReceipt,
        expected_kernel_id: Option<KernelId>,
    ) -> Result<(), CasError> {
        self.verify_receipt_kernel_quorum(receipt)?;
        match receipt.body.checker_mode.as_str() {
            "root" => Ok(()),
            s if s.starts_with("k1:") => {
                if receipt.body.kind != ReceiptKind::AppAdmission {
                    return Err(CasError::CorruptReceipt {
                        path: self.receipt_path(receipt.receipt_id),
                        reason: format!(
                            "checker_mode '{s}' is only valid for AppAdmission receipts"
                        ),
                    });
                }
                let hex = &s[3..];
                let k1_digest = Digest::from_hex(hex).map_err(|e| CasError::CorruptReceipt {
                    path: self.receipt_path(receipt.receipt_id),
                    reason: format!("invalid k1 checker digest in checker_mode '{s}': {e}"),
                })?;
                let kid = expected_kernel_id.unwrap_or(receipt.body.kernel_id);
                let k1_rcpt = self.verify_checker_head(k1_digest, kid)?;
                if k1_rcpt.body.checker_mode != "root" {
                    return Err(CasError::CorruptReceipt {
                        path: self.receipt_path(k1_rcpt.receipt_id),
                        reason: format!(
                            "K1 checker receipt {} must be rooted in 'root', found '{}'",
                            k1_rcpt.receipt_id, k1_rcpt.body.checker_mode
                        ),
                    });
                }
                Ok(())
            }
            other => Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!("unrecognized checker_mode '{other}'"),
            }),
        }
    }

    /// Explicitly recovers a missing or corrupt verified app (and/or archive) head from an
    /// existing verified receipt.
    ///
    /// Refuses to overwrite an existing healthy `(app, archive)` head pair unless
    /// `force_rollback` is explicitly `true`.
    pub fn recover_app_head(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        kernel_id: KernelId,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::AppAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} is not an AppAdmission for behavior {behavior_id}"
            )));
        }
        if receipt.body.kernel_id != kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("recover_app_head {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(kernel_id))?;
        // Verify all referenced blobs exist and pass SHA-256 verification.
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        // Ensure canonical receipt body exists in verified/objects/<receipt_id> and matches verbatim.
        let _ = self.put_verified_receipt(&receipt)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }

        let app_slot = HeadSlot::App(behavior_id);
        let archive_healthy = matches!(self.read_archive(behavior_id), Ok(Some(_)));
        let (skip_app_rewrite, prev) = match self.read_head(&app_slot) {
            Ok(Some(existing_head)) => {
                match self.verify_install_chain(&app_slot, existing_head.record_digest) {
                    Ok(chain) => {
                        if archive_healthy && !force_rollback {
                            return Err(CasError::InvalidInput(format!(
                                "verified app head {} is healthy (record {}); refusing to overwrite without --force-rollback",
                                app_slot.canonical_slot_key(),
                                existing_head.record_digest
                            )));
                        }
                        if !archive_healthy && !force_rollback {
                            let head_receipt_id = chain[0].1.target_digest;
                            if head_receipt_id != receipt_id {
                                return Err(CasError::InvalidInput(format!(
                                    "verified app head {} is healthy and points to receipt {}, refusing to roll back to {} while recovering missing archive without --force-rollback",
                                    app_slot.canonical_slot_key(),
                                    head_receipt_id,
                                    receipt_id
                                )));
                            }
                            (true, Some(existing_head.record_digest))
                        } else {
                            (false, Some(existing_head.record_digest))
                        }
                    }
                    Err(_) => {
                        // Existing head chain is corrupt; allow recovery from verified receipt.
                        (false, None)
                    }
                }
            }
            Ok(None) | Err(_) => (false, None),
        };

        let reason_str = reason.into();
        let app_rec = if skip_app_rewrite {
            prev.expect("skip_app_rewrite requires existing healthy app head")
        } else {
            self.write_install_head_locked(
                &app_slot,
                receipt_id,
                prev,
                kernel_id,
                reason_str.clone(),
            )?
        };
        // Also ensure archive head includes this receipt.
        let (prev_arch, mut archive) = match self.read_archive(behavior_id) {
            Ok(Some((d, a))) => (Some(d), a),
            _ => (None, MapElitesArchive::new()),
        };
        archive.record(
            receipt.body.niche,
            receipt.body.to_candidate_metrics(receipt_id),
        );
        let arch_bytes = archive.to_json().to_canonical_string().into_bytes();
        let arch_blob = self.put_verified_object(&arch_bytes)?;
        let arch_rec = self.write_install_head_locked(
            &HeadSlot::Archive(behavior_id),
            arch_blob,
            prev_arch,
            kernel_id,
            if skip_app_rewrite {
                reason_str
            } else {
                "recover archive head".to_string()
            },
        )?;
        Ok(if skip_app_rewrite { arch_rec } else { app_rec })
    }

    /// Explicitly recovers a missing or corrupt `.cas/verified/heads/stdlib` head from an
    /// existing verified `StdlibAdmission` receipt.
    pub fn recover_stdlib_head(
        &self,
        receipt_id: Digest,
        kernel_id: KernelId,
        reason: impl Into<String>,
        force_rollback: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::StdlibAdmission {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} is not a StdlibAdmission receipt"
            )));
        }
        if receipt.body.kernel_id != kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("recover_stdlib_head {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(kernel_id))?;

        let man_digest = receipt.body.stdlib_digest.ok_or_else(|| CasError::CorruptReceipt {
            path: self.receipt_path(receipt_id),
            reason: "StdlibAdmission receipt missing stdlib_digest (manifest digest)".to_string(),
        })?;
        let val = self.get_verified_json_object(man_digest)?;
        let manifest = StdlibManifest::from_json(&val).map_err(|reason| CasError::CorruptRecord {
            digest: man_digest,
            reason,
        })?;
        for m in &manifest.modules {
            validate_stdlib_module_name(&m.module_name)
                .map_err(|e| CasError::InvalidInput(e.to_string()))?;
            for blob_digest in m.blob_digests() {
                let _ = self.get_verified_object(blob_digest)?;
            }
        }
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let _ = self.put_verified_receipt(&receipt)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }

        let slot = HeadSlot::Stdlib;
        let prev = match self.read_head(&slot) {
            Ok(Some(existing_head)) => {
                if self
                    .verify_install_chain(&slot, existing_head.record_digest)
                    .is_ok()
                {
                    if !force_rollback {
                        return Err(CasError::InvalidInput(format!(
                            "verified stdlib head is healthy (record {}); refusing to overwrite without --force-rollback",
                            existing_head.record_digest
                        )));
                    }
                    Some(existing_head.record_digest)
                } else {
                    None
                }
            }
            Ok(None) | Err(_) => None,
        };

        self.write_install_head_locked(&slot, receipt_id, prev, kernel_id, reason)
    }

    // -----------------------------------------------------------------------
    // Verified admissions & promotion (`.cas/verified/`)
    // -----------------------------------------------------------------------

    /// Admits a verified RV64IM application receipt and its raw verified object blobs into
    /// `.cas/verified/` atomically under `lock_exclusive()`.
    ///
    /// - Checks `RecoveryRequired` fail-closed guard if `heads/app/<behavior_id>` is missing.
    /// - When `promote` is true on a non-genesis head, verifies monotone dominance (or
    ///   `kernel_id` epoch upgrade) BEFORE writing objects, receipts, or archive state.
    /// - Writes all provided `blobs` under the exclusive lock so concurrent `gc` can never
    ///   race with object admission.
    /// - Persists the receipt and updates `.cas/verified/heads/archive/<behavior_id>` (MAP-Elites + Pareto).
    /// - On genesis (0 prior receipts for `<behavior_id>`), establishes the initial verified head
    ///   at `.cas/verified/heads/app/<behavior_id>`.
    pub fn admit_verified_app(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
        promote: bool,
        strict_5d: bool,
    ) -> Result<AppAdmissionOutcome, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;

        let behavior_id = receipt.body.behavior_id.ok_or_else(|| {
            CasError::InvalidInput("AppAdmission receipt must have behavior_id".to_string())
        })?;
        if receipt.body.kind != ReceiptKind::AppAdmission {
            return Err(CasError::InvalidInput(
                "expected AppAdmission receipt".to_string(),
            ));
        }
        self.verify_receipt_checker_trust(receipt, None)?;

        // Fail closed if head was deleted while prior verified receipts exist!
        self.check_app_head_not_orphaned(behavior_id)?;

        // If promoting onto an existing head, validate promotion eligibility BEFORE writing
        // any objects, receipts, or archive updates (atomic reject on failed promotion).
        let app_slot = HeadSlot::App(behavior_id);
        let existing_head = self.read_head(&app_slot)?;
        if let Some(ref cur_head) = existing_head
            && promote
        {
            let _ = self.check_promotion_eligible_locked(
                behavior_id,
                cur_head,
                receipt,
                strict_5d,
            )?;
        }

        // Write all verified blobs under the exclusive lock (eliminates GC lock race).
        for blob in blobs {
            let _ = self.put_verified_object(blob)?;
        }

        // Verify referenced blobs exist and pass SHA-256 verification before admitting receipt.
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }

        let receipt_id = self.put_verified_receipt(receipt)?;

        // Update MAP-Elites + 5-axis Pareto archive head.
        let arch_slot = HeadSlot::Archive(behavior_id);
        let (prev_arch, mut archive) = match self.read_archive(behavior_id)? {
            Some((d, a)) => (Some(d), a),
            None => (None, MapElitesArchive::new()),
        };
        let archive_outcome = archive.record(
            receipt.body.niche,
            receipt.body.to_candidate_metrics(receipt_id),
        );
        let arch_bytes = archive.to_json().to_canonical_string().into_bytes();
        let arch_blob = self.put_verified_object(&arch_bytes)?;
        let archive_record_digest = self.write_install_head_locked(
            &arch_slot,
            arch_blob,
            prev_arch,
            receipt.body.kernel_id,
            format!("archive admission {receipt_id} ({archive_outcome:?})"),
        )?;

        // Update app head if genesis OR explicitly promoted via monotone dominance / epoch upgrade.
        let (was_genesis, promoted_head_record) = match existing_head {
            None => {
                let rec_dig = self.write_install_head_locked(
                    &app_slot,
                    receipt_id,
                    None,
                    receipt.body.kernel_id,
                    format!("genesis verified admission {receipt_id}"),
                )?;
                (true, Some(rec_dig))
            }
            Some(cur_head) if promote => {
                let rec_dig =
                    self.promote_app_locked(behavior_id, cur_head, receipt, strict_5d)?;
                (false, Some(rec_dig))
            }
            Some(_) => (false, None),
        };

        Ok(AppAdmissionOutcome {
            receipt_id,
            archive_outcome,
            archive_record_digest,
            promoted_head_record,
            was_genesis,
        })
    }

    /// Promotes an already-admitted verified receipt to `.cas/verified/heads/app/<behavior_id>`
    /// iff it strictly dominates the current active head under monotone `CostVec` (or 5D with `strict_5d`),
    /// OR upgrades across a `kernel_id` TCB epoch boundary.
    pub fn promote_verified_app(
        &self,
        behavior_id: BehaviorId,
        receipt_id: Digest,
        expected_kernel_id: KernelId,
        strict_5d: bool,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.check_app_head_not_orphaned(behavior_id)?;

        let receipt = self.get_verified_receipt(receipt_id)?;
        if receipt.body.kind != ReceiptKind::AppAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::InvalidInput(format!(
                "receipt {receipt_id} does not belong to behavior {behavior_id}"
            )));
        }
        if receipt.body.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("promote receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(expected_kernel_id))?;
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }

        let app_slot = HeadSlot::App(behavior_id);
        let cur_head = self.read_head(&app_slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified app head for {behavior_id}"),
        })?;
        self.promote_app_locked(behavior_id, cur_head, &receipt, strict_5d)
    }

    fn check_promotion_eligible_locked(
        &self,
        behavior_id: BehaviorId,
        cur_head: &ChecksummedHead,
        candidate: &AdmissionReceipt,
        strict_5d: bool,
    ) -> Result<(Digest, bool), CasError> {
        let app_slot = HeadSlot::App(behavior_id);
        let chain = self.verify_install_chain(&app_slot, cur_head.record_digest)?;
        let old_receipt_id = chain[0].1.target_digest;
        let old_receipt = self.get_verified_receipt(old_receipt_id)?;

        // Allow promotion when upgrading across a kernel_id TCB epoch boundary so a stale
        // epoch receipt can never deadlock promotion after a TCB fix.
        if old_receipt.body.kernel_id != candidate.body.kernel_id {
            return Ok((old_receipt_id, true));
        }

        let min_n = candidate.body.min_n;
        let max_n = candidate.body.representative_n;
        let cand_max_cost = candidate.body.cost_bound.eval(max_n);
        let old_max_cost = old_receipt.body.cost_bound.eval(max_n);

        let verdict = if strict_5d {
            compare_5d_cost_bound_range(
                &candidate.body.cost_bound,
                candidate.body.code_bytes as usize,
                &old_receipt.body.cost_bound,
                old_receipt.body.code_bytes as usize,
                min_n,
                max_n,
                max_n,
            )
        } else {
            compare_cost_bound_range_with_rep(
                &candidate.body.cost_bound,
                &old_receipt.body.cost_bound,
                min_n,
                max_n,
                max_n,
            )
        };

        if verdict != DominanceVerdict::Dominates {
            return Err(CasError::PromotionRejected {
                verdict,
                reason: format!(
                    "candidate {:?} at n={max_n} (min_n={min_n}: {:?}, {}B) does not strictly dominate active head {:?} at n={max_n} (min_n={min_n}: {:?}, {}B)",
                    cand_max_cost,
                    candidate.body.cost_bound.eval(min_n),
                    candidate.body.code_bytes,
                    old_max_cost,
                    old_receipt.body.cost_bound.eval(min_n),
                    old_receipt.body.code_bytes
                ),
            });
        }

        Ok((old_receipt_id, false))
    }

    fn promote_app_locked(
        &self,
        behavior_id: BehaviorId,
        cur_head: ChecksummedHead,
        candidate: &AdmissionReceipt,
        strict_5d: bool,
    ) -> Result<Digest, CasError> {
        let app_slot = HeadSlot::App(behavior_id);
        let (old_receipt_id, is_epoch_upgrade) =
            self.check_promotion_eligible_locked(behavior_id, &cur_head, candidate, strict_5d)?;

        let reason = if is_epoch_upgrade {
            format!(
                "kernel_id epoch upgrade to {} replacing stale head {old_receipt_id}",
                candidate.body.kernel_id
            )
        } else {
            format!("monotone promotion over {old_receipt_id} (strict_5d={strict_5d})")
        };

        self.write_install_head_locked(
            &app_slot,
            candidate.receipt_id,
            Some(cur_head.record_digest),
            candidate.body.kernel_id,
            reason,
        )
    }

    /// Admits a verified Stage-2 `K1` checker (`CheckerSound`) and its verified blobs into
    /// `.cas/verified/heads/checker/<bin_digest>` atomically under `lock_exclusive()`.
    pub fn admit_verified_checker(
        &self,
        receipt: &AdmissionReceipt,
        blobs: &[&[u8]],
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        if receipt.body.kind != ReceiptKind::CheckerAdmission {
            return Err(CasError::InvalidInput(
                "expected CheckerAdmission receipt".to_string(),
            ));
        }
        self.verify_receipt_checker_trust(receipt, None)?;
        for blob in blobs {
            let _ = self.put_verified_object(blob)?;
        }
        for obj in receipt.body.referenced_object_digests() {
            let _ = self.get_verified_object(obj)?;
        }
        let receipt_id = self.put_verified_receipt(receipt)?;
        let slot = HeadSlot::Checker(receipt.body.bin_digest);
        let prev = self.read_head(&slot)?.map(|h| h.record_digest);
        self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            receipt.body.kernel_id,
            format!("verified K1 checker admission {receipt_id}"),
        )
    }

    /// Verifies that a Stage-2 `K1` checker exists in `.cas/verified/heads/checker/<bin_digest>`,
    /// passes SHA-256 + `InstallRecord` lineage + paranoid quorum checks, and matches `expected_kernel_id`.
    pub fn verify_checker_head(
        &self,
        bin_digest: Digest,
        expected_kernel_id: KernelId,
    ) -> Result<AdmissionReceipt, CasError> {
        let slot = HeadSlot::Checker(bin_digest);
        let head = self.read_head(&slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified checker {bin_digest}"),
        })?;
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        if head_rec.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: head_rec.kernel_id,
                context: format!("checker head {bin_digest}"),
            });
        }
        let receipt = self.get_verified_receipt(head_rec.target_digest)?;
        let obj_bytes = self.get_verified_object(receipt.receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::CheckerAdmission
            || receipt.body.bin_digest != bin_digest
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: "checker receipt bin_digest mismatch".to_string(),
            });
        }
        self.verify_receipt_kernel_quorum(&receipt)?;
        if receipt.body.checker_mode != "root" {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt.receipt_id),
                reason: format!(
                    "checker receipt {} must have checker_mode 'root', found '{}'",
                    receipt.receipt_id, receipt.body.checker_mode
                ),
            });
        }
        if receipt.body.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("checker receipt {}", receipt.receipt_id),
            });
        }
        let _ = self.get_verified_object(bin_digest)?;
        Ok(receipt)
    }

    /// Installs (or appends to) a verified multi-module distilled stdlib DAG into
    /// `.cas/verified/heads/stdlib` AND persists a verified `ReceiptKind::StdlibAdmission`
    /// receipt in `.cas/verified/receipts/`.
    ///
    /// When `append == true`, verifies under `lock_exclusive()` that the active stdlib head
    /// `record_digest` still matches `expected_parent_record` (failing closed on concurrent
    /// TOCTOU modification).
    #[allow(clippy::too_many_arguments)]
    pub fn install_verified_stdlib(
        &self,
        module: StdlibModulePayload<'_>,
        spec_behavior_ids: Vec<BehaviorId>,
        mdl_report: &MdlReport,
        kernel_names: Vec<String>,
        kernel_id: KernelId,
        append: bool,
        expected_parent_record: Option<Digest>,
    ) -> Result<(Digest, Digest, StdlibManifest), CasError> {
        validate_stdlib_module_name(module.module_name)
            .map_err(|e| CasError::InvalidInput(e.to_string()))?;
        if kernel_names.len() < MIN_PARANOID_KERNELS {
            return Err(CasError::InvalidInput(format!(
                "stdlib admission requires at least {MIN_PARANOID_KERNELS} passing kernels, got {}",
                kernel_names.len()
            )));
        }

        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;

        let source_digest = sha256(module.source_bytes);
        let olean_digest = sha256(module.olean_bytes);
        let export_digest = sha256(module.export_bytes);

        let mut const_names = module.const_names;
        const_names.sort();
        const_names.dedup();
        let mut deps = module.deps;
        deps.sort();
        deps.dedup();

        let new_entry = StdlibModuleEntry {
            module_name: module.module_name.to_string(),
            source_digest,
            olean_digest,
            export_digest,
            const_names,
            deps,
            library_size: module.library_size,
        };

        let mut modules = Vec::new();
        let mut merged_bids = spec_behavior_ids;
        if append {
            let existing = self.verify_verified_stdlib(kernel_id)?;
            let actual_parent = existing.as_ref().map(|r| r.record_digest);
            if actual_parent != expected_parent_record {
                return Err(CasError::InvalidInput(format!(
                    "concurrent modification detected on heads/stdlib during --append (expected parent record {:?}, found {:?})",
                    expected_parent_record.map(|d| d.to_hex()),
                    actual_parent.map(|d| d.to_hex()),
                )));
            }
            if let Some(existing) = existing {
                if existing
                    .manifest
                    .modules
                    .iter()
                    .any(|m| m.module_name == new_entry.module_name)
                {
                    return Err(CasError::InvalidInput(format!(
                        "stdlib DAG already contains module '{}'",
                        new_entry.module_name
                    )));
                }
                modules.extend(existing.manifest.modules);
                merged_bids.extend(existing.manifest.spec_behavior_ids);
            }
        }
        modules.push(new_entry);
        merged_bids.sort();
        merged_bids.dedup();

        let manifest = StdlibManifest {
            schema_version: 2,
            modules,
            spec_behavior_ids: merged_bids,
            mdl_before_total: mdl_report.before_total as u64,
            mdl_after_total: mdl_report.after_total as u64,
            mdl_saved_units: mdl_report.saved_units as u64,
        };
        manifest
            .validate_dag()
            .map_err(CasError::InvalidInput)?;

        let _ = self.put_verified_object(module.source_bytes)?;
        let _ = self.put_verified_object(module.olean_bytes)?;
        let _ = self.put_verified_object(module.export_bytes)?;

        let man_bytes = manifest.to_json().to_canonical_string().into_bytes();
        let man_digest = self.put_verified_object(&man_bytes)?;

        let k_count = kernel_names.len() as u64;
        let receipt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::StdlibAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: source_digest,
                challenge_export_digest: None,
                proof_export_digest: Some(export_digest),
                solution_source_digest: Some(source_digest),
                stdlib_digest: Some(man_digest),
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: module.source_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: NicheKey {
                    control_style: ControlStyle::Branchless,
                    isa_profile: IsaProfile::Rv64I,
                    size_bucket: SizeBucket::Tiny,
                    reuse_bucket: ReuseBucket::StdlibBacked,
                    composition_style: CompositionStyle::Standalone,
                },
                kernels_ok: k_count,
                kernels_total: k_count,
                kernel_names,
            },
            ReceiptTelemetry::now(0),
        );
        let receipt_id = self.put_verified_receipt(&receipt)?;

        let slot = HeadSlot::Stdlib;
        let prev = self.read_head(&slot)?.map(|h| h.record_digest);
        let rec_digest = self.write_install_head_locked(
            &slot,
            receipt_id,
            prev,
            kernel_id,
            format!(
                "MDL distill '{}' (append={append}, modules={}) saved {} units across {} specs (receipt {})",
                mdl_report.lib_name,
                manifest.modules.len(),
                mdl_report.saved_units,
                mdl_report.spec_count,
                receipt_id
            ),
        )?;
        Ok((rec_digest, receipt_id, manifest))
    }

    /// Reads the active verified multi-module stdlib DAG from `.cas/verified/heads/stdlib`,
    /// verifying:
    /// 1. Checksummed head integrity,
    /// 2. Full `InstallRecord` hash chain,
    /// 3. `StdlibAdmission` receipt SHA-256 (in both `receipts/` and `objects/`),
    ///    `sandboxed == true`, and 6/6 paranoid root kernel quorum,
    /// 4. `StdlibManifest` topological DAG validity, and
    /// 5. SHA-256 of EVERY module's `source_digest`, `olean_digest`, and `export_digest`!
    pub fn read_verified_stdlib_with_kernel(
        &self,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let slot = HeadSlot::Stdlib;
        let Some(head) = self.read_head(&slot)? else {
            return Ok(None);
        };
        let chain = self.verify_install_chain(&slot, head.record_digest)?;
        let head_rec = &chain[0].1;
        let receipt_id = head_rec.target_digest;
        let receipt = self.get_verified_receipt(receipt_id)?;
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::StdlibAdmission {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "stdlib head target {receipt_id} is not a StdlibAdmission receipt"
                ),
            });
        }
        if receipt.body.kernel_id != head_rec.kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: head_rec.kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("stdlib receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(head_rec.kernel_id))?;

        let man_digest = receipt.body.stdlib_digest.ok_or_else(|| CasError::CorruptReceipt {
            path: self.receipt_path(receipt_id),
            reason: "StdlibAdmission receipt missing stdlib_digest".to_string(),
        })?;
        let val = self.get_verified_json_object(man_digest)?;
        let manifest = StdlibManifest::from_json(&val).map_err(|reason| CasError::CorruptRecord {
            digest: man_digest,
            reason,
        })?;

        let mut modules = Vec::with_capacity(manifest.modules.len());
        for entry in &manifest.modules {
            let source_bytes = self.get_verified_object(entry.source_digest)?;
            let olean_bytes = self.get_verified_object(entry.olean_digest)?;
            let export_bytes = self.get_verified_object(entry.export_digest)?;
            modules.push(VerifiedStdlibModule {
                entry: entry.clone(),
                source_bytes,
                olean_bytes,
                export_bytes,
            });
        }

        Ok(Some(VerifiedStdlibRecord {
            record_digest: head.record_digest,
            receipt_id,
            kernel_id: head_rec.kernel_id,
            manifest,
            modules,
        }))
    }

    /// Reads and verifies the active distilled stdlib DAG from `.cas/verified/heads/stdlib`,
    /// failing closed with `CasError::KernelIdMismatch` if bound to a stale `kernel_id`, and
    /// verifying `InstallRecord` lineage, `sandboxed == true`, quorum, and SHA-256 of EVERY
    /// module's `source_digest`, `olean_digest`, and `export_digest`.
    pub fn verify_verified_stdlib(
        &self,
        expected_kernel_id: KernelId,
    ) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        let Some(rec) = self.read_verified_stdlib_with_kernel()? else {
            return Ok(None);
        };
        if rec.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: rec.kernel_id,
                context: "verified stdlib head".to_string(),
            });
        }
        Ok(Some(rec))
    }

    /// Reads and verifies the active distilled stdlib DAG from `.cas/verified/heads/stdlib`.
    pub fn read_verified_stdlib(&self) -> Result<Option<VerifiedStdlibRecord>, CasError> {
        self.read_verified_stdlib_with_kernel()
    }

    /// Installs an optional Stage-2 formally proved compiler into `.cas/verified/heads/compiler`.
    #[allow(dead_code)]
    pub fn install_verified_compiler(
        &self,
        name: impl Into<String>,
        binary_bytes: &[u8],
        proof_export_bytes: Option<&[u8]>,
        cost_bound: CostBound,
        kernel_id: KernelId,
        reason: impl Into<String>,
    ) -> Result<Digest, CasError> {
        let _lock = self.lock_exclusive()?;
        self.ensure_verified_layout()?;
        let bin_digest = self.put_verified_object(binary_bytes)?;
        let proof_export_digest = match proof_export_bytes {
            Some(b) => Some(self.put_verified_object(b)?),
            None => None,
        };
        let manifest = VerifiedCompilerManifest {
            schema_version: 2,
            name: name.into(),
            bin_digest,
            proof_export_digest,
            cost_bound,
        };
        let man_bytes = manifest.to_json().to_canonical_string().into_bytes();
        let man_digest = self.put_verified_object(&man_bytes)?;
        let slot = HeadSlot::Compiler;
        let prev = self.read_head(&slot)?.map(|h| h.record_digest);
        self.write_install_head_locked(&slot, man_digest, prev, kernel_id, reason)
    }

    // -----------------------------------------------------------------------
    // Defense-in-depth verified execution resolver for `wrela run`
    // -----------------------------------------------------------------------

    /// Resolves and cryptographically verifies an executable RV64IM binary strictly from
    /// `.cas/verified/` (never from `.cas/unverified/` or arbitrary filesystem paths).
    ///
    /// Verifies:
    /// 1. Checksummed head integrity (`.cas/verified/heads/app/<behavior_id>`).
    /// 2. Full `InstallRecord` hash chain (`prev_record_digest` down to genesis).
    /// 3. Exact `kernel_identity_digest()` match.
    /// 4. Receipt canonical body digest integrity in both `receipts/` and `objects/`.
    /// 5. Binary blob SHA-256 integrity in `objects/<bin_digest>`.
    pub fn resolve_verified_app_binary(
        &self,
        behavior_id: BehaviorId,
        specific_receipt: Option<Digest>,
        expected_kernel_id: KernelId,
    ) -> Result<VerifiedExecutable, CasError> {
        self.check_app_head_not_orphaned(behavior_id)?;

        let app_slot = HeadSlot::App(behavior_id);
        let app_head = self.read_head(&app_slot)?.ok_or_else(|| CasError::NotFound {
            what: format!("verified app head for behavior {behavior_id}"),
        })?;
        let app_chain = self.verify_install_chain(&app_slot, app_head.record_digest)?;

        let (record_digest, lineage_len, receipt_id) = match specific_receipt {
            None => {
                let head_rec = &app_chain[0].1;
                if head_rec.kernel_id != expected_kernel_id {
                    return Err(CasError::KernelIdMismatch {
                        expected: expected_kernel_id,
                        actual: head_rec.kernel_id,
                        context: format!("verified app head {behavior_id}"),
                    });
                }
                (app_chain[0].0, app_chain.len(), head_rec.target_digest)
            }
            Some(req_id) => {
                // Verify the requested receipt is anchored either in the app head lineage
                // or in the verified archive head/snapshot for this behavior.
                if let Some((rec_dig, rec)) = app_chain
                    .iter()
                    .find(|(_, r)| r.target_digest == req_id)
                {
                    if rec.kernel_id != expected_kernel_id {
                        return Err(CasError::KernelIdMismatch {
                            expected: expected_kernel_id,
                            actual: rec.kernel_id,
                            context: format!("verified lineage record {rec_dig}"),
                        });
                    }
                    (*rec_dig, app_chain.len(), req_id)
                } else {
                    let arch_slot = HeadSlot::Archive(behavior_id);
                    let Some(arch_head) = self.read_head(&arch_slot)? else {
                        return Err(CasError::NotFound {
                            what: format!(
                                "verified receipt {req_id} in lineage/archive for {behavior_id}"
                            ),
                        });
                    };
                    let arch_chain =
                        self.verify_install_chain(&arch_slot, arch_head.record_digest)?;
                    let arch_rec = &arch_chain[0].1;
                    if arch_rec.kernel_id != expected_kernel_id {
                        return Err(CasError::KernelIdMismatch {
                            expected: expected_kernel_id,
                            actual: arch_rec.kernel_id,
                            context: format!("verified archive head {behavior_id}"),
                        });
                    }
                    let val = self.get_verified_json_object(arch_rec.target_digest)?;
                    let archive = MapElitesArchive::from_json(&val).map_err(|reason| {
                        CasError::CorruptRecord {
                            digest: arch_rec.target_digest,
                            reason,
                        }
                    })?;
                    if !archive.referenced_receipts().contains(&req_id) {
                        return Err(CasError::NotFound {
                            what: format!(
                                "verified receipt {req_id} is not anchored in verified lineage or archive for {behavior_id}"
                            ),
                        });
                    }
                    (arch_head.record_digest, app_chain.len(), req_id)
                }
            }
        };

        let receipt = self.get_verified_receipt(receipt_id)?;
        // Cross-check canonical receipt object in verified/objects/ as well.
        let obj_bytes = self.get_verified_object(receipt_id)?;
        if obj_bytes != receipt.body.canonical_json_bytes() {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: "verified/objects copy diverges from verified/receipts canonical body"
                    .to_string(),
            });
        }
        if receipt.body.kind != ReceiptKind::AppAdmission
            || receipt.body.behavior_id != Some(behavior_id)
        {
            return Err(CasError::CorruptReceipt {
                path: self.receipt_path(receipt_id),
                reason: format!(
                    "receipt {receipt_id} behavior_id does not match requested behavior {behavior_id}"
                ),
            });
        }
        if receipt.body.kernel_id != expected_kernel_id {
            return Err(CasError::KernelIdMismatch {
                expected: expected_kernel_id,
                actual: receipt.body.kernel_id,
                context: format!("verified receipt {receipt_id}"),
            });
        }
        self.verify_receipt_checker_trust(&receipt, Some(expected_kernel_id))?;

        let bin_bytes = self.get_verified_object(receipt.body.bin_digest)?;
        let words = decode_program_bytes(&bin_bytes)
            .map_err(|e| CasError::InvalidInput(format!("corrupt verified binary: {e}")))?;

        Ok(VerifiedExecutable {
            receipt,
            record_digest,
            lineage_len,
            bin_bytes,
            words,
        })
    }

    // -----------------------------------------------------------------------
    // Unverified Stage-1 compiler workspace (`.cas/unverified/compilers/`)
    // -----------------------------------------------------------------------

    /// Installs an untrusted Stage-1 compiler strictly into `.cas/unverified/compilers/`.
    /// NEVER writes to or creates anything under `.cas/verified/`.
    pub fn install_unverified_compiler(
        &self,
        src_path: &Path,
        name_override: Option<&str>,
    ) -> Result<UnverifiedCompilerRecord, CasError> {
        let _lock = self.lock_exclusive()?;
        if !src_path.is_file() {
            return Err(CasError::NotFound {
                what: format!("compiler executable {}", src_path.display()),
            });
        }
        let bytes = fs::read(src_path).map_err(|e| CasError::Io {
            path: src_path.to_path_buf(),
            message: e.to_string(),
        })?;
        if bytes.is_empty() {
            return Err(CasError::InvalidInput(
                "compiler executable is empty".to_string(),
            ));
        }

        self.ensure_unverified_layout()?;
        let digest = sha256(&bytes);
        let dest_bin = self.unverified_compilers_dir().join(digest.to_hex());
        atomic_write(&dest_bin, &bytes)?;
        let mut perms = fs::metadata(&dest_bin)
            .map_err(|e| CasError::Io {
                path: dest_bin.clone(),
                message: e.to_string(),
            })?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&dest_bin, perms).map_err(|e| CasError::Io {
            path: dest_bin.clone(),
            message: e.to_string(),
        })?;

        let name = name_override
            .map(str::to_string)
            .or_else(|| {
                src_path
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
            })
            .unwrap_or_else(|| "compiler".to_string());
        let installed_unix_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        let record = UnverifiedCompilerRecord {
            name,
            sha256: digest,
            source_path: src_path.display().to_string(),
            size_bytes: bytes.len() as u64,
            installed_unix_secs,
        };
        let meta_bytes = record.to_json().to_pretty_string().into_bytes();
        let meta_path = self
            .unverified_compilers_dir()
            .join(format!("{}.json", digest.to_hex()));
        atomic_write(&meta_path, &meta_bytes)?;

        let active_path = self.unverified_compilers_dir().join("active.json");
        atomic_write(&active_path, &meta_bytes)?;

        Ok(record)
    }

    /// Reads the active Stage-1 untrusted compiler pointer from `.cas/unverified/compilers/active.json`.
    pub fn read_active_unverified_compiler(
        &self,
    ) -> Result<Option<(UnverifiedCompilerRecord, PathBuf)>, CasError> {
        let active_path = self.unverified_compilers_dir().join("active.json");
        if !active_path.is_file() {
            return Ok(None);
        }
        let text = fs::read_to_string(&active_path).map_err(|e| CasError::Io {
            path: active_path.clone(),
            message: e.to_string(),
        })?;
        let val = parse_json(&text).map_err(|e| CasError::InvalidInput(format!(
            "malformed {}: {e}",
            active_path.display()
        )))?;
        let rec = UnverifiedCompilerRecord::from_json(&val)
            .map_err(|e| CasError::InvalidInput(format!("invalid active.json: {e}")))?;
        let bin_path = self.unverified_compilers_dir().join(rec.sha256.to_hex());
        if !bin_path.is_file() {
            return Err(CasError::NotFound {
                what: format!("unverified compiler binary {}", bin_path.display()),
            });
        }
        let bytes = fs::read(&bin_path).map_err(|e| CasError::Io {
            path: bin_path.clone(),
            message: e.to_string(),
        })?;
        let actual = sha256(&bytes);
        if actual != rec.sha256 {
            return Err(CasError::CorruptObject {
                expected: rec.sha256,
                actual,
                path: bin_path,
            });
        }
        Ok(Some((rec, bin_path)))
    }

    /// Resolves the active compiler: prefers a Stage-2 verified compiler in
    /// `.cas/verified/heads/compiler` if present, otherwise falls back to
    /// `.cas/unverified/compilers/active.json`.
    pub fn resolve_active_compiler(
        &self,
        expected_kernel_id: Option<KernelId>,
    ) -> Result<ActiveCompiler, CasError> {
        let slot = HeadSlot::Compiler;
        if let Some(head) = self.read_head(&slot)? {
            let chain = self.verify_install_chain(&slot, head.record_digest)?;
            let head_rec = &chain[0].1;
            if let Some(expected) = expected_kernel_id
                && head_rec.kernel_id != expected
            {
                return Err(CasError::KernelIdMismatch {
                    expected,
                    actual: head_rec.kernel_id,
                    context: "verified Stage-2 compiler head".to_string(),
                });
            }
            let val = self.get_verified_json_object(head_rec.target_digest)?;
            let manifest = VerifiedCompilerManifest::from_json(&val).map_err(|reason| {
                CasError::CorruptRecord {
                    digest: head_rec.target_digest,
                    reason,
                }
            })?;
            let binary_bytes = self.get_verified_object(manifest.bin_digest)?;
            return Ok(ActiveCompiler::VerifiedStage2 {
                record_digest: head.record_digest,
                manifest,
                binary_bytes,
            });
        }

        if let Some((record, binary_path)) = self.read_active_unverified_compiler()? {
            return Ok(ActiveCompiler::UnverifiedStage1 {
                record,
                binary_path,
            });
        }

        Err(CasError::MissingCompiler)
    }

    // -----------------------------------------------------------------------
    // Head enumeration (`.cas/verified/heads/`)
    // -----------------------------------------------------------------------

    /// Lists all verified head slots currently present under `.cas/verified/heads/`.
    pub fn list_verified_heads(&self) -> Result<Vec<(HeadSlot, ChecksummedHead)>, CasError> {
        let mut out = Vec::new();
        let heads_dir = self.verified_heads_dir();
        if !heads_dir.is_dir() {
            return Ok(out);
        }

        for subdir in ["app", "archive", "checker"] {
            let p = heads_dir.join(subdir);
            if !p.is_dir() {
                continue;
            }
            let mut names = Vec::new();
            for entry_res in fs::read_dir(&p).map_err(|e| CasError::Io {
                path: p.clone(),
                message: e.to_string(),
            })? {
                let entry = entry_res.map_err(|e| CasError::Io {
                    path: p.clone(),
                    message: e.to_string(),
                })?;
                if !entry.path().is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.ends_with(".tmp") {
                    continue;
                }
                names.push(name);
            }
            names.sort();
            for name in names {
                let slot_key = format!("{subdir}/{name}");
                let slot = HeadSlot::parse_slot_key(&slot_key).map_err(|_| {
                    CasError::CorruptHead {
                        path: p.join(&name),
                        reason: format!("invalid head filename '{name}' in {subdir}/"),
                    }
                })?;
                if let Some(head) = self.read_head(&slot)? {
                    out.push((slot, head));
                }
            }
        }

        for single in [HeadSlot::Compiler, HeadSlot::Stdlib] {
            if let Some(head) = self.read_head(&single)? {
                out.push((single, head));
            }
        }

        Ok(out)
    }

    // -----------------------------------------------------------------------
    // Canonical blob-traced GC on `.cas/verified/objects/`
    // -----------------------------------------------------------------------

    /// Performs canonical blob-traced garbage collection on `.cas/verified/objects/` under
    /// exclusive lock.
    ///
    /// - Enforces `RecoveryRequired` fail-closed guard BEFORE deleting anything.
    /// - Traces live digests exclusively by verifying checksummed heads, walking `InstallRecord`
    ///   `prev_record_digest` chains, and parsing verified canonical JSON blobs in `objects/`.
    /// - Never relies on any mutable `.meta` index or anything in `.cas/unverified/`.
    /// - When `prune_unverified` is true, also cleans `.cas/unverified/staging/` without ever
    ///   touching `.cas/verified/`.
    pub fn gc(&self, dry_run: bool, prune_unverified: bool) -> Result<GcReport, CasError> {
        let _lock = self.lock_exclusive()?;

        // 1. Fail closed if verified heads are missing while verified receipts exist!
        self.check_recovery_invariant()?;

        // 2. Gather root record digests from every checksummed verified head.
        let heads = self.list_verified_heads()?;
        let mut live: BTreeSet<Digest> = BTreeSet::new();
        let mut queue: VecDeque<Digest> = VecDeque::new();
        let mut healthy_app_head_kernels: BTreeMap<BehaviorId, KernelId> = BTreeMap::new();
        let mut healthy_checker_head_kernels: BTreeMap<Digest, KernelId> = BTreeMap::new();
        let mut healthy_compiler_head_kernel: Option<KernelId> = None;
        let mut healthy_stdlib_head_kernel: Option<KernelId> = None;
        let mut live_stdlib_targets: BTreeSet<Digest> = BTreeSet::new();

        for (slot, head) in &heads {
            // Validate every head's full InstallRecord lineage first.
            let chain = self.verify_install_chain(slot, head.record_digest)?;
            let head_kid = chain[0].1.kernel_id;
            match slot {
                HeadSlot::App(bid) => {
                    healthy_app_head_kernels.insert(*bid, head_kid);
                }
                HeadSlot::Checker(bin) => {
                    healthy_checker_head_kernels.insert(*bin, head_kid);
                }
                HeadSlot::Compiler => {
                    healthy_compiler_head_kernel = Some(head_kid);
                }
                HeadSlot::Stdlib => {
                    healthy_stdlib_head_kernel = Some(head_kid);
                    for (_, rec) in &chain {
                        live_stdlib_targets.insert(rec.target_digest);
                    }
                }
                _ => {}
            }
            if live.insert(head.record_digest) {
                queue.push_back(head.record_digest);
            }
        }

        // Retain unpromoted receipts whose `kernel_id != head_rec.kernel_id` (so new-epoch
        // receipts survive GC before promotion) AND StdlibAdmission receipts anchored to
        // `heads/stdlib`'s lineage.
        let all_receipts = self.list_verified_receipts()?;
        for r in &all_receipts {
            let keep = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .and_then(|bid| healthy_app_head_kernels.get(&bid).copied())
                    .is_some_and(|head_kid| r.body.kernel_id != head_kid),
                ReceiptKind::CheckerAdmission => healthy_checker_head_kernels
                    .get(&r.body.bin_digest)
                    .copied()
                    .is_some_and(|head_kid| r.body.kernel_id != head_kid),
                ReceiptKind::CompilerAdmission => healthy_compiler_head_kernel
                    .is_some_and(|head_kid| r.body.kernel_id != head_kid),
                ReceiptKind::StdlibAdmission => {
                    let anchored = live_stdlib_targets.contains(&r.receipt_id)
                        || r.body
                            .stdlib_digest
                            .is_some_and(|m| live_stdlib_targets.contains(&m));
                    let cross_epoch = healthy_stdlib_head_kernel
                        .is_some_and(|head_kid| r.body.kernel_id != head_kid);
                    anchored || cross_epoch
                }
            };
            if keep && live.insert(r.receipt_id) {
                queue.push_back(r.receipt_id);
            }
        }

        // 3. BFS over canonical verified blobs in `.cas/verified/objects/`.
        while let Some(digest) = queue.pop_front() {
            let bytes = self.get_verified_object(digest)?;
            for child in extract_canonical_blob_references(&bytes) {
                if live.insert(child) {
                    queue.push_back(child);
                }
            }
        }

        // 4a. Scan `.cas/verified/objects/` and delete only unreferenced blobs.
        let mut deleted_objects = 0usize;
        let mut reclaimed_bytes = 0u64;
        let obj_dir = self.verified_objects_dir();
        if obj_dir.is_dir() {
            let mut entries = Vec::new();
            for entry_res in fs::read_dir(&obj_dir).map_err(|e| CasError::Io {
                path: obj_dir.clone(),
                message: e.to_string(),
            })? {
                let entry = entry_res.map_err(|e| CasError::Io {
                    path: obj_dir.clone(),
                    message: e.to_string(),
                })?;
                let path = entry.path();
                if !path.is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.ends_with(".tmp") {
                    continue;
                }
                entries.push((name, path));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));

            for (name, path) in entries {
                let is_live = Digest::from_hex(&name)
                    .map(|d| live.contains(&d))
                    .unwrap_or(false);
                if !is_live {
                    let size = fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
                    if !dry_run {
                        fs::remove_file(&path).map_err(|e| CasError::Io {
                            path: path.clone(),
                            message: e.to_string(),
                        })?;
                    }
                    deleted_objects += 1;
                    reclaimed_bytes = reclaimed_bytes.saturating_add(size);
                }
            }
            if !dry_run && deleted_objects > 0 {
                sync_dir(&obj_dir)?;
            }
        }

        // 4b. Clean up unreferenced unpromoted `receipts/<id>.json` whose head is healthy
        // (missing heads already failed closed with `RecoveryRequired` in Step 1, and
        // cross-epoch receipts were already retained in `live` above).
        let mut deleted_receipts = 0usize;
        for r in all_receipts {
            if live.contains(&r.receipt_id) {
                continue;
            }
            let head_healthy = match r.body.kind {
                ReceiptKind::AppAdmission => r
                    .body
                    .behavior_id
                    .is_some_and(|bid| healthy_app_head_kernels.contains_key(&bid)),
                ReceiptKind::CheckerAdmission => {
                    healthy_checker_head_kernels.contains_key(&r.body.bin_digest)
                }
                ReceiptKind::CompilerAdmission => healthy_compiler_head_kernel.is_some(),
                ReceiptKind::StdlibAdmission => healthy_stdlib_head_kernel.is_some(),
            };
            if head_healthy {
                let rpath = self.receipt_path(r.receipt_id);
                let size = fs::metadata(&rpath).map(|m| m.len()).unwrap_or(0);
                if !dry_run {
                    fs::remove_file(&rpath).map_err(|e| CasError::Io {
                        path: rpath.clone(),
                        message: e.to_string(),
                    })?;
                }
                deleted_receipts += 1;
                reclaimed_bytes = reclaimed_bytes.saturating_add(size);
            }
        }
        if !dry_run && deleted_receipts > 0 {
            sync_dir(&self.verified_receipts_dir())?;
        }

        // 5. Optional `--prune-unverified`: clean `.cas/unverified/staging/` ONLY.
        let mut pruned_unverified_files = 0usize;
        let mut pruned_unverified_bytes = 0u64;
        if prune_unverified {
            let staging = self.unverified_staging_dir();
            if staging.is_dir() {
                let (files, bytes) = count_dir_tree(&staging)?;
                pruned_unverified_files = files;
                pruned_unverified_bytes = bytes;
                if !dry_run {
                    fs::remove_dir_all(&staging).map_err(|e| CasError::Io {
                        path: staging.clone(),
                        message: e.to_string(),
                    })?;
                    fs::create_dir_all(&staging).map_err(|e| CasError::Io {
                        path: staging,
                        message: e.to_string(),
                    })?;
                }
            }
        }

        Ok(GcReport {
            live_objects: live.len(),
            deleted_objects,
            deleted_receipts,
            reclaimed_bytes,
            dry_run,
            pruned_unverified_files,
            pruned_unverified_bytes,
        })
    }
}

fn extract_canonical_blob_references(bytes: &[u8]) -> Vec<Digest> {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return Vec::new();
    };
    let Ok(val) = parse_json(text) else {
        return Vec::new();
    };

    if let Ok(rec) = InstallRecord::from_json(&val) {
        let mut refs = vec![rec.target_digest];
        if let Some(prev) = rec.prev_record_digest {
            refs.push(prev);
        }
        return refs;
    }
    if let Ok(body) = ReceiptBody::from_json(&val) {
        return body.referenced_object_digests();
    }
    if let Ok(archive) = MapElitesArchive::from_json(&val) {
        return archive.referenced_receipts();
    }
    if let Ok(stdlib) = StdlibManifest::from_json(&val) {
        return stdlib.all_blob_digests();
    }
    if let Ok(comp) = VerifiedCompilerManifest::from_json(&val) {
        let mut refs = vec![comp.bin_digest];
        if let Some(p) = comp.proof_export_digest {
            refs.push(p);
        }
        return refs;
    }
    Vec::new()
}

fn count_dir_tree(dir: &Path) -> Result<(usize, u64), CasError> {
    let mut files = 0usize;
    let mut bytes = 0u64;
    for entry_res in fs::read_dir(dir).map_err(|e| CasError::Io {
        path: dir.to_path_buf(),
        message: e.to_string(),
    })? {
        let entry = entry_res.map_err(|e| CasError::Io {
            path: dir.to_path_buf(),
            message: e.to_string(),
        })?;
        let p = entry.path();
        if p.is_dir() {
            let (f, b) = count_dir_tree(&p)?;
            files += f;
            bytes = bytes.saturating_add(b);
        } else if p.is_file() {
            files += 1;
            bytes = bytes.saturating_add(fs::metadata(&p).map(|m| m.len()).unwrap_or(0));
        }
    }
    Ok((files, bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::encode_program_bytes;
    use crate::policy::classify_rv64_niche;

    static CAS_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas() -> (PathBuf, CasStore) {
        let seq = CAS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_cas_test_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        let store = CasStore::new(&dir);
        (dir, store)
    }

    fn make_app_receipt(
        bid: BehaviorId,
        kernel_id: KernelId,
        words: &[u32],
        cost: CostVec,
    ) -> (AdmissionReceipt, Vec<Vec<u8>>) {
        let bin_bytes = encode_program_bytes(words);
        let spec_bytes = b"spec demo {}".to_vec();
        let proof_bytes = b"{\"export\":1}".to_vec();
        let bin_digest = sha256(&bin_bytes);
        let spec_digest = sha256(&spec_bytes);
        let proof_digest = sha256(&proof_bytes);
        let body = ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: Some(DeployId::new(sha256(b"deploy"))),
            kernel_id,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(spec_digest),
            bin_digest,
            challenge_export_digest: None,
            proof_export_digest: Some(proof_digest),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(
                0,
                cost.alu,
                0,
                cost.mem,
                0,
                cost.branch,
                0,
                cost.mul_div,
            ),
            min_n: 1,
            representative_n: 1,
            representative_cost: cost,
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".to_string(),
                "Lean paranoid".to_string(),
                "lean4lean".to_string(),
                "nanoda".to_string(),
                "con-leche".to_string(),
                "con-ron".to_string(),
            ],
        };
        (
            AdmissionReceipt::new(body, ReceiptTelemetry::now(12)),
            vec![bin_bytes, spec_bytes, proof_bytes],
        )
    }

    fn admit_helper(
        store: &CasStore,
        receipt: &AdmissionReceipt,
        blobs: &[Vec<u8>],
        promote: bool,
        strict_5d: bool,
    ) -> Result<AppAdmissionOutcome, CasError> {
        let refs: Vec<&[u8]> = blobs.iter().map(Vec::as_slice).collect();
        store.admit_verified_app(receipt, &refs, promote, strict_5d)
    }

    #[test]
    fn install_chain_tamper_detection_recovery_guard_and_gc() {
        let (dir, store) = temp_cas();
        let kid = KernelId::new(sha256(b"kernel_v1"));
        let bid = BehaviorId::new(sha256(b"behavior_1"));

        // 1. Genesis admission creates verified head + archive head.
        let (r1, b1) = make_app_receipt(
            bid,
            kid,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
        );
        let out1 = admit_helper(&store, &r1, &b1, false, false).unwrap();
        assert!(out1.was_genesis);
        assert!(out1.promoted_head_record.is_some());

        // 2. Monotone improvement promotes & links prev_record_digest.
        let (r2, b2) = make_app_receipt(
            bid,
            kid,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
        );
        let out2 = admit_helper(&store, &r2, &b2, true, false).unwrap();
        assert!(!out2.was_genesis);
        let head2 = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
        let chain = store
            .verify_install_chain(&HeadSlot::App(bid), head2.record_digest)
            .unwrap();
        assert_eq!(chain.len(), 2);
        assert_eq!(chain[0].1.prev_record_digest, Some(chain[1].0));

        // 3. Verified binary resolution checks SHA-256, lineage, and kernel_id.
        let exec = store
            .resolve_verified_app_binary(bid, None, kid)
            .expect("verified resolution must succeed");
        assert_eq!(exec.words, vec![0x0020_0513, 0x0000_8067]);
        assert_eq!(exec.lineage_len, 2);

        // Stale kernel_id fails closed!
        let stale_kid = KernelId::new(sha256(b"kernel_v2"));
        assert!(matches!(
            store.resolve_verified_app_binary(bid, None, stale_kid),
            Err(CasError::KernelIdMismatch { .. })
        ));

        // 4. Orphan blob deleted by canonical blob-traced GC while live chain stays intact.
        let orphan = store.put_verified_object(b"unreferenced garbage blob").unwrap();
        let gc_rep = store.gc(false, false).unwrap();
        assert_eq!(gc_rep.deleted_objects, 1);
        assert_eq!(gc_rep.deleted_receipts, 0);
        assert!(gc_rep.live_objects >= 6);
        assert!(matches!(
            store.get_verified_object(orphan),
            Err(CasError::NotFound { .. })
        ));
        // Both r1 and r2 binaries stay alive through the prev_record_digest chain!
        assert!(store.get_verified_object(r1.body.bin_digest).is_ok());
        assert!(store.get_verified_object(r2.body.bin_digest).is_ok());

        // 5. Tampering with a verified object, head checksum, or historical InstallRecord fails closed.
        let bin_path = store.object_path(r2.body.bin_digest);
        let orig_bytes = fs::read(&bin_path).unwrap();
        fs::write(&bin_path, b"TAMPERED").unwrap();
        assert!(matches!(
            store.resolve_verified_app_binary(bid, None, kid),
            Err(CasError::CorruptObject { .. })
        ));
        fs::write(&bin_path, &orig_bytes).unwrap();

        // Tamper with historical genesis InstallRecord in the prev_record_digest chain.
        let genesis_rec_path = store.object_path(chain[1].0);
        let orig_genesis = fs::read(&genesis_rec_path).unwrap();
        fs::write(&genesis_rec_path, b"{\"tampered\":true}").unwrap();
        assert!(matches!(
            store.resolve_verified_app_binary(bid, None, kid),
            Err(CasError::CorruptObject { .. })
        ));
        fs::write(&genesis_rec_path, &orig_genesis).unwrap();

        // Tamper with head checksum.
        let head_path = store.head_path(&HeadSlot::App(bid));
        let orig_head = fs::read(&head_path).unwrap();
        fs::write(
            &head_path,
            format!(
                "{{\"record_digest\":\"{}\",\"head_sha256\":\"{}\"}}",
                head2.record_digest,
                sha256(b"wrong")
            ),
        )
        .unwrap();
        assert!(matches!(
            store.resolve_verified_app_binary(bid, None, kid),
            Err(CasError::CorruptHead { .. })
        ));
        fs::write(&head_path, &orig_head).unwrap();

        // 6. Deleting verified app head while receipts exist triggers RecoveryRequired fail-closed!
        fs::remove_file(store.head_path(&HeadSlot::App(bid))).unwrap();
        assert!(matches!(
            store.gc(false, false),
            Err(CasError::RecoveryRequired { .. })
        ));
        let (r3, b3) = make_app_receipt(
            bid,
            kid,
            &[0x0030_0513, 0x0000_8067],
            CostVec { alu: 6, mem: 4, branch: 2, mul_div: 0 },
        );
        assert!(matches!(
            admit_helper(&store, &r3, &b3, true, false),
            Err(CasError::RecoveryRequired { .. })
        ));

        // Explicit recovery restores missing head cleanly without --force-rollback.
        store
            .recover_app_head(bid, r2.receipt_id, kid, "operator recovery", false)
            .unwrap();
        assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn verified_and_unverified_isolation_and_deletion_independence() {
        let (dir, store) = temp_cas();
        let kid = KernelId::new(sha256(b"kernel_iso"));
        let bid = BehaviorId::new(sha256(b"behavior_iso"));

        // Stage-1 compiler installs ONLY under .cas/unverified/compilers/, NEVER under .cas/verified/!
        let fake_compiler = dir.join("fake_stage1.sh");
        fs::create_dir_all(&dir).unwrap();
        fs::write(&fake_compiler, b"#!/bin/sh\nexit 0\n").unwrap();
        let comp_rec = store
            .install_unverified_compiler(&fake_compiler, Some("stage1"))
            .unwrap();
        assert!(
            store
                .unverified_compilers_dir()
                .join(comp_rec.sha256.to_hex())
                .is_file()
        );
        assert!(store.unverified_compilers_dir().join("active.json").is_file());
        assert!(
            !store.verified_dir().exists(),
            "Stage-1 compiler install must NEVER create or write under .cas/verified/"
        );

        // Admit a verified binary into .cas/verified/ and drop draft junk into .cas/unverified/staging/.
        let (r1, b1) = make_app_receipt(
            bid,
            kid,
            &[0x0050_0513, 0x0000_8067],
            CostVec { alu: 4, mem: 0, branch: 1, mul_div: 0 },
        );
        admit_helper(&store, &r1, &b1, false, false).unwrap();
        let draft = store.unverified_staging_dir().join("draft.bin");
        fs::create_dir_all(store.unverified_staging_dir()).unwrap();
        fs::write(&draft, b"untrusted draft bytes").unwrap();

        // --prune-unverified cleans staging without touching verified objects or compilers.
        let gc_prune = store.gc(false, true).unwrap();
        assert_eq!(gc_prune.pruned_unverified_files, 1);
        assert!(!draft.exists());
        assert!(store.unverified_compilers_dir().join("active.json").is_file());
        assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());

        // Deleting .cas/unverified/ COMPLETELY does NOT affect .cas/verified/ reads, gc, or run!
        fs::remove_dir_all(store.unverified_dir()).unwrap();
        assert!(!store.unverified_dir().exists());
        let exec = store
            .resolve_verified_app_binary(bid, None, kid)
            .expect("verified resolution must survive complete deletion of .cas/unverified/");
        assert_eq!(exec.words, vec![0x0050_0513, 0x0000_8067]);
        let gc_after = store.gc(false, false).unwrap();
        assert_eq!(gc_after.deleted_objects, 0);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn m5_m6_m7_m8_l4_gc_dangling_receipts_recover_guard_epoch_upgrade_and_quorum() {
        let (dir, store) = temp_cas();
        let kid1 = KernelId::new(sha256(b"kernel_epoch_1"));
        let kid2 = KernelId::new(sha256(b"kernel_epoch_2"));
        let bid = BehaviorId::new(sha256(b"behavior_sec"));

        // 1. Genesis under epoch 1 (all blobs written inside admit_verified_app under lock — M7).
        let (r1, b1) = make_app_receipt(
            bid,
            kid1,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
        );
        admit_helper(&store, &r1, &b1, false, false).unwrap();

        // 2. M5 atomicity: rejected --promote leaves zero dangling receipts or blobs!
        let (r_worse, b_worse) = make_app_receipt(
            bid,
            kid1,
            &[0x0090_0513, 0x0000_8067],
            CostVec { alu: 20, mem: 8, branch: 4, mul_div: 0 },
        );
        assert!(matches!(
            admit_helper(&store, &r_worse, &b_worse, true, false),
            Err(CasError::PromotionRejected { .. })
        ));
        assert!(!store.receipt_path(r_worse.receipt_id).exists());
        assert!(!store.object_path(r_worse.body.bin_digest).exists());

        // 3. M5 GC cleans unreferenced unpromoted dominated receipts (zero dangling receipts after gc).
        admit_helper(&store, &r_worse, &b_worse, false, false).unwrap();
        assert!(store.receipt_path(r_worse.receipt_id).exists());
        let gc_rep = store.gc(false, false).unwrap();
        assert_eq!(gc_rep.deleted_receipts, 1);
        assert!(!store.receipt_path(r_worse.receipt_id).exists());
        assert!(!store.object_path(r_worse.body.bin_digest).exists());
        // Every remaining receipt on disk has all its referenced objects intact.
        let remaining = store.list_verified_receipts().unwrap();
        assert_eq!(remaining.len(), 1);
        for rec in &remaining {
            for obj in rec.body.referenced_object_digests() {
                assert!(store.get_verified_object(obj).is_ok());
            }
        }

        // 4. M6 recover_app_head refuses overwriting healthy head without force_rollback=true.
        let (r2, b2) = make_app_receipt(
            bid,
            kid1,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
        );
        admit_helper(&store, &r2, &b2, true, false).unwrap();
        let err_healthy = store
            .recover_app_head(bid, r1.receipt_id, kid1, "sneaky rollback", false)
            .expect_err("recover must refuse overwriting healthy head without force_rollback");
        assert!(err_healthy.to_string().contains("--force-rollback"));
        // With force_rollback=true, explicit rollback succeeds and links lineage.
        store
            .recover_app_head(bid, r1.receipt_id, kid1, "explicit rollback", true)
            .unwrap();
        assert_eq!(
            store
                .resolve_verified_app_binary(bid, None, kid1)
                .unwrap()
                .receipt
                .receipt_id,
            r1.receipt_id
        );

        // 5. M8 promote allows kernel_id epoch upgrade even with equal/non-dominating cost!
        let (r_epoch2, b_epoch2) = make_app_receipt(
            bid,
            kid2,
            &[0x0030_0513, 0x0000_8067],
            CostVec { alu: 12, mem: 5, branch: 3, mul_div: 0 },
        );
        admit_helper(&store, &r_epoch2, &b_epoch2, true, false)
            .expect("epoch upgrade across kernel_id must be allowed");
        assert_eq!(
            store
                .resolve_verified_app_binary(bid, None, kid2)
                .unwrap()
                .receipt
                .receipt_id,
            r_epoch2.receipt_id
        );

        // 6. L4: degraded kernel quorum (5/6 or 5/5) is rejected at admission AND resolution!
        let (mut r_bad_q, b_bad_q) = make_app_receipt(
            bid,
            kid2,
            &[0x0040_0513, 0x0000_8067],
            CostVec { alu: 1, mem: 0, branch: 0, mul_div: 0 },
        );
        r_bad_q.body.kernels_ok = 5;
        r_bad_q.body.kernels_total = 6;
        r_bad_q.receipt_id = r_bad_q.body.receipt_id();
        assert!(matches!(
            admit_helper(&store, &r_bad_q, &b_bad_q, false, false),
            Err(CasError::CorruptReceipt { .. })
        ));

        // 7. L4: archive lookup path re-verifies arch_rec.kernel_id == expected_kernel_id!
        // Create a non-promoted Pareto-incomparable candidate under kid2 (faster alu=7, higher mem=5 vs r2's alu=8, mem=4).
        let (r_pareto, b_pareto) = make_app_receipt(
            bid,
            kid2,
            &[0x0050_0513, 0x0000_0013, 0x0000_8067],
            CostVec { alu: 7, mem: 5, branch: 2, mul_div: 0 },
        );
        admit_helper(&store, &r_pareto, &b_pareto, false, false).unwrap();
        // Resolving r_pareto under kid2 succeeds via archive lookup.
        assert_eq!(
            store
                .resolve_verified_app_binary(bid, Some(r_pareto.receipt_id), kid2)
                .unwrap()
                .receipt
                .receipt_id,
            r_pareto.receipt_id
        );
        // Resolving r_pareto under kid1 fails with KernelIdMismatch on archive head.
        assert!(matches!(
            store.resolve_verified_app_binary(bid, Some(r_pareto.receipt_id), kid1),
            Err(CasError::KernelIdMismatch { ref context, .. }) if context.contains("archive head")
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn l9_cas_recover_promote_stdlib_defense_and_gc_epoch_retention() {
        let (dir, store) = temp_cas();
        let kid1 = KernelId::new(sha256(b"kernel_l9_v1"));
        let kid2 = KernelId::new(sha256(b"kernel_l9_v2"));
        let bid = BehaviorId::new(sha256(b"behavior_l9"));

        // 1. Defense-in-depth: install_verified_stdlib rejects reserved module names directly in CAS.
        let bad_mdl = MdlReport {
            lib_name: "Init".to_string(),
            lib_size: 10,
            before_total: 100,
            after_total: 50,
            saved_units: 50,
            spec_count: 2,
        };
        assert!(matches!(
            store.install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "Init",
                    source_bytes: b"theorem x : True := trivial\n",
                    olean_bytes: b"fake_olean",
                    export_bytes: b"{}\n",
                    const_names: vec!["Init.x".to_string()],
                    deps: Vec::new(),
                    library_size: 10,
                },
                vec![bid],
                &bad_mdl,
                vec![
                    "Lean default".into(),
                    "Lean paranoid".into(),
                    "lean4lean".into(),
                    "nanoda".into(),
                    "con-leche".into(),
                    "con-ron".into(),
                ],
                kid1,
                false,
                None,
            ),
            Err(CasError::InvalidInput(ref m)) if m.contains("reserved module")
        ));

        // 2. Genesis under kid1, then admit a non-promoted dominated candidate under kid2.
        let (r1, b1) = make_app_receipt(
            bid,
            kid1,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 8, mem: 2, branch: 1, mul_div: 0 },
        );
        admit_helper(&store, &r1, &b1, false, false).unwrap();

        let (r_new_epoch, b_new_epoch) = make_app_receipt(
            bid,
            kid2,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 20, mem: 8, branch: 4, mul_div: 0 },
        );
        admit_helper(&store, &r_new_epoch, &b_new_epoch, false, false).unwrap();

        // GC MUST retain r_new_epoch (and all its objects) because its kernel_id != head_rec.kernel_id!
        let gc_rep = store.gc(false, false).unwrap();
        assert_eq!(gc_rep.deleted_receipts, 0);
        assert!(store.receipt_path(r_new_epoch.receipt_id).is_file());
        assert!(store.get_verified_object(r_new_epoch.receipt_id).is_ok());
        assert!(store.get_verified_object(r_new_epoch.body.bin_digest).is_ok());

        // 3. promote_verified_app checks verified/objects/<receipt_id> matches canonical bytes.
        let rec_obj_path = store.object_path(r_new_epoch.receipt_id);
        let orig_rec_obj = fs::read(&rec_obj_path).unwrap();
        fs::remove_file(&rec_obj_path).unwrap();
        assert!(matches!(
            store.promote_verified_app(bid, r_new_epoch.receipt_id, kid2, false),
            Err(CasError::NotFound { .. })
        ));
        fs::write(&rec_obj_path, &orig_rec_obj).unwrap();

        // Now promote succeeds cleanly across the epoch boundary!
        store
            .promote_verified_app(bid, r_new_epoch.receipt_id, kid2, false)
            .expect("new-epoch receipt retained across GC must promote cleanly");

        // 4. recover_app_head restores missing objects/<receipt_id> via put_verified_receipt.
        fs::remove_file(store.head_path(&HeadSlot::App(bid))).unwrap();
        fs::remove_file(&rec_obj_path).unwrap();
        store
            .recover_app_head(bid, r_new_epoch.receipt_id, kid2, "restore missing obj", false)
            .expect("recover_app_head must restore canonical receipt object");
        assert_eq!(
            store.get_verified_object(r_new_epoch.receipt_id).unwrap(),
            r_new_epoch.body.canonical_json_bytes()
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn stage3_sandboxed_receipt_archive_stdlib_recovery_compiler_sha_and_strict5d_min_n() {
        let (dir, store) = temp_cas();
        let kid1 = KernelId::new(sha256(b"kernel_s3_v1"));
        let kid2 = KernelId::new(sha256(b"kernel_s3_v2"));
        let bid = BehaviorId::new(sha256(b"behavior_s3"));
        let six_kernels = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ];

        // 1. ReceiptBody.sandboxed == false is rejected at admission AND on read!
        let (mut r_unsbx, b_unsbx) = make_app_receipt(
            bid,
            kid1,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 10, mem: 2, branch: 1, mul_div: 0 },
        );
        r_unsbx.body.sandboxed = false;
        r_unsbx.receipt_id = r_unsbx.body.receipt_id();
        assert!(matches!(
            admit_helper(&store, &r_unsbx, &b_unsbx, false, false),
            Err(CasError::CorruptReceipt { ref reason, .. }) if reason.contains("sandboxed=false")
        ));

        // 2. Admit baseline with affine cost (n in [1..1024]): alu = 5*n + 0, mem = 1*n, branch = 3*n.
        let (mut r_base, b_base) = make_app_receipt(
            bid,
            kid1,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 5120, mem: 1024, branch: 3072, mul_div: 0 },
        );
        r_base.body.cost_bound = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0);
        r_base.body.min_n = 1;
        r_base.body.representative_n = 1024;
        r_base.body.representative_cost = r_base.body.cost_bound.eval(1024);
        r_base.receipt_id = r_base.body.receipt_id();
        admit_helper(&store, &r_base, &b_base, false, false).unwrap();

        // Candidate with 3.2x n=1 ALU regression (alu = 3*n + 13 -> n=1 gives 16 > 5, n=1024 gives 3085 < 5120).
        // MUST BE REJECTED under --strict-5d!
        let (mut r_reg, b_reg) = make_app_receipt(
            bid,
            kid1,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 3085, mem: 1024, branch: 2048, mul_div: 0 },
        );
        r_reg.body.cost_bound = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0);
        r_reg.body.min_n = 1;
        r_reg.body.representative_n = 1024;
        r_reg.body.representative_cost = r_reg.body.cost_bound.eval(1024);
        r_reg.receipt_id = r_reg.body.receipt_id();
        assert!(matches!(
            admit_helper(&store, &r_reg, &b_reg, true, true),
            Err(CasError::PromotionRejected {
                verdict: DominanceVerdict::Incomparable,
                ..
            })
        ));

        // 3. Missing `heads/archive/<bid>` triggers RecoveryRequired on gc & resolve, and recover restores it!
        fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();
        assert!(matches!(
            store.gc(false, false),
            Err(CasError::RecoveryRequired { .. })
        ));
        assert!(matches!(
            store.resolve_verified_app_binary(bid, None, kid1),
            Err(CasError::RecoveryRequired { .. })
        ));
        store
            .recover_app_head(bid, r_base.receipt_id, kid1, "restore missing archive", false)
            .expect("recover_app_head must restore missing archive head without --force-rollback");
        assert!(store.head_path(&HeadSlot::Archive(bid)).is_file());
        assert!(store.gc(false, false).is_ok());

        // 4. Stdlib persists StdlibAdmission receipt, checks kernel_id, and triggers RecoveryRequired when missing!
        let mdl = MdlReport {
            lib_name: "GoodLib".to_string(),
            lib_size: 20,
            before_total: 200,
            after_total: 100,
            saved_units: 100,
            spec_count: 2,
        };
        let (_, stdlib_rcpt_id, _) = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "GoodLib",
                    source_bytes: b"theorem ok : True := trivial\n",
                    olean_bytes: b"good_lib_olean_bytes",
                    export_bytes: b"{\"export\":\"good_lib\"}\n",
                    const_names: vec!["GoodLib.ok".into()],
                    deps: Vec::new(),
                    library_size: 20,
                },
                vec![bid],
                &mdl,
                six_kernels,
                kid1,
                false,
                None,
            )
            .unwrap();
        assert!(store.receipt_path(stdlib_rcpt_id).is_file());
        assert!(store.verify_verified_stdlib(kid1).unwrap().is_some());
        assert!(matches!(
            store.verify_verified_stdlib(kid2),
            Err(CasError::KernelIdMismatch { .. })
        ));
        // GC retains the StdlibAdmission receipt while heads/stdlib is healthy.
        let gc_with_stdlib = store.gc(false, false).unwrap();
        assert_eq!(gc_with_stdlib.deleted_receipts, 0);
        assert!(store.receipt_path(stdlib_rcpt_id).is_file());

        // Deleting heads/stdlib triggers RecoveryRequired, and recover_stdlib_head restores it!
        fs::remove_file(store.head_path(&HeadSlot::Stdlib)).unwrap();
        assert!(matches!(
            store.gc(false, false),
            Err(CasError::RecoveryRequired { .. })
        ));
        store
            .recover_stdlib_head(stdlib_rcpt_id, kid1, "restore stdlib", false)
            .expect("recover_stdlib_head must restore missing stdlib head");
        assert!(store.verify_verified_stdlib(kid1).unwrap().is_some());
        assert!(store.gc(false, false).is_ok());

        // 5. Tampering with Stage-1 compiler executable fails SHA-256 check in read_active_unverified_compiler!
        let fake_c = dir.join("stage1_c.sh");
        fs::write(&fake_c, b"#!/bin/sh\nexit 0\n").unwrap();
        let rec = store
            .install_unverified_compiler(&fake_c, Some("stage1_c"))
            .unwrap();
        let installed_bin = store.unverified_compilers_dir().join(rec.sha256.to_hex());
        fs::write(&installed_bin, b"#!/bin/sh\necho TROJAN\n").unwrap();
        assert!(matches!(
            store.read_active_unverified_compiler(),
            Err(CasError::CorruptObject { .. })
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn stage3a_missing_archive_cannot_silently_rollback_healthy_app_head() {
        let (dir, store) = temp_cas();
        let kid = KernelId::new(sha256(b"kernel_s3a_arch"));
        let bid = BehaviorId::new(sha256(b"behavior_s3a_arch"));

        // Genesis r1, then strictly better promotion r2.
        let (r1, b1) = make_app_receipt(
            bid,
            kid,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
        );
        admit_helper(&store, &r1, &b1, false, false).unwrap();

        let (r2, b2) = make_app_receipt(
            bid,
            kid,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
        );
        admit_helper(&store, &r2, &b2, true, false).unwrap();

        let app_head_before = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
        let chain_before = store
            .verify_install_chain(&HeadSlot::App(bid), app_head_before.record_digest)
            .unwrap();
        assert_eq!(chain_before[0].1.target_digest, r2.receipt_id);

        // Delete ONLY heads/archive/<bid>.
        fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();

        // Attempting recover_app_head with older receipt r1 without force_rollback MUST fail!
        let err = store
            .recover_app_head(bid, r1.receipt_id, kid, "sneaky archive rollback", false)
            .expect_err("missing archive must NOT allow silent rollback of healthy app head");
        assert!(
            matches!(err, CasError::InvalidInput(ref msg) if msg.contains("--force-rollback")),
            "unexpected error: {err:?}"
        );
        // App head must be untouched and archive still absent.
        assert_eq!(
            store.read_head(&HeadSlot::App(bid)).unwrap().unwrap(),
            app_head_before
        );
        assert!(!store.head_path(&HeadSlot::Archive(bid)).exists());

        // Recovering with matching current head receipt r2 succeeds and rebuilds ONLY archive!
        store
            .recover_app_head(bid, r2.receipt_id, kid, "rebuild archive only", false)
            .expect("recover_app_head matching healthy app head must rebuild archive");
        let app_head_after = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
        assert_eq!(
            app_head_after, app_head_before,
            "heads/app/<bid> must NOT be rewritten when rebuilding missing archive"
        );
        assert!(store.head_path(&HeadSlot::Archive(bid)).is_file());
        assert!(store.gc(false, false).is_ok());

        // With force_rollback=true, explicit rollback is still permitted even when archive is missing.
        fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();
        store
            .recover_app_head(bid, r1.receipt_id, kid, "explicit forced rollback", true)
            .expect("recover_app_head with force_rollback=true must allow rollback");
        assert_eq!(
            store
                .resolve_verified_app_binary(bid, None, kid)
                .unwrap()
                .receipt
                .receipt_id,
            r1.receipt_id
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn phase2_multi_module_stdlib_dag_gc_tamper_and_composition_style() {
        let (dir, store) = temp_cas();
        let kid = KernelId::new(sha256(b"kernel_dag_v2"));
        let bid1 = BehaviorId::new(sha256(b"bid_dag_1"));
        let bid2 = BehaviorId::new(sha256(b"bid_dag_2"));
        let six_kernels = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ];

        // 1. Install base stdlib module BaseLib.
        let mdl1 = MdlReport {
            lib_name: "BaseLib".to_string(),
            lib_size: 25,
            before_total: 200,
            after_total: 120,
            saved_units: 80,
            spec_count: 2,
        };
        let (rec1, _rcpt1, man1) = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "BaseLib",
                    source_bytes: b"theorem base_thm : True := trivial\n",
                    olean_bytes: b"BASE_LIB_OLEAN_V1",
                    export_bytes: b"{\"mod\":\"BaseLib\"}\n",
                    const_names: vec!["BaseLib.base_thm".into()],
                    deps: Vec::new(),
                    library_size: 25,
                },
                vec![bid1],
                &mdl1,
                six_kernels.clone(),
                kid,
                false,
                None,
            )
            .unwrap();
        assert_eq!(man1.modules.len(), 1);

        // 2. Append dependent module DerivedLib depending on BaseLib (topological order preserved).
        let mdl2 = MdlReport {
            lib_name: "DerivedLib".to_string(),
            lib_size: 30,
            before_total: 250,
            after_total: 140,
            saved_units: 110,
            spec_count: 2,
        };
        let (rec2, _rcpt2, man2) = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "DerivedLib",
                    source_bytes: b"import BaseLib\ntheorem derived_thm : True := BaseLib.base_thm\n",
                    olean_bytes: b"DERIVED_LIB_OLEAN_V1",
                    export_bytes: b"{\"mod\":\"DerivedLib\"}\n",
                    const_names: vec!["DerivedLib.derived_thm".into()],
                    deps: vec!["BaseLib".into()],
                    library_size: 30,
                },
                vec![bid2],
                &mdl2,
                six_kernels.clone(),
                kid,
                true,
                Some(rec1),
            )
            .unwrap();
        assert_eq!(man2.modules.len(), 2);
        assert_eq!(man2.modules[0].module_name, "BaseLib");
        assert_eq!(man2.modules[1].module_name, "DerivedLib");
        assert_eq!(man2.modules[1].deps, vec!["BaseLib".to_string()]);

        // Duplicate module append is rejected!
        let dup_err = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "BaseLib",
                    source_bytes: b"theorem base_thm2 : True := trivial\n",
                    olean_bytes: b"DUP",
                    export_bytes: b"{}\n",
                    const_names: vec!["BaseLib.base_thm2".into()],
                    deps: Vec::new(),
                    library_size: 10,
                },
                vec![bid1],
                &mdl1,
                six_kernels.clone(),
                kid,
                true,
                Some(rec2),
            )
            .expect_err("duplicate stdlib module name must be rejected");
        assert!(dup_err.to_string().contains("already contains module"));

        // Missing dependency in DAG is rejected!
        let bad_dep_err = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "OrphanDepLib",
                    source_bytes: b"theorem x : True := trivial\n",
                    olean_bytes: b"ORPHAN",
                    export_bytes: b"{}\n",
                    const_names: vec!["OrphanDepLib.x".into()],
                    deps: vec!["NonExistentParent".into()],
                    library_size: 10,
                },
                vec![bid1],
                &mdl2,
                six_kernels,
                kid,
                true,
                Some(rec2),
            )
            .expect_err("missing dependency in stdlib DAG must be rejected");
        assert!(bad_dep_err.to_string().contains("DAG violation"));

        // 3. GC retains ALL 3 blob digests (source, olean, export) for BOTH BaseLib and DerivedLib!
        let garbage = store.put_verified_object(b"unreferenced garbage").unwrap();
        let gc_rep = store.gc(false, false).unwrap();
        assert_eq!(gc_rep.deleted_objects, 1);
        assert!(store.get_verified_object(garbage).is_err());

        let verified = store.verify_verified_stdlib(kid).unwrap().unwrap();
        assert_eq!(verified.modules.len(), 2);
        assert_eq!(verified.modules[0].olean_bytes, b"BASE_LIB_OLEAN_V1");
        assert_eq!(verified.modules[1].olean_bytes, b"DERIVED_LIB_OLEAN_V1");

        // 4. Tampering with DerivedLib's `.olean` blob fails closed in `verify_verified_stdlib`!
        let olean_path = store.object_path(verified.modules[1].entry.olean_digest);
        let orig_olean = fs::read(&olean_path).unwrap();
        fs::write(&olean_path, b"TAMPERED_OLEAN").unwrap();
        assert!(matches!(
            store.verify_verified_stdlib(kid),
            Err(CasError::CorruptObject { .. })
        ));
        fs::write(&olean_path, &orig_olean).unwrap();
        assert!(store.verify_verified_stdlib(kid).is_ok());

        // 5. CompositionStyle round-trips in ReceiptBody & MAP-Elites cells!
        let (mut r_mod, b_mod) = make_app_receipt(
            bid1,
            kid,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
        );
        r_mod.body.composition_style = CompositionStyle::Modular;
        r_mod.body.niche =
            classify_rv64_niche(&[0x0010_0513, 0x0000_8067], false, CompositionStyle::Modular);
        r_mod.receipt_id = r_mod.body.receipt_id();
        admit_helper(&store, &r_mod, &b_mod, false, false).unwrap();

        let (mut r_fus, b_fus) = make_app_receipt(
            bid1,
            kid,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
        );
        r_fus.body.composition_style = CompositionStyle::Fused;
        r_fus.body.niche =
            classify_rv64_niche(&[0x0020_0513, 0x0000_8067], false, CompositionStyle::Fused);
        r_fus.receipt_id = r_fus.body.receipt_id();
        admit_helper(&store, &r_fus, &b_fus, true, false).unwrap();

        let resolved = store.resolve_verified_app_binary(bid1, None, kid).unwrap();
        assert_eq!(resolved.receipt.body.composition_style, CompositionStyle::Fused);
        let (_, arch) = store.read_archive(bid1).unwrap().unwrap();
        assert_eq!(arch.cells.len(), 2, "Modular and Fused must occupy distinct archive cells");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn audit_h3_bare_relative_atomic_write_subprocess_entry() {
        if std::env::var_os("WRELA_CAS_BARE_REL_ATOMIC_TEST").is_none() {
            return;
        }
        atomic_write(Path::new("bare_state.json"), b"{\"ok\":true}\n")
            .expect("atomic_write must succeed for bare relative filename");
    }

    #[test]
    fn audit_h3_m6_m8_l10_bare_relative_toctou_archive_bound_and_checker_obj() {
        use std::process::Command;

        let (dir, store) = temp_cas();
        let kid = KernelId::new(sha256(b"kernel_audit_cas"));
        let bid = BehaviorId::new(sha256(b"bid_audit_cas"));
        let six_kernels = vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ];

        // 1. HIGH #3: Bare relative path (`atomic_write(Path::new("bare_state.json"), ...)`)
        //    tested in an isolated child process with cwd = temp subdir.
        let rel_dir = dir.join("bare_rel_cwd");
        fs::create_dir_all(&rel_dir).unwrap();
        let status = Command::new(std::env::current_exe().unwrap())
            .current_dir(&rel_dir)
            .env("WRELA_CAS_BARE_REL_ATOMIC_TEST", "1")
            .args([
                "--exact",
                "cas::tests::audit_h3_bare_relative_atomic_write_subprocess_entry",
                "--nocapture",
            ])
            .status()
            .expect("spawn bare relative atomic_write subprocess");
        assert!(status.success(), "bare relative atomic_write subprocess failed");
        assert_eq!(
            fs::read_to_string(rel_dir.join("bare_state.json")).unwrap(),
            "{\"ok\":true}\n"
        );

        // 2. MEDIUM #6: TOCTOU race on heads/stdlib during --append fails closed on stale parent!
        let mdl1 = MdlReport {
            lib_name: "LibA".to_string(),
            lib_size: 20,
            before_total: 200,
            after_total: 100,
            saved_units: 100,
            spec_count: 2,
        };
        let (rec1, _, _) = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "LibA",
                    source_bytes: b"theorem a : True := trivial\n",
                    olean_bytes: b"LIBA_OLEAN",
                    export_bytes: b"{\"mod\":\"LibA\"}\n",
                    const_names: vec!["LibA.a".into()],
                    deps: Vec::new(),
                    library_size: 20,
                },
                vec![bid],
                &mdl1,
                six_kernels.clone(),
                kid,
                true,
                None,
            )
            .unwrap();
        // Passing stale `expected_parent_record = None` when `rec1` already exists MUST fail!
        let toctou_none = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "LibB",
                    source_bytes: b"theorem b : True := trivial\n",
                    olean_bytes: b"LIBB_OLEAN",
                    export_bytes: b"{\"mod\":\"LibB\"}\n",
                    const_names: vec!["LibB.b".into()],
                    deps: Vec::new(),
                    library_size: 20,
                },
                vec![bid],
                &mdl1,
                six_kernels.clone(),
                kid,
                true,
                None,
            )
            .expect_err("stale None expected_parent_record must fail closed");
        assert!(toctou_none.to_string().contains("concurrent modification"));

        let (_rec2, _, _) = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "LibB",
                    source_bytes: b"theorem b : True := trivial\n",
                    olean_bytes: b"LIBB_OLEAN",
                    export_bytes: b"{\"mod\":\"LibB\"}\n",
                    const_names: vec!["LibB.b".into()],
                    deps: Vec::new(),
                    library_size: 20,
                },
                vec![bid],
                &mdl1,
                six_kernels.clone(),
                kid,
                true,
                Some(rec1),
            )
            .unwrap();
        // Passing stale `Some(rec1)` after `rec2` landed MUST fail!
        let toctou_stale = store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "LibC",
                    source_bytes: b"theorem c : True := trivial\n",
                    olean_bytes: b"LIBC_OLEAN",
                    export_bytes: b"{\"mod\":\"LibC\"}\n",
                    const_names: vec!["LibC.c".into()],
                    deps: Vec::new(),
                    library_size: 20,
                },
                vec![bid],
                &mdl1,
                six_kernels.clone(),
                kid,
                true,
                Some(rec1),
            )
            .expect_err("stale Some(rec1) expected_parent_record must fail closed");
        assert!(toctou_stale.to_string().contains("concurrent modification"));

        // 3. MEDIUM #8: Archive persisted by `admit_verified_app` blocks n=1 regressions!
        let (mut r_base, b_base) = make_app_receipt(
            bid,
            kid,
            &[0x0010_0513, 0x0000_8067],
            CostVec { alu: 5120, mem: 1024, branch: 3072, mul_div: 0 },
        );
        r_base.body.cost_bound = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0);
        r_base.body.min_n = 1;
        r_base.body.representative_n = 1024;
        r_base.body.representative_cost = r_base.body.cost_bound.eval(1024);
        r_base.receipt_id = r_base.body.receipt_id();
        admit_helper(&store, &r_base, &b_base, false, false).unwrap();

        let (mut r_reg, b_reg) = make_app_receipt(
            bid,
            kid,
            &[0x0020_0513, 0x0000_8067],
            CostVec { alu: 3085, mem: 1024, branch: 2048, mul_div: 0 },
        );
        r_reg.body.cost_bound = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0);
        r_reg.body.min_n = 1;
        r_reg.body.representative_n = 1024;
        r_reg.body.representative_cost = r_reg.body.cost_bound.eval(1024);
        r_reg.receipt_id = r_reg.body.receipt_id();
        let out_reg = admit_helper(&store, &r_reg, &b_reg, false, false).unwrap();
        assert_eq!(
            out_reg.archive_outcome,
            ArchiveInsertOutcome::KeptExisting,
            "n=1 regression must NOT replace MAP-Elites cell even when n=1024 improves"
        );
        let (_, arch) = store.read_archive(bid).unwrap().unwrap();
        assert_eq!(arch.cells[&r_base.body.niche].receipt_id, r_base.receipt_id);
        assert_eq!(arch.cells[&r_base.body.niche].min_n, 1);
        assert_eq!(arch.cells[&r_base.body.niche].max_n, 1024);
        assert_eq!(arch.pareto.len(), 2);

        // 4. LOW #10d: `verify_checker_head` verifies canonical receipt object in verified/objects/!
        let chk_bytes = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
        let chk_dig = sha256(&chk_bytes);
        let chk_rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: chk_dig,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
                code_bytes: chk_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(
                    &[0x0000_0513, 0x0000_8067],
                    false,
                    CompositionStyle::Standalone,
                ),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels,
            },
            ReceiptTelemetry::now(1),
        );
        store
            .admit_verified_checker(&chk_rcpt, &[chk_bytes.as_slice()])
            .unwrap();
        assert!(store.verify_checker_head(chk_dig, kid).is_ok());

        let chk_obj_path = store.object_path(chk_rcpt.receipt_id);
        let orig_chk_obj = fs::read(&chk_obj_path).unwrap();
        fs::remove_file(&chk_obj_path).unwrap();
        assert!(matches!(
            store.verify_checker_head(chk_dig, kid),
            Err(CasError::NotFound { .. })
        ));
        fs::write(&chk_obj_path, b"TAMPERED_CHECKER_RECEIPT_OBJ").unwrap();
        assert!(matches!(
            store.verify_checker_head(chk_dig, kid),
            Err(CasError::CorruptObject { .. })
        ));
        fs::write(&chk_obj_path, &orig_chk_obj).unwrap();
        assert!(store.verify_checker_head(chk_dig, kid).is_ok());

        let _ = fs::remove_dir_all(&dir);
    }
}
