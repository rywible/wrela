//! Tier 2A Hygienic Authoring Frontend & Deterministic Expander (`authoring_v4.rs`).
//!
//! Parses Wrela v4 authoring syntax (hygienic templates & compile-time `const` parameters,
//! predicate refinements & dependent bounds, derived views & multi-key ordered views,
//! bounded comprehensions, grouping & relational algebra, declarative `best` selection &
//! rational approximation, closed frames, conservation, monotonicity, assumptions, release
//! projections, and pinned imports), hygienically expands and lowers them into normalized
//! Canonical v4 (`wrela/GRAMMAR_V4.md`), and emits:
//!   - `canonical_source` (verified by `canonical_v4::parse_canonical_v4`),
//!   - canonical `WRL4BEH\0` and `WRL4DEP\0` TLVs + `BehaviorId` (`wrela.behavior.v4`) & `DeployId` (`wrela.deploy.v4`),
//!   - deterministic `source_map`,
//!   - immutable `import_lock` (raw source SHA-256 + Tier-0A-matching semantic digest),
//!   - linearly checkable `ElaborationWitness` (`schema_version: "wrela.elab_witness.v1"`),
//!   - structured `ObligationSummary`,
//!   - explicit authority flags: `source_authority = "canonical_only"`, `authored_certified = false`.
//!
//! Strictly Tier 2A (zero soundness trust; excluded from `core_kernel_id`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::Path;

use crate::canonical_v4::{
    CANON_V4_CHECKER_VERSION, CANON_V4_MAX_BYTES, CANON_V4_MAX_DEPTH,
    CANON_V4_MAX_EFFECTS_PER_STEP, CANON_V4_MAX_IDENT_LEN, CANON_V4_MAX_LIST_LEN,
    CANON_V4_MAX_STR_LEN, CANON_V4_TLV_VERSION, CANONICAL_ONLY_AUTHORITY, CanonV4Behavior,
    CanonV4BiRel, CanonV4BinOp, CanonV4Bundle, CanonV4Child, CanonV4Compose, CanonV4Deploy,
    CanonV4Durability, CanonV4EffectCall, CanonV4Expr, CanonV4Handler, CanonV4MemoryMode,
    CanonV4Param, CanonV4Pure, CanonV4QuantKind, CanonV4Release, CanonV4Route, CanonV4SpecError,
    CanonV4StateField, CanonV4StepBudget, CanonV4TiePolicy, CanonV4Transition, CanonV4Type,
    CanonV4UnOp, SPEC_VERSION_CANONICAL_V4, compute_behavior_id_v4, compute_deploy_id_v4,
    encode_beh_v4_tlv, encode_dep_v4_tlv, is_canonical_v4_source, parse_canonical_v4,
};
use crate::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

/// Frozen ambient `wrela/defaults.wrela` embedded as fallback when running outside a checkout.
pub const EMBEDDED_DEFAULTS_WRELA: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

pub const ELAB_WITNESS_SCHEMA_VERSION: &str = "wrela.elab_witness.v1";
pub const ELAB_WITNESS_DIGEST_DOMAIN: &str = "wrela.elab_witness_digest.v1";
pub const SPEC_STDLIB_SEMANTIC_DOMAIN: &str = "wrela.spec_stdlib_semantic.v1";

pub const MAX_TEMPLATE_DEPTH: usize = 32;
pub const MAX_INSTANTIATIONS: usize = 64;
pub const MAX_EXPANDED_BYTES: usize = CANON_V4_MAX_BYTES;
pub const MAX_AUTHORING_PARSE_DEPTH: usize = CANON_V4_MAX_DEPTH;

const FORBIDDEN_FLOAT_WORDS: &[&[u8]] = &[
    b"NaN",
    b"nan",
    b"NAN",
    b"inf",
    b"Inf",
    b"INF",
    b"Infinity",
    b"f32",
    b"f64",
    b"F32",
    b"F64",
    b"float",
    b"double",
];

// ============================================================================
// Spans & Errors
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct AuthoringSpan {
    pub line: usize,
    pub col: usize,
    pub start: usize,
    pub end: usize,
}

impl AuthoringSpan {
    pub const fn new(line: usize, col: usize, start: usize, end: usize) -> Self {
        Self {
            line,
            col,
            start,
            end,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuthoringError {
    Oversize {
        label: &'static str,
        actual: usize,
        limit: usize,
    },
    Lex {
        span: AuthoringSpan,
        message: String,
    },
    Parse {
        span: AuthoringSpan,
        message: String,
    },
    CircularTemplate {
        cycle: Vec<String>,
        span: AuthoringSpan,
    },
    CaptureViolation {
        name: String,
        binder: String,
        span: AuthoringSpan,
        message: String,
    },
    UninstantiatedBound {
        name: String,
        span: AuthoringSpan,
        message: String,
    },
    NonConstTemplateArg {
        template: String,
        param: String,
        span: AuthoringSpan,
        message: String,
    },
    RunawayExpansion {
        kind: &'static str,
        actual: usize,
        limit: usize,
        span: AuthoringSpan,
    },
    AmbiguousEmptyObjective {
        span: AuthoringSpan,
        message: String,
    },
    AmbiguousTiePolicy {
        span: AuthoringSpan,
        message: String,
    },
    ImportError {
        package: String,
        span: AuthoringSpan,
        message: String,
    },
    ScopeError {
        span: AuthoringSpan,
        message: String,
    },
    Semantic {
        span: AuthoringSpan,
        message: String,
    },
    CanonicalCheck(CanonV4SpecError),
}

impl fmt::Display for AuthoringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Oversize {
                label,
                actual,
                limit,
            } => write!(
                f,
                "authoring {label} exceeds cap ({actual} > {limit} bytes)"
            ),
            Self::Lex { span, message } => {
                write!(f, "lex error at {}:{}: {message}", span.line, span.col)
            }
            Self::Parse { span, message } => {
                write!(f, "parse error at {}:{}: {message}", span.line, span.col)
            }
            Self::CircularTemplate { cycle, span } => write!(
                f,
                "circular template instantiation at {}:{}: {}",
                span.line,
                span.col,
                cycle.join(" -> ")
            ),
            Self::CaptureViolation {
                name,
                binder,
                span,
                message,
            } => write!(
                f,
                "hygiene capture violation at {}:{} (ref '{name}', internal binder '{binder}'): {message}",
                span.line, span.col
            ),
            Self::UninstantiatedBound {
                name,
                span,
                message,
            } => write!(
                f,
                "uninstantiated type/const bound '{name}' at {}:{}: {message}",
                span.line, span.col
            ),
            Self::NonConstTemplateArg {
                template,
                param,
                span,
                message,
            } => write!(
                f,
                "non-const/executable argument for template '{template}' parameter '{param}' at {}:{}: {message}",
                span.line, span.col
            ),
            Self::RunawayExpansion {
                kind,
                actual,
                limit,
                span,
            } => write!(
                f,
                "runaway expansion ({kind}) at {}:{}: {actual} exceeds limit {limit}",
                span.line, span.col
            ),
            Self::AmbiguousEmptyObjective { span, message } => write!(
                f,
                "ambiguous empty objective in `best` at {}:{}: {message}",
                span.line, span.col
            ),
            Self::AmbiguousTiePolicy { span, message } => write!(
                f,
                "ambiguous tie policy in `order by` at {}:{}: {message}",
                span.line, span.col
            ),
            Self::ImportError {
                package,
                span,
                message,
            } => write!(
                f,
                "import error for '{package}' at {}:{}: {message}",
                span.line, span.col
            ),
            Self::ScopeError { span, message } => {
                write!(f, "scope error at {}:{}: {message}", span.line, span.col)
            }
            Self::Semantic { span, message } => {
                write!(f, "semantic error at {}:{}: {message}", span.line, span.col)
            }
            Self::CanonicalCheck(e) => write!(f, "internal canonical v4 validation failed: {e}"),
        }
    }
}

impl std::error::Error for AuthoringError {}

// ============================================================================
// Public Expansion Options & Output Bundle
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InMemoryPackage {
    pub package_name: String,
    pub version: String,
    pub source_bytes: Vec<u8>,
    pub deps: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ExpandOptions<'a> {
    pub stdlib_dir: Option<&'a Path>,
    pub defaults_bytes: Option<&'a [u8]>,
    pub explicit_packages: BTreeMap<String, InMemoryPackage>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceMapEntry {
    pub canonical_line: usize,
    pub canonical_item: String,
    pub authored_span: AuthoringSpan,
    pub instantiation_stack: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportLockEntry {
    pub requested_name: String,
    pub package_name: String,
    pub version: String,
    pub raw_source_sha256: Digest,
    pub semantic_digest: Digest,
    pub deps: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElabTemplateArg {
    Ty(CanonV4Type),
    Const(u64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstantiationRecord {
    pub template_name: String,
    pub alias_name: String,
    pub args: Vec<String>,
    pub typed_args: Vec<ElabTemplateArg>,
    pub authored_span: AuthoringSpan,
    pub depth: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElaborationStep {
    pub step_index: usize,
    pub rule: String,
    pub detail: String,
    pub authored_span: AuthoringSpan,
    pub instantiation_stack: Vec<String>,
    pub before_fragment: String,
    pub after_fragment: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElaborationWitness {
    pub schema_version: &'static str,
    pub authored_source_sha256: Digest,
    pub authored_source_bytes_len: usize,
    pub import_lock: Vec<ImportLockEntry>,
    pub instantiations: Vec<InstantiationRecord>,
    pub steps: Vec<ElaborationStep>,
    pub canonical_source_sha256: Digest,
    pub behavior_tlv_sha256: Digest,
    pub deploy_tlv_sha256: Digest,
    pub witness_digest: Digest,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ObligationSummary {
    pub accepted_domain: Vec<String>,
    pub rejected_domain: Vec<String>,
    pub exposed_choices: Vec<String>,
    pub emitted_effects: Vec<String>,
    pub env_assumptions: Vec<String>,
    pub required_proofs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpandedSpec {
    pub name: String,
    pub kind: &'static str,
    pub spec_version: &'static str,
    pub source_authority: &'static str,
    pub authored_certified: bool,
    pub checker_version: u64,
    pub tlv_version: u64,
    pub canonical_source: String,
    pub behavior_tlv: Vec<u8>,
    pub deploy_tlv: Vec<u8>,
    pub behavior_id: BehaviorId,
    pub deploy_id: DeployId,
    pub source_map: Vec<SourceMapEntry>,
    pub import_lock: Vec<ImportLockEntry>,
    pub import_pins: Vec<(String, Vec<u8>)>,
    pub derivation: ElaborationWitness,
    pub obligations: ObligationSummary,
}

impl ExpandedSpec {
    /// Linearly verifies internal witness hash and step-index consistency.
    pub fn verify_witness_consistency(&self) -> Result<(), AuthoringError> {
        let w = &self.derivation;
        if w.schema_version != ELAB_WITNESS_SCHEMA_VERSION {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: format!("unexpected witness schema_version '{}'", w.schema_version),
            });
        }
        if w.canonical_source_sha256 != sha256(self.canonical_source.as_bytes()) {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: "witness canonical_source_sha256 mismatch".into(),
            });
        }
        if w.behavior_tlv_sha256 != sha256(&self.behavior_tlv) {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: "witness behavior_tlv_sha256 mismatch".into(),
            });
        }
        if w.deploy_tlv_sha256 != sha256(&self.deploy_tlv) {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: "witness deploy_tlv_sha256 mismatch".into(),
            });
        }
        for (idx, step) in w.steps.iter().enumerate() {
            if step.step_index != idx {
                return Err(AuthoringError::Semantic {
                    span: step.authored_span,
                    message: format!(
                        "non-monotonic witness step_index {} at position {idx}",
                        step.step_index
                    ),
                });
            }
        }
        let recomputed = compute_witness_digest(
            w.authored_source_sha256,
            w.authored_source_bytes_len,
            &w.import_lock,
            &w.instantiations,
            &w.steps,
            w.canonical_source_sha256,
            w.behavior_tlv_sha256,
            w.deploy_tlv_sha256,
        );
        if recomputed != w.witness_digest {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: "witness_digest recomputation mismatch".into(),
            });
        }
        Ok(())
    }

    pub fn source_map_json(&self) -> String {
        let mut buf = String::new();
        buf.push_str("[\n");
        for (i, e) in self.source_map.iter().enumerate() {
            if i > 0 {
                buf.push_str(",\n");
            }
            buf.push_str("  {\n");
            buf.push_str(&format!("    \"canonical_line\": {},\n", e.canonical_line));
            buf.push_str(&format!(
                "    \"canonical_item\": {},\n",
                json_escape(&e.canonical_item)
            ));
            buf.push_str("    \"authored_span\": ");
            push_span_json(&mut buf, e.authored_span);
            buf.push_str(",\n    \"instantiation_stack\": ");
            push_str_array_json(&mut buf, &e.instantiation_stack);
            buf.push_str("\n  }");
        }
        buf.push_str("\n]\n");
        buf
    }

    pub fn import_lock_json(&self) -> String {
        import_lock_to_json(&self.import_lock)
    }

    pub fn derivation_json(&self) -> String {
        derivation_to_json(&self.derivation)
    }

    pub fn obligations_json(&self) -> String {
        obligations_to_json(&self.obligations)
    }

    /// Computes the deterministic `wrela.import_lock.v1` digest (matching Tier 0A `cmd_admit_v4`)
    /// over sorted `(package_name, raw_source_sha256, semantic_digest)`.
    pub fn import_lock_digest(&self) -> Digest {
        let mut entries: Vec<(&str, Digest, Digest)> = self
            .import_lock
            .iter()
            .map(|e| {
                (
                    e.package_name.as_str(),
                    e.raw_source_sha256,
                    e.semantic_digest,
                )
            })
            .collect();
        entries.sort_by(|a, b| a.0.cmp(b.0));
        let mut h = Hasher::new();
        h.update_domain("wrela.import_lock.v1");
        h.update(&(entries.len() as u64).to_le_bytes());
        for (pkg, raw_d, sem_d) in entries {
            h.update_len_prefixed(pkg.as_bytes());
            h.update_len_prefixed(raw_d.as_bytes());
            h.update_len_prefixed(sem_d.as_bytes());
        }
        h.finalize()
    }

    /// Emits a deterministic authored-certification `Challenge.lean` binding raw `authoredBytes`,
    /// raw `importPins`, `canonBytes`, `behTlv`, `depTlv`, `elabWitness`, and the constitutional
    /// theorem `authored_elaboration_sound : WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound ...`.
    pub fn emit_authored_challenge_lean(
        &self,
        authored_bytes: &[u8],
        words: &[u32],
        cost: &crate::CostBound,
        min_n: u64,
        max_n: u64,
    ) -> Result<String, AuthoringError> {
        use crate::canonical_v4::{emit_v4_behavior_lean, emit_v4_deploy_lean, emit_v4_type_lean};
        if words.is_empty() || words.len() > crate::MAX_PROGRAM_WORDS {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: format!(
                    "candidate binary length ({} words) outside 1..={}",
                    words.len(),
                    crate::MAX_PROGRAM_WORDS
                ),
            });
        }
        if !cost.is_valid() {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: "candidate CostBound has zero linear denominator".into(),
            });
        }
        let bundle = parse_canonical_v4(self.canonical_source.as_bytes())
            .map_err(AuthoringError::CanonicalCheck)?;
        let Some(ref dep) = bundle.deploy else {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: "authored RV64 Challenge.lean requires a `deploy { ... }` block".into(),
            });
        };
        let (req_min, req_max) = bundle.behavior.size_range();
        if min_n > max_n || min_n > req_min || max_n < req_max {
            return Err(AuthoringError::Semantic {
                span: AuthoringSpan::default(),
                message: format!(
                    "size range ({min_n}..={max_n}) does not cover required behavior size range ({req_min}..={req_max})"
                ),
            });
        }
        fn lean_str_lit(s: &str) -> String {
            let mut out = String::with_capacity(s.len() + 2);
            out.push('"');
            for b in s.bytes() {
                match b {
                    b'\\' => out.push_str("\\\\"),
                    b'"' => out.push_str("\\\""),
                    b'\n' => out.push_str("\\n"),
                    b'\r' => out.push_str("\\r"),
                    b'\t' => out.push_str("\\t"),
                    c => out.push(c as char),
                }
            }
            out.push('"');
            out
        }
        fn emit_lean_bytes(bs: &[u8], prefer_ascii: bool) -> String {
            if prefer_ascii
                && bs
                    .iter()
                    .all(|&b| matches!(b, b'\n' | b'\r' | b'\t' | 0x20..=0x7E))
            {
                let s = std::str::from_utf8(bs).unwrap_or("");
                format!("WrelaCore.Grammar.asciiBytes {}", lean_str_lit(s))
            } else {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut hex = String::with_capacity(bs.len() * 2);
                for &b in bs {
                    hex.push(HEX[(b >> 4) as usize] as char);
                    hex.push(HEX[(b & 0x0f) as usize] as char);
                }
                format!("WrelaCore.Core.ElaborationWitness.hexBytes \"{hex}\"")
            }
        }

        let beh_lean = emit_v4_behavior_lean(&bundle.behavior);
        let dep_lean = emit_v4_deploy_lean(dep);
        let authored_lean = emit_lean_bytes(authored_bytes, true);
        let canon_lean = emit_lean_bytes(self.canonical_source.as_bytes(), true);
        let beh_tlv_lean = emit_lean_bytes(&self.behavior_tlv, false);
        let dep_tlv_lean = emit_lean_bytes(&self.deploy_tlv, false);
        let pins_lean = {
            let items: Vec<String> = self
                .import_pins
                .iter()
                .map(|(pkg, raw)| {
                    format!("({}, {})", lean_str_lit(pkg), emit_lean_bytes(raw, true))
                })
                .collect();
            format!("[{}]", items.join(", "))
        };
        let mut pin_by_pkg: BTreeMap<&str, &[u8]> = BTreeMap::new();
        for (pkg, raw) in &self.import_pins {
            pin_by_pkg.insert(pkg.as_str(), raw.as_slice());
        }
        let witness_imports_lean = {
            let mut items = Vec::with_capacity(self.import_lock.len());
            for entry in &self.import_lock {
                let raw = pin_by_pkg
                    .get(entry.package_name.as_str())
                    .copied()
                    .ok_or_else(|| AuthoringError::Semantic {
                        span: AuthoringSpan::default(),
                        message: format!(
                            "missing raw import pin bytes for '{}'",
                            entry.package_name
                        ),
                    })?;
                let deps_s = entry
                    .deps
                    .iter()
                    .map(|d| lean_str_lit(d))
                    .collect::<Vec<_>>()
                    .join(", ");
                items.push(format!(
                    "{{ pkgName := {}, rawBytes := {}, deps := [{deps_s}] }}",
                    lean_str_lit(&entry.package_name),
                    emit_lean_bytes(raw, true)
                ));
            }
            format!("[{}]", items.join(", "))
        };

        let mut witness_steps: Vec<String> = Vec::new();
        let decl_kind = if self.derivation.instantiations.is_empty() {
            self.kind
        } else {
            "template_inst"
        };
        witness_steps.push(format!(
            "WrelaCore.Core.ElaborationWitness.ElabStep.parseAuthored {} {}",
            lean_str_lit(&self.name),
            lean_str_lit(decl_kind)
        ));
        for entry in &self.import_lock {
            let raw = pin_by_pkg
                .get(entry.package_name.as_str())
                .copied()
                .ok_or_else(|| AuthoringError::Semantic {
                    span: AuthoringSpan::default(),
                    message: format!("missing raw import pin bytes for '{}'", entry.package_name),
                })?;
            let toks =
                tokenize_spec_package_semantic(raw).map_err(|e| AuthoringError::ImportError {
                    package: entry.package_name.clone(),
                    span: AuthoringSpan::default(),
                    message: e,
                })?;
            let toks_s = toks
                .iter()
                .map(|t| emit_lean_bytes(t, true))
                .collect::<Vec<_>>()
                .join(", ");
            witness_steps.push(format!(
                "WrelaCore.Core.ElaborationWitness.ElabStep.resolveImport {} {} [{toks_s}]",
                lean_str_lit(&entry.requested_name),
                lean_str_lit(&entry.package_name)
            ));
        }
        for inst in &self.derivation.instantiations {
            let args_s = inst
                .typed_args
                .iter()
                .map(|a| match a {
                    ElabTemplateArg::Ty(cty) => format!(
                        "WrelaCore.Core.ElaborationWitness.ElabTemplateArg.tyArg {}",
                        emit_v4_type_lean(cty)
                    ),
                    ElabTemplateArg::Const(v) => {
                        format!("WrelaCore.Core.ElaborationWitness.ElabTemplateArg.constArg {v}")
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            witness_steps.push(format!(
                "WrelaCore.Core.ElaborationWitness.ElabStep.instantiateTemplate {} {} [{args_s}] {} []",
                lean_str_lit(&inst.template_name),
                lean_str_lit(&inst.alias_name),
                inst.depth
            ));
        }
        witness_steps.push(
            "WrelaCore.Core.ElaborationWitness.ElabStep.emitCanonical canonicalBehavior (some canonicalDeploy)".to_string(),
        );

        let words_list = words
            .iter()
            .map(|w| format!("0x{w:08x}#32"))
            .collect::<Vec<_>>()
            .join(", ");
        let cost_lit = cost.to_lean_literal();

        Ok(format!(
            concat!(
                "import WrelaCore.Core.CanonicalV4\n",
                "import WrelaCore.Core.ElaborationWitness\n\n",
                "def canonicalBehavior : WrelaCore.Core.CanonicalV4.CanonV4Behavior :=\n",
                "  {beh_lean}\n\n",
                "def canonicalDeploy : WrelaCore.Core.CanonicalV4.CanonV4Deploy :=\n",
                "  {dep_lean}\n\n",
                "def authoredBytes : List UInt8 :=\n",
                "  {authored_lean}\n\n",
                "def importPins : List (String × List UInt8) :=\n",
                "  {pins_lean}\n\n",
                "def canonBytes : List UInt8 :=\n",
                "  {canon_lean}\n\n",
                "def behTlv : List UInt8 :=\n",
                "  {beh_tlv_lean}\n\n",
                "def depTlv : List UInt8 :=\n",
                "  {dep_tlv_lean}\n\n",
                "def elabWitness : WrelaCore.Core.ElaborationWitness.ElabWitness :=\n",
                "  {{ schemaVersion := {schema_ver}, imports := {witness_imports_lean}, steps := [{steps_s}] }}\n\n",
                "def candidateWords : List (BitVec 32) := sorry\n\n",
                "def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n",
                "theorem candidate_words_exact :\n",
                "    candidateWords = [{words_list}] := sorry\n\n",
                "theorem candidate_cost_exact :\n",
                "    candidateCostBound = {cost_lit} := sorry\n\n",
                "theorem candidate_total_correct :\n",
                "    WrelaCore.Core.CanonicalV4.TotalCorrectV4Rv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound [] := sorry\n\n",
                "theorem candidate_budget_ok :\n",
                "    WrelaCore.Core.CanonicalV4.WithinBudgetV4Rv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound {min_n} {max_n} [] := sorry\n\n",
                "theorem spec_non_vacuous :\n",
                "    WrelaCore.Core.CanonicalV4.NonVacuousV4 canonicalBehavior [] := sorry\n\n",
                "theorem authored_elaboration_sound :\n",
                "    WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound authoredBytes importPins canonBytes behTlv depTlv elabWitness := sorry\n",
            ),
            beh_lean = beh_lean,
            dep_lean = dep_lean,
            authored_lean = authored_lean,
            pins_lean = pins_lean,
            canon_lean = canon_lean,
            beh_tlv_lean = beh_tlv_lean,
            dep_tlv_lean = dep_tlv_lean,
            witness_imports_lean = witness_imports_lean,
            words_list = words_list,
            cost_lit = cost_lit,
            min_n = min_n,
            max_n = max_n,
            schema_ver = lean_str_lit(ELAB_WITNESS_SCHEMA_VERSION),
            steps_s = witness_steps.join(", ")
        ))
    }

    pub fn summary_json(&self) -> String {
        let mut buf = String::new();
        buf.push_str("{\n");
        buf.push_str(&format!("  \"name\": {},\n", json_escape(&self.name)));
        buf.push_str(&format!("  \"kind\": {},\n", json_escape(self.kind)));
        buf.push_str(&format!(
            "  \"spec_version\": {},\n",
            json_escape(self.spec_version)
        ));
        buf.push_str(&format!(
            "  \"source_authority\": {},\n",
            json_escape(self.source_authority)
        ));
        buf.push_str(&format!(
            "  \"authored_certified\": {},\n",
            self.authored_certified
        ));
        buf.push_str(&format!(
            "  \"checker_version\": {},\n",
            self.checker_version
        ));
        buf.push_str(&format!("  \"tlv_version\": {},\n", self.tlv_version));
        buf.push_str(&format!(
            "  \"behavior_id\": {},\n",
            json_escape(&self.behavior_id.to_hex())
        ));
        buf.push_str(&format!(
            "  \"deploy_id\": {},\n",
            json_escape(&self.deploy_id.to_hex())
        ));
        buf.push_str(&format!(
            "  \"canonical_source_sha256\": {},\n",
            json_escape(&self.derivation.canonical_source_sha256.to_hex())
        ));
        buf.push_str(&format!(
            "  \"behavior_tlv_sha256\": {},\n",
            json_escape(&self.derivation.behavior_tlv_sha256.to_hex())
        ));
        buf.push_str(&format!(
            "  \"deploy_tlv_sha256\": {},\n",
            json_escape(&self.derivation.deploy_tlv_sha256.to_hex())
        ));
        buf.push_str(&format!(
            "  \"witness_schema_version\": {},\n",
            json_escape(self.derivation.schema_version)
        ));
        buf.push_str(&format!(
            "  \"witness_digest\": {},\n",
            json_escape(&self.derivation.witness_digest.to_hex())
        ));
        buf.push_str(&format!(
            "  \"instantiation_count\": {},\n",
            self.derivation.instantiations.len()
        ));
        buf.push_str(&format!(
            "  \"derivation_step_count\": {},\n",
            self.derivation.steps.len()
        ));
        buf.push_str(&format!(
            "  \"import_lock_count\": {},\n",
            self.import_lock.len()
        ));
        buf.push_str(&format!(
            "  \"source_map_entries\": {},\n",
            self.source_map.len()
        ));
        buf.push_str(&format!(
            "  \"canonical_source\": {},\n",
            json_escape(&self.canonical_source)
        ));
        buf.push_str("  \"import_lock\": ");
        buf.push_str(indent_json(&self.import_lock_json(), 2).trim_end());
        buf.push_str(",\n  \"obligations\": ");
        buf.push_str(indent_json(&self.obligations_json(), 2).trim_end());
        buf.push_str("\n}\n");
        buf
    }
}

// ============================================================================
// Pure Zero-Dep Deterministic JSON Helpers
// ============================================================================

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn push_span_json(buf: &mut String, s: AuthoringSpan) {
    buf.push_str(&format!(
        "{{\"line\": {}, \"col\": {}, \"start\": {}, \"end\": {}}}",
        s.line, s.col, s.start, s.end
    ));
}

fn push_str_array_json(buf: &mut String, xs: &[String]) {
    buf.push('[');
    for (i, s) in xs.iter().enumerate() {
        if i > 0 {
            buf.push_str(", ");
        }
        buf.push_str(&json_escape(s));
    }
    buf.push(']');
}

fn indent_json(s: &str, spaces: usize) -> String {
    let pad = " ".repeat(spaces);
    let mut out = String::with_capacity(s.len() + spaces * 8);
    for (i, line) in s.lines().enumerate() {
        if i > 0 {
            out.push('\n');
            out.push_str(&pad);
        }
        out.push_str(line);
    }
    out
}

fn import_lock_to_json(entries: &[ImportLockEntry]) -> String {
    let mut buf = String::new();
    buf.push_str("[\n");
    for (i, e) in entries.iter().enumerate() {
        if i > 0 {
            buf.push_str(",\n");
        }
        buf.push_str("  {\n");
        buf.push_str(&format!(
            "    \"requested_name\": {},\n",
            json_escape(&e.requested_name)
        ));
        buf.push_str(&format!(
            "    \"package_name\": {},\n",
            json_escape(&e.package_name)
        ));
        buf.push_str(&format!("    \"version\": {},\n", json_escape(&e.version)));
        buf.push_str(&format!(
            "    \"raw_source_sha256\": {},\n",
            json_escape(&e.raw_source_sha256.to_hex())
        ));
        buf.push_str(&format!(
            "    \"semantic_digest\": {},\n",
            json_escape(&e.semantic_digest.to_hex())
        ));
        buf.push_str("    \"deps\": ");
        push_str_array_json(&mut buf, &e.deps);
        buf.push_str("\n  }");
    }
    buf.push_str("\n]\n");
    buf
}

fn derivation_to_json(w: &ElaborationWitness) -> String {
    let mut buf = String::new();
    buf.push_str("{\n");
    buf.push_str(&format!(
        "  \"schema_version\": {},\n",
        json_escape(w.schema_version)
    ));
    buf.push_str(&format!(
        "  \"authored_source_sha256\": {},\n",
        json_escape(&w.authored_source_sha256.to_hex())
    ));
    buf.push_str(&format!(
        "  \"authored_source_bytes_len\": {},\n",
        w.authored_source_bytes_len
    ));
    buf.push_str("  \"import_lock\": ");
    buf.push_str(indent_json(&import_lock_to_json(&w.import_lock), 2).trim_end());
    buf.push_str(",\n  \"instantiations\": [\n");
    for (i, inst) in w.instantiations.iter().enumerate() {
        if i > 0 {
            buf.push_str(",\n");
        }
        buf.push_str("    {\n");
        buf.push_str(&format!(
            "      \"template_name\": {},\n",
            json_escape(&inst.template_name)
        ));
        buf.push_str(&format!(
            "      \"alias_name\": {},\n",
            json_escape(&inst.alias_name)
        ));
        buf.push_str("      \"args\": ");
        push_str_array_json(&mut buf, &inst.args);
        buf.push_str(",\n      \"authored_span\": ");
        push_span_json(&mut buf, inst.authored_span);
        buf.push_str(&format!(",\n      \"depth\": {}\n    }}", inst.depth));
    }
    buf.push_str("\n  ],\n  \"steps\": [\n");
    for (i, st) in w.steps.iter().enumerate() {
        if i > 0 {
            buf.push_str(",\n");
        }
        buf.push_str("    {\n");
        buf.push_str(&format!("      \"step_index\": {},\n", st.step_index));
        buf.push_str(&format!("      \"rule\": {},\n", json_escape(&st.rule)));
        buf.push_str(&format!("      \"detail\": {},\n", json_escape(&st.detail)));
        buf.push_str("      \"authored_span\": ");
        push_span_json(&mut buf, st.authored_span);
        buf.push_str(",\n      \"instantiation_stack\": ");
        push_str_array_json(&mut buf, &st.instantiation_stack);
        buf.push_str(&format!(
            ",\n      \"before_fragment\": {},\n",
            json_escape(&st.before_fragment)
        ));
        buf.push_str(&format!(
            "      \"after_fragment\": {}\n    }}",
            json_escape(&st.after_fragment)
        ));
    }
    buf.push_str("\n  ],\n");
    buf.push_str(&format!(
        "  \"canonical_source_sha256\": {},\n",
        json_escape(&w.canonical_source_sha256.to_hex())
    ));
    buf.push_str(&format!(
        "  \"behavior_tlv_sha256\": {},\n",
        json_escape(&w.behavior_tlv_sha256.to_hex())
    ));
    buf.push_str(&format!(
        "  \"deploy_tlv_sha256\": {},\n",
        json_escape(&w.deploy_tlv_sha256.to_hex())
    ));
    buf.push_str(&format!(
        "  \"witness_digest\": {}\n",
        json_escape(&w.witness_digest.to_hex())
    ));
    buf.push_str("}\n");
    buf
}

fn obligations_to_json(o: &ObligationSummary) -> String {
    let mut buf = String::new();
    buf.push_str("{\n");
    buf.push_str("  \"accepted_domain\": ");
    push_str_array_json(&mut buf, &o.accepted_domain);
    buf.push_str(",\n  \"rejected_domain\": ");
    push_str_array_json(&mut buf, &o.rejected_domain);
    buf.push_str(",\n  \"exposed_choices\": ");
    push_str_array_json(&mut buf, &o.exposed_choices);
    buf.push_str(",\n  \"emitted_effects\": ");
    push_str_array_json(&mut buf, &o.emitted_effects);
    buf.push_str(",\n  \"env_assumptions\": ");
    push_str_array_json(&mut buf, &o.env_assumptions);
    buf.push_str(",\n  \"required_proofs\": ");
    push_str_array_json(&mut buf, &o.required_proofs);
    buf.push_str("\n}\n");
    buf
}

#[allow(clippy::too_many_arguments)]
fn compute_witness_digest(
    authored_sha: Digest,
    authored_len: usize,
    import_lock: &[ImportLockEntry],
    instantiations: &[InstantiationRecord],
    steps: &[ElaborationStep],
    canon_sha: Digest,
    beh_tlv_sha: Digest,
    dep_tlv_sha: Digest,
) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(ELAB_WITNESS_DIGEST_DOMAIN);
    h.update_len_prefixed(ELAB_WITNESS_SCHEMA_VERSION.as_bytes());
    h.update_len_prefixed(authored_sha.as_bytes());
    h.update(&(authored_len as u64).to_le_bytes());
    h.update(&(import_lock.len() as u64).to_le_bytes());
    for imp in import_lock {
        h.update_len_prefixed(imp.requested_name.as_bytes());
        h.update_len_prefixed(imp.package_name.as_bytes());
        h.update_len_prefixed(imp.version.as_bytes());
        h.update_len_prefixed(imp.raw_source_sha256.as_bytes());
        h.update_len_prefixed(imp.semantic_digest.as_bytes());
    }
    h.update(&(instantiations.len() as u64).to_le_bytes());
    for inst in instantiations {
        h.update_len_prefixed(inst.template_name.as_bytes());
        h.update_len_prefixed(inst.alias_name.as_bytes());
        h.update(&(inst.args.len() as u64).to_le_bytes());
        for a in &inst.args {
            h.update_len_prefixed(a.as_bytes());
        }
        h.update(&(inst.depth as u64).to_le_bytes());
    }
    h.update(&(steps.len() as u64).to_le_bytes());
    for st in steps {
        h.update(&(st.step_index as u64).to_le_bytes());
        h.update_len_prefixed(st.rule.as_bytes());
        h.update_len_prefixed(st.detail.as_bytes());
        h.update_len_prefixed(st.before_fragment.as_bytes());
        h.update_len_prefixed(st.after_fragment.as_bytes());
    }
    h.update_len_prefixed(canon_sha.as_bytes());
    h.update_len_prefixed(beh_tlv_sha.as_bytes());
    h.update_len_prefixed(dep_tlv_sha.as_bytes());
    h.finalize()
}

// ============================================================================
// Tier-0A-Matching Spec Stdlib Semantic Digest & Manifest Resolution
// ============================================================================

fn tokenize_spec_package_semantic(source_bytes: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let text = std::str::from_utf8(source_bytes)
        .map_err(|e| format!("spec package source is not valid UTF-8: {e}"))?;
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut raw_tokens: Vec<(bool, Vec<u8>)> = Vec::new();

    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'#' || (b == b'/' && i + 1 < len && bytes[i + 1] == b'/') {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            let mut closed = false;
            while i < len {
                if bytes[i] == b'\\' {
                    if i + 1 >= len {
                        break;
                    }
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err("unterminated string literal in spec package source".into());
            }
            raw_tokens.push((true, bytes[start..i].to_vec()));
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            raw_tokens.push((false, bytes[start..i].to_vec()));
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                if bytes[i] == b'.' && i + 1 < len && bytes[i + 1] == b'.' {
                    break;
                }
                i += 1;
            }
            raw_tokens.push((false, bytes[start..i].to_vec()));
            continue;
        }
        if i + 2 < len && &bytes[i..i + 3] == b"<->" {
            raw_tokens.push((false, bytes[i..i + 3].to_vec()));
            i += 3;
            continue;
        }
        if i + 1 < len {
            let pair = &bytes[i..i + 2];
            if matches!(
                pair,
                b"->"
                    | b"=="
                    | b"!="
                    | b"<="
                    | b">="
                    | b"<<"
                    | b">>"
                    | b"&&"
                    | b"||"
                    | b"::"
                    | b".."
                    | b"+="
                    | b"-="
            ) {
                raw_tokens.push((false, pair.to_vec()));
                i += 2;
                continue;
            }
        }
        raw_tokens.push((false, vec![b]));
        i += 1;
    }

    let mut out = Vec::with_capacity(raw_tokens.len());
    let mut idx = 0usize;
    while idx < raw_tokens.len() {
        if !raw_tokens[idx].0
            && raw_tokens[idx].1.as_slice() == b"label"
            && idx + 1 < raw_tokens.len()
            && raw_tokens[idx + 1].0
        {
            idx += 2;
            continue;
        }
        out.push(raw_tokens[idx].1.clone());
        idx += 1;
    }
    if out.is_empty() {
        return Err("spec package source contains zero semantic tokens".into());
    }
    Ok(out)
}

/// Computes the exact Tier-0A-matching semantic digest (`wrela.spec_stdlib_semantic.v1`)
/// for a `.wrela` spec package and its direct dependencies.
pub fn compute_package_semantic_digest(
    source_bytes: &[u8],
    dep_digests: &[(String, Digest)],
) -> Result<Digest, String> {
    let tokens = tokenize_spec_package_semantic(source_bytes)?;
    let mut sorted = dep_digests.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = Hasher::new();
    h.update_domain(SPEC_STDLIB_SEMANTIC_DOMAIN);
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (name, dig) in &sorted {
        h.update_len_prefixed(name.as_bytes());
        h.update_len_prefixed(dig.as_bytes());
    }
    h.update(&(tokens.len() as u64).to_le_bytes());
    for tok in &tokens {
        h.update_len_prefixed(tok);
    }
    Ok(h.finalize())
}

#[derive(Debug, Clone)]
struct ManifestPkgEntry {
    package_name: String,
    version: String,
    source_path: String,
    deps: Vec<String>,
}

/// Minimal zero-dep parser for `stdlib/manifest.json` package entries.
fn parse_stdlib_manifest_json(raw: &str) -> Result<Vec<ManifestPkgEntry>, String> {
    let bytes = raw.as_bytes();
    let mut i = 0usize;

    fn skip_ws(b: &[u8], i: &mut usize) {
        while *i < b.len() && b[*i].is_ascii_whitespace() {
            *i += 1;
        }
    }
    fn parse_str(b: &[u8], i: &mut usize) -> Result<String, String> {
        skip_ws(b, i);
        if b.get(*i) != Some(&b'"') {
            return Err("expected JSON string".into());
        }
        *i += 1;
        let mut out = String::new();
        while *i < b.len() {
            let c = b[*i];
            *i += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' {
                let esc = *b.get(*i).ok_or("unterminated JSON escape")?;
                *i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    b't' => out.push('\t'),
                    b'/' => out.push('/'),
                    other => out.push(other as char),
                }
            } else {
                out.push(c as char);
            }
        }
        Err("unterminated JSON string".into())
    }
    fn skip_val(b: &[u8], i: &mut usize) -> Result<(), String> {
        skip_ws(b, i);
        match b.get(*i) {
            Some(b'"') => {
                let _ = parse_str(b, i)?;
                Ok(())
            }
            Some(b'{') => {
                *i += 1;
                skip_ws(b, i);
                if b.get(*i) == Some(&b'}') {
                    *i += 1;
                    return Ok(());
                }
                loop {
                    let _ = parse_str(b, i)?;
                    skip_ws(b, i);
                    if b.get(*i) != Some(&b':') {
                        return Err("expected ':' in JSON object".into());
                    }
                    *i += 1;
                    skip_val(b, i)?;
                    skip_ws(b, i);
                    if b.get(*i) == Some(&b',') {
                        *i += 1;
                    } else if b.get(*i) == Some(&b'}') {
                        *i += 1;
                        return Ok(());
                    } else {
                        return Err("expected ',' or '}' in JSON object".into());
                    }
                }
            }
            Some(b'[') => {
                *i += 1;
                skip_ws(b, i);
                if b.get(*i) == Some(&b']') {
                    *i += 1;
                    return Ok(());
                }
                loop {
                    skip_val(b, i)?;
                    skip_ws(b, i);
                    if b.get(*i) == Some(&b',') {
                        *i += 1;
                    } else if b.get(*i) == Some(&b']') {
                        *i += 1;
                        return Ok(());
                    } else {
                        return Err("expected ',' or ']' in JSON array".into());
                    }
                }
            }
            Some(_) => {
                while *i < b.len()
                    && !matches!(b[*i], b',' | b'}' | b']' | b' ' | b'\n' | b'\r' | b'\t')
                {
                    *i += 1;
                }
                Ok(())
            }
            None => Err("unexpected EOF in JSON".into()),
        }
    }
    fn parse_str_array(b: &[u8], i: &mut usize) -> Result<Vec<String>, String> {
        skip_ws(b, i);
        if b.get(*i) != Some(&b'[') {
            return Err("expected '[' for string array".into());
        }
        *i += 1;
        skip_ws(b, i);
        let mut out = Vec::new();
        if b.get(*i) == Some(&b']') {
            *i += 1;
            return Ok(out);
        }
        loop {
            out.push(parse_str(b, i)?);
            skip_ws(b, i);
            if b.get(*i) == Some(&b',') {
                *i += 1;
            } else if b.get(*i) == Some(&b']') {
                *i += 1;
                return Ok(out);
            } else {
                return Err("expected ',' or ']' in string array".into());
            }
        }
    }

    skip_ws(bytes, &mut i);
    if bytes.get(i) != Some(&b'{') {
        return Err("manifest.json must be a JSON object".into());
    }
    i += 1;
    let mut pkgs = Vec::new();
    skip_ws(bytes, &mut i);
    if bytes.get(i) == Some(&b'}') {
        return Ok(pkgs);
    }
    loop {
        let key = parse_str(bytes, &mut i)?;
        skip_ws(bytes, &mut i);
        if bytes.get(i) != Some(&b':') {
            return Err("expected ':' after key in manifest.json".into());
        }
        i += 1;
        if key == "packages" {
            skip_ws(bytes, &mut i);
            if bytes.get(i) != Some(&b'[') {
                return Err("manifest.json 'packages' must be an array".into());
            }
            i += 1;
            skip_ws(bytes, &mut i);
            if bytes.get(i) == Some(&b']') {
                i += 1;
            } else {
                loop {
                    skip_ws(bytes, &mut i);
                    if bytes.get(i) != Some(&b'{') {
                        return Err("expected object in packages array".into());
                    }
                    i += 1;
                    let (mut name, mut ver, mut path, mut deps) =
                        (None, None, None, Vec::<String>::new());
                    skip_ws(bytes, &mut i);
                    if bytes.get(i) != Some(&b'}') {
                        loop {
                            let fkey = parse_str(bytes, &mut i)?;
                            skip_ws(bytes, &mut i);
                            if bytes.get(i) != Some(&b':') {
                                return Err("expected ':' in package object".into());
                            }
                            i += 1;
                            match fkey.as_str() {
                                "package_name" => name = Some(parse_str(bytes, &mut i)?),
                                "version" => ver = Some(parse_str(bytes, &mut i)?),
                                "source_path" => path = Some(parse_str(bytes, &mut i)?),
                                "deps" => deps = parse_str_array(bytes, &mut i)?,
                                _ => skip_val(bytes, &mut i)?,
                            }
                            skip_ws(bytes, &mut i);
                            if bytes.get(i) == Some(&b',') {
                                i += 1;
                            } else if bytes.get(i) == Some(&b'}') {
                                i += 1;
                                break;
                            } else {
                                return Err("expected ',' or '}' in package object".into());
                            }
                        }
                    } else {
                        i += 1;
                    }
                    pkgs.push(ManifestPkgEntry {
                        package_name: name.ok_or("missing package_name in manifest.json")?,
                        version: ver.unwrap_or_else(|| "1.0.0".into()),
                        source_path: path.ok_or("missing source_path in manifest.json")?,
                        deps,
                    });
                    skip_ws(bytes, &mut i);
                    if bytes.get(i) == Some(&b',') {
                        i += 1;
                    } else if bytes.get(i) == Some(&b']') {
                        i += 1;
                        break;
                    } else {
                        return Err("expected ',' or ']' in packages array".into());
                    }
                }
            }
        } else {
            skip_val(bytes, &mut i)?;
        }
        skip_ws(bytes, &mut i);
        if bytes.get(i) == Some(&b',') {
            i += 1;
        } else if bytes.get(i) == Some(&b'}') {
            break;
        } else {
            return Err("expected ',' or '}' in manifest.json".into());
        }
    }
    Ok(pkgs)
}

fn load_package_catalog(
    opts: &ExpandOptions<'_>,
) -> Result<BTreeMap<String, InMemoryPackage>, AuthoringError> {
    let mut catalog = BTreeMap::new();
    if let Some(dir) = opts.stdlib_dir {
        let manifest_path = dir.join("manifest.json");
        if manifest_path.is_file() {
            let raw =
                fs::read_to_string(&manifest_path).map_err(|e| AuthoringError::ImportError {
                    package: "manifest.json".into(),
                    span: AuthoringSpan::default(),
                    message: format!("failed to read {}: {e}", manifest_path.display()),
                })?;
            let entries =
                parse_stdlib_manifest_json(&raw).map_err(|e| AuthoringError::ImportError {
                    package: "manifest.json".into(),
                    span: AuthoringSpan::default(),
                    message: format!("failed to parse {}: {e}", manifest_path.display()),
                })?;
            for entry in entries {
                if entry.source_path.starts_with('/')
                    || entry.source_path.contains("..")
                    || entry.source_path.contains('\\')
                {
                    return Err(AuthoringError::ImportError {
                        package: entry.package_name,
                        span: AuthoringSpan::default(),
                        message: format!("unsafe source_path '{}'", entry.source_path),
                    });
                }
                let sp = dir.join(&entry.source_path);
                let bytes = fs::read(&sp).map_err(|e| AuthoringError::ImportError {
                    package: entry.package_name.clone(),
                    span: AuthoringSpan::default(),
                    message: format!("failed to read stdlib package {}: {e}", sp.display()),
                })?;
                catalog.insert(
                    entry.package_name.clone(),
                    InMemoryPackage {
                        package_name: entry.package_name,
                        version: entry.version,
                        source_bytes: bytes,
                        deps: entry.deps,
                    },
                );
            }
        }
    }
    for (k, v) in &opts.explicit_packages {
        catalog.insert(k.clone(), v.clone());
    }
    Ok(catalog)
}

/// Detects whether `src` is a Wrela v4 authoring specification (distinct from both
/// normalized `canonical_v4` and legacy v2/v3 `.wrela` files).
pub fn is_authoring_v4_source(src: &[u8]) -> bool {
    if is_canonical_v4_source(src) {
        return false;
    }
    let Ok(text) = std::str::from_utf8(src) else {
        return false;
    };
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') || trimmed.starts_with("//") {
            continue;
        }
        let first_word = trimmed
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        return match first_word {
            "template" | "instantiate" | "view" | "pure" | "birel" => true,
            "import" => {
                let rest = trimmed.strip_prefix("import").unwrap_or("").trim();
                rest.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
                    && !rest.starts_with("vocab_")
            }
            "type" => trimmed.contains(" where "),
            _ => false,
        };
    }
    false
}

type ResolvedImports = (Vec<ImportLockEntry>, Vec<(String, Vec<u8>)>);

fn resolve_imports(
    imports: &[(String, AuthoringSpan)],
    opts: &ExpandOptions<'_>,
) -> Result<ResolvedImports, AuthoringError> {
    if imports.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let catalog = load_package_catalog(opts)?;
    let mut resolved: BTreeMap<String, (ImportLockEntry, Vec<u8>)> = BTreeMap::new();
    let mut order: Vec<String> = Vec::new();
    let mut visiting: Vec<String> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn visit(
        requested: &str,
        span: AuthoringSpan,
        catalog: &BTreeMap<String, InMemoryPackage>,
        stdlib_dir: Option<&Path>,
        visiting: &mut Vec<String>,
        resolved: &mut BTreeMap<String, (ImportLockEntry, Vec<u8>)>,
        order: &mut Vec<String>,
    ) -> Result<Digest, AuthoringError> {
        let canonical_name = if catalog.contains_key(requested) {
            requested.to_string()
        } else if requested == "std.std" && catalog.contains_key("std") {
            "std".to_string()
        } else if let Some(dir) = stdlib_dir {
            let file_stem = requested.rsplit('.').next().unwrap_or(requested);
            let direct_path = dir.join(format!("{file_stem}.wrela"));
            if direct_path.is_file() {
                if let Some((existing, _)) = resolved.get(requested) {
                    return Ok(existing.semantic_digest);
                }
                let bytes = fs::read(&direct_path).map_err(|e| AuthoringError::ImportError {
                    package: requested.to_string(),
                    span,
                    message: format!("failed to read {}: {e}", direct_path.display()),
                })?;
                let raw_sha = sha256(&bytes);
                let sem = compute_package_semantic_digest(&bytes, &[]).map_err(|e| {
                    AuthoringError::ImportError {
                        package: requested.to_string(),
                        span,
                        message: e,
                    }
                })?;
                resolved.insert(
                    requested.to_string(),
                    (
                        ImportLockEntry {
                            requested_name: requested.to_string(),
                            package_name: requested.to_string(),
                            version: "1.0.0".into(),
                            raw_source_sha256: raw_sha,
                            semantic_digest: sem,
                            deps: Vec::new(),
                        },
                        bytes,
                    ),
                );
                order.push(requested.to_string());
                return Ok(sem);
            }
            return Err(AuthoringError::ImportError {
                package: requested.to_string(),
                span,
                message: format!(
                    "package '{requested}' not found in pinned stdlib catalog (pass --stdlib-dir <dir>)"
                ),
            });
        } else {
            return Err(AuthoringError::ImportError {
                package: requested.to_string(),
                span,
                message: format!(
                    "package '{requested}' cannot be resolved (no --stdlib-dir or explicit import provided)"
                ),
            });
        };

        if let Some((entry, _)) = resolved.get(&canonical_name) {
            return Ok(entry.semantic_digest);
        }
        if visiting.contains(&canonical_name) {
            let mut cyc = visiting.clone();
            cyc.push(canonical_name.clone());
            return Err(AuthoringError::ImportError {
                package: canonical_name,
                span,
                message: format!("circular package import: {}", cyc.join(" -> ")),
            });
        }

        visiting.push(canonical_name.clone());
        let pkg = &catalog[&canonical_name];
        let mut dep_digests = Vec::with_capacity(pkg.deps.len());
        for dep in &pkg.deps {
            let d = visit(dep, span, catalog, stdlib_dir, visiting, resolved, order)?;
            dep_digests.push((dep.clone(), d));
        }
        visiting.pop();

        let raw_sha = sha256(&pkg.source_bytes);
        let sem =
            compute_package_semantic_digest(&pkg.source_bytes, &dep_digests).map_err(|e| {
                AuthoringError::ImportError {
                    package: canonical_name.clone(),
                    span,
                    message: e,
                }
            })?;
        resolved.insert(
            canonical_name.clone(),
            (
                ImportLockEntry {
                    requested_name: requested.to_string(),
                    package_name: pkg.package_name.clone(),
                    version: pkg.version.clone(),
                    raw_source_sha256: raw_sha,
                    semantic_digest: sem,
                    deps: pkg.deps.clone(),
                },
                pkg.source_bytes.clone(),
            ),
        );
        order.push(canonical_name);
        Ok(sem)
    }

    for (req, span) in imports {
        let _ = visit(
            req,
            *span,
            &catalog,
            opts.stdlib_dir,
            &mut visiting,
            &mut resolved,
            &mut order,
        )?;
    }
    let mut locks = Vec::with_capacity(order.len());
    let mut pins = Vec::with_capacity(order.len());
    for k in order {
        if let Some((entry, raw)) = resolved.remove(&k) {
            pins.push((entry.package_name.clone(), raw));
            locks.push(entry);
        }
    }
    Ok((locks, pins))
}

// ============================================================================
// Authoring Surface AST
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConstExpr {
    U64(u64),
    Var(String),
    BinOp {
        op: CanonV4BinOp,
        lhs: Box<ConstExpr>,
        rhs: Box<ConstExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AType {
    Unit,
    Bool,
    U8,
    U64,
    I64,
    Int,
    Rat,
    BitVec(ConstExpr),
    Seq {
        elem: Box<AType>,
        min_len: ConstExpr,
        max_len: ConstExpr,
    },
    Map {
        key: Box<AType>,
        val: Box<AType>,
        max_cap: ConstExpr,
    },
    Set {
        elem: Box<AType>,
        max_cap: ConstExpr,
    },
    Bytes {
        min_len: ConstExpr,
        max_len: ConstExpr,
    },
    Result {
        ok: Box<AType>,
        err: Box<AType>,
    },
    Option(Box<AType>),
    Linear(Box<AType>),
    Secret(Box<AType>),
    Named {
        name: String,
        args: Vec<TemplateArg>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TemplateParam {
    Type(String),
    Const { name: String, ty: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TemplateArg {
    Type(AType),
    Const(ConstExpr),
    InvalidExpr { desc: String, span: AuthoringSpan },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct TypeAliasDecl {
    name: String,
    params: Vec<TemplateParam>,
    base_ty: AType,
    refinement: Option<AExpr>,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SortDir {
    Asc,
    Desc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct OrderKey {
    field: String,
    dir: SortDir,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum OrderTie {
    FieldAsc(String),
    FieldDesc(String),
    Lexicographic,
    Smallest,
    Largest,
    Unique,
    Any,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OptDir {
    Minimize,
    Maximize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum BestEmptyOutcome {
    NoneVal,
    Reject(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AExpr {
    UnitLit,
    BoolLit(bool),
    U64Lit(u64),
    I64Lit(i64),
    RatLit {
        num: i64,
        den: u64,
    },
    StrLit(String),
    Var(String),
    Old(String),
    Next(String),
    Prime(String),
    Field {
        base: Box<AExpr>,
        field: String,
    },
    Index {
        base: Box<AExpr>,
        idx: Box<AExpr>,
    },
    Call {
        func: String,
        args: Vec<AExpr>,
    },
    UnOp {
        op: CanonV4UnOp,
        arg: Box<AExpr>,
    },
    BinOp {
        op: CanonV4BinOp,
        lhs: Box<AExpr>,
        rhs: Box<AExpr>,
    },
    Let {
        name: String,
        val: Box<AExpr>,
        body: Box<AExpr>,
    },
    If {
        cond: Box<AExpr>,
        then_e: Box<AExpr>,
        else_e: Box<AExpr>,
    },
    Match {
        scrut: Box<AExpr>,
        arms: Vec<(String, Vec<String>, AExpr)>,
    },
    Quant {
        kind: CanonV4QuantKind,
        var: String,
        lo: Box<AExpr>,
        hi: Box<AExpr>,
        body: Box<AExpr>,
    },
    Comprehension {
        elem_expr: Box<AExpr>,
        var: String,
        source: Box<AExpr>,
        filter: Option<Box<AExpr>>,
        span: AuthoringSpan,
    },
    AggComp {
        kind: CanonV4QuantKind, // Sum or Count
        elem_expr: Box<AExpr>,
        var: String,
        source: Box<AExpr>,
        range_hi: Option<Box<AExpr>>, // Some if `for i in lo..hi`, None if `for x in seq`
        filter: Option<Box<AExpr>>,
        group_by: Option<Box<AExpr>>,
        span: AuthoringSpan,
    },
    OrderBy {
        source: Box<AExpr>,
        keys: Vec<OrderKey>,
        tie: Option<OrderTie>,
        span: AuthoringSpan,
    },
    Best {
        var: String,
        domain_ty: AType,
        explicit_range: Option<(Box<AExpr>, Box<AExpr>)>,
        where_pred: Box<AExpr>,
        dir: OptDir,
        objectives: Vec<AExpr>,
        tie: CanonV4TiePolicy,
        empty: Option<BestEmptyOutcome>,
        span: AuthoringSpan,
    },
    Distinct {
        source: Box<AExpr>,
        span: AuthoringSpan,
    },
    GroupBy {
        var: String,
        source: Box<AExpr>,
        key_expr: Box<AExpr>,
        span: AuthoringSpan,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AParam {
    name: String,
    ty: AType,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AViewDecl {
    name: String,
    params: Vec<AParam>,
    body: AExpr,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AStateField {
    durability: CanonV4Durability,
    name: String,
    ty: AType,
    init: AExpr,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AEffectCall {
    name: String,
    args: Vec<AExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AHandler {
    name: String,
    params: Vec<AParam>,
    ok_ty: AType,
    err_ty: AType,
    lets: Vec<(String, AExpr)>,
    doms: Vec<AExpr>,
    accept: Option<AExpr>,
    changes: Option<Vec<String>>,
    emits: Vec<AEffectCall>,
    ensures: Vec<AExpr>,
    assumes: Vec<AExpr>,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ARelease {
    name: String,
    handler: String,
    when_e: AExpr,
    reveal_e: AExpr,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct APure {
    name: String,
    params: Vec<AParam>,
    ret_ty: AType,
    lets: Vec<(String, AExpr)>,
    doms: Vec<AExpr>,
    accept: Option<AExpr>,
    ensures: Vec<AExpr>,
    assumes: Vec<AExpr>,
    tie: Option<CanonV4TiePolicy>,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ATransition {
    name: String,
    local_types: Vec<TypeAliasDecl>,
    views: Vec<AViewDecl>,
    states: Vec<AStateField>,
    handlers: Vec<AHandler>,
    invariants: Vec<AExpr>,
    conserves: Vec<(AExpr, AuthoringSpan)>,
    uniques: Vec<(AExpr, AuthoringSpan)>,
    preserves: Vec<(AExpr, AuthoringSpan)>,
    nondecreasings: Vec<(AExpr, AuthoringSpan)>,
    nonincreasings: Vec<(AExpr, AuthoringSpan)>,
    assumes: Vec<(AExpr, AuthoringSpan)>,
    releases: Vec<ARelease>,
    nested_instantiations: Vec<AInstantiate>,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ABiRel {
    name: String,
    a_name: String,
    a_ty: AType,
    b_name: String,
    b_ty: AType,
    dom_fwd: AExpr,
    dom_inv: AExpr,
    canon_a: AExpr,
    canon_b: AExpr,
    rel: AExpr,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ACompose {
    name: String,
    children: Vec<CanonV4Child>,
    routes: Vec<CanonV4Route>,
    invariants: Vec<AExpr>,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ABehavior {
    Pure(Box<APure>),
    Transition(Box<ATransition>),
    BiRel(Box<ABiRel>),
    Compose(Box<ACompose>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ATemplate {
    name: String,
    params: Vec<TemplateParam>,
    body: ABehavior,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AInstantiate {
    template_name: String,
    args: Vec<TemplateArg>,
    alias_name: String,
    extra_invariants: Vec<(AExpr, AuthoringSpan)>,
    extra_ensures: Vec<(AExpr, AuthoringSpan)>,
    extra_assumes: Vec<(AExpr, AuthoringSpan)>,
    extra_views: Vec<AViewDecl>,
    deploy: Option<CanonV4Deploy>,
    span: AuthoringSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AFile {
    imports: Vec<(String, AuthoringSpan)>,
    type_aliases: Vec<TypeAliasDecl>,
    views: Vec<AViewDecl>,
    templates: Vec<ATemplate>,
    instantiations: Vec<AInstantiate>,
    behaviors: Vec<ABehavior>,
    deploy: Option<CanonV4Deploy>,
}

// ============================================================================
// Lexer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum ATokKind {
    Word(String),
    Num(u64),
    Str(String),
    Op(CanonV4BinOp),
    DotDot,
    ColonColon,
    Pun(u8),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ATok {
    kind: ATokKind,
    span: AuthoringSpan,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || b.is_ascii_digit()
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn lex_authoring(src: &[u8]) -> Result<Vec<ATok>, AuthoringError> {
    if src.len() > MAX_EXPANDED_BYTES {
        return Err(AuthoringError::Oversize {
            label: "authored source",
            actual: src.len(),
            limit: MAX_EXPANDED_BYTES,
        });
    }
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;

    while i < src.len() {
        let c = src[i];
        if c == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if matches!(c, b' ' | b'\t' | b'\r') {
            i += 1;
            col += 1;
            continue;
        }
        if c == b'#' || (c == b'/' && src.get(i + 1) == Some(&b'/')) {
            while i < src.len() && src[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        let start = i;
        let start_col = col;
        if !(0x20..=0x7E).contains(&c) {
            return Err(AuthoringError::Lex {
                span: AuthoringSpan::new(line, col, i, i + 1),
                message: format!("non-ASCII/non-printable byte 0x{c:02x}"),
            });
        }
        if is_ident_start(c) {
            i += 1;
            col += 1;
            while i < src.len() && is_ident_cont(src[i]) {
                i += 1;
                col += 1;
            }
            let span = AuthoringSpan::new(line, start_col, start, i);
            if src.get(i).is_some_and(|&nx| nx >= 0x80) {
                return Err(AuthoringError::Lex {
                    span,
                    message: "non-ASCII byte in identifier".into(),
                });
            }
            let slice = &src[start..i];
            if slice.len() > CANON_V4_MAX_IDENT_LEN {
                return Err(AuthoringError::Lex {
                    span,
                    message: format!("identifier exceeds max length {CANON_V4_MAX_IDENT_LEN}"),
                });
            }
            if FORBIDDEN_FLOAT_WORDS.contains(&slice) {
                return Err(AuthoringError::Lex {
                    span,
                    message: "forbidden floating-point keyword".into(),
                });
            }
            let s = String::from_utf8(slice.to_vec()).map_err(|e| AuthoringError::Lex {
                span,
                message: e.to_string(),
            })?;
            out.push(ATok {
                kind: ATokKind::Word(s),
                span,
            });
            continue;
        }
        if c.is_ascii_digit() {
            let (is_hex, base) = if c == b'0' && matches!(src.get(i + 1), Some(b'x' | b'X')) {
                i += 2;
                col += 2;
                (true, 16u64)
            } else {
                (false, 10u64)
            };
            let mut val = 0u64;
            let mut digits = 0usize;
            while i < src.len() {
                let dv = match src[i] {
                    b @ b'0'..=b'9' => Some((b - b'0') as u64),
                    b @ b'a'..=b'f' if is_hex => Some((b - b'a' + 10) as u64),
                    b @ b'A'..=b'F' if is_hex => Some((b - b'A' + 10) as u64),
                    _ => None,
                };
                let Some(d) = dv else { break };
                val = val
                    .checked_mul(base)
                    .and_then(|v| v.checked_add(d))
                    .ok_or_else(|| AuthoringError::Lex {
                        span: AuthoringSpan::new(line, start_col, start, i + 1),
                        message: "u64 integer literal overflow".into(),
                    })?;
                digits += 1;
                i += 1;
                col += 1;
            }
            let span = AuthoringSpan::new(line, start_col, start, i);
            if digits == 0 {
                return Err(AuthoringError::Lex {
                    span,
                    message: "empty integer literal".into(),
                });
            }
            if let Some(&nx) = src.get(i) {
                let sci_float = !is_hex
                    && matches!(nx, b'e' | b'E')
                    && (src.get(i + 1).is_some_and(|b| b.is_ascii_digit())
                        || (matches!(src.get(i + 1), Some(b'+' | b'-'))
                            && src.get(i + 2).is_some_and(|b| b.is_ascii_digit())));
                if (nx == b'.' && src.get(i + 1) != Some(&b'.'))
                    || nx >= 0x80
                    || (is_hex && matches!(nx, b'p' | b'P'))
                    || sci_float
                    || is_ident_cont(nx)
                {
                    return Err(AuthoringError::Lex {
                        span,
                        message: "floating-point literal or invalid numeric suffix rejected".into(),
                    });
                }
            }
            out.push(ATok {
                kind: ATokKind::Num(val),
                span,
            });
            continue;
        }
        if c == b'.' && src.get(i + 1).is_some_and(|b| b.is_ascii_digit()) {
            return Err(AuthoringError::Lex {
                span: AuthoringSpan::new(line, start_col, start, i + 2),
                message: "leading-dot floating-point literal rejected".into(),
            });
        }
        if c == b'"' {
            i += 1;
            col += 1;
            let mut sbytes = Vec::new();
            let mut closed = false;
            while i < src.len() {
                let b = src[i];
                if !(0x20..=0x7E).contains(&b) {
                    return Err(AuthoringError::Lex {
                        span: AuthoringSpan::new(line, col, i, i + 1),
                        message: "invalid byte in string literal".into(),
                    });
                }
                i += 1;
                col += 1;
                if b == b'"' {
                    closed = true;
                    break;
                }
                if b == b'\\' {
                    let esc = *src.get(i).ok_or_else(|| AuthoringError::Lex {
                        span: AuthoringSpan::new(line, start_col, start, i),
                        message: "unterminated escape sequence".into(),
                    })?;
                    i += 1;
                    col += 1;
                    sbytes.push(match esc {
                        b'"' => b'"',
                        b'\\' => b'\\',
                        b'n' => b'\n',
                        b't' => b'\t',
                        _ => {
                            return Err(AuthoringError::Lex {
                                span: AuthoringSpan::new(line, col, i - 1, i),
                                message: "unsupported escape sequence".into(),
                            });
                        }
                    });
                } else {
                    sbytes.push(b);
                }
            }
            let span = AuthoringSpan::new(line, start_col, start, i);
            if !closed {
                return Err(AuthoringError::Lex {
                    span,
                    message: "unterminated string literal".into(),
                });
            }
            if sbytes.len() > CANON_V4_MAX_STR_LEN {
                return Err(AuthoringError::Lex {
                    span,
                    message: format!("string literal exceeds max length {CANON_V4_MAX_STR_LEN}"),
                });
            }
            let s = String::from_utf8(sbytes).map_err(|e| AuthoringError::Lex {
                span,
                message: e.to_string(),
            })?;
            out.push(ATok {
                kind: ATokKind::Str(s),
                span,
            });
            continue;
        }
        if src.get(i..i + 3) == Some(b"<->") {
            i += 3;
            col += 3;
            out.push(ATok {
                kind: ATokKind::Op(CanonV4BinOp::Iff),
                span: AuthoringSpan::new(line, start_col, start, i),
            });
            continue;
        }
        if let Some(kind) = match src.get(i..i + 2) {
            Some(b"->") => Some(ATokKind::Op(CanonV4BinOp::Imp)),
            Some(b"||") => Some(ATokKind::Op(CanonV4BinOp::Or)),
            Some(b"&&") => Some(ATokKind::Op(CanonV4BinOp::And)),
            Some(b"==") => Some(ATokKind::Op(CanonV4BinOp::Eq)),
            Some(b"!=") => Some(ATokKind::Op(CanonV4BinOp::Ne)),
            Some(b"<=") => Some(ATokKind::Op(CanonV4BinOp::Le)),
            Some(b">=") => Some(ATokKind::Op(CanonV4BinOp::Ge)),
            Some(b"<<") => Some(ATokKind::Op(CanonV4BinOp::Shl)),
            Some(b">>") => Some(ATokKind::Op(CanonV4BinOp::Shr)),
            Some(b"..") => Some(ATokKind::DotDot),
            Some(b"::") => Some(ATokKind::ColonColon),
            _ => None,
        } {
            i += 2;
            col += 2;
            out.push(ATok {
                kind,
                span: AuthoringSpan::new(line, start_col, start, i),
            });
            continue;
        }
        let kind = match c {
            b'<' => ATokKind::Op(CanonV4BinOp::Lt),
            b'>' => ATokKind::Op(CanonV4BinOp::Gt),
            b'|' => ATokKind::Op(CanonV4BinOp::BitOr),
            b'^' => ATokKind::Op(CanonV4BinOp::BitXor),
            b'&' => ATokKind::Op(CanonV4BinOp::BitAnd),
            b'+' => ATokKind::Op(CanonV4BinOp::Add),
            b'-' => ATokKind::Op(CanonV4BinOp::Sub),
            b'*' => ATokKind::Op(CanonV4BinOp::Mul),
            b'/' => ATokKind::Op(CanonV4BinOp::Div),
            b'%' => ATokKind::Op(CanonV4BinOp::Mod),
            b'!' | b'~' | b'=' | b':' | b',' | b'.' | b';' | b'{' | b'}' | b'(' | b')' | b'['
            | b']' | b'\'' => ATokKind::Pun(c),
            _ => {
                return Err(AuthoringError::Lex {
                    span: AuthoringSpan::new(line, start_col, start, i + 1),
                    message: format!("unexpected byte '{}'", c as char),
                });
            }
        };
        i += 1;
        col += 1;
        out.push(ATok {
            kind,
            span: AuthoringSpan::new(line, start_col, start, i),
        });
    }
    Ok(out)
}

// ============================================================================
// Recursive-Descent Authoring Parser
// ============================================================================

struct AParser {
    toks: Vec<ATok>,
    pos: usize,
    pending_gt: bool,
}

impl AParser {
    fn new(toks: Vec<ATok>) -> Self {
        Self {
            toks,
            pos: 0,
            pending_gt: false,
        }
    }

    fn cur_span(&self) -> AuthoringSpan {
        self.toks
            .get(self.pos)
            .or_else(|| self.toks.last())
            .map_or_else(AuthoringSpan::default, |t| t.span)
    }

    fn peek(&self) -> Option<&ATokKind> {
        if self.pending_gt {
            return Some(&ATokKind::Op(CanonV4BinOp::Gt));
        }
        self.toks.get(self.pos).map(|t| &t.kind)
    }

    fn peek_n(&self, offset: usize) -> Option<&ATokKind> {
        if self.pending_gt {
            if offset == 0 {
                return Some(&ATokKind::Op(CanonV4BinOp::Gt));
            }
            return self.toks.get(self.pos + offset - 1).map(|t| &t.kind);
        }
        self.toks.get(self.pos + offset).map(|t| &t.kind)
    }

    fn next_tok(&mut self) -> Result<ATok, AuthoringError> {
        if self.pending_gt {
            self.pending_gt = false;
            return Ok(ATok {
                kind: ATokKind::Op(CanonV4BinOp::Gt),
                span: self.cur_span(),
            });
        }
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            Ok(t)
        } else {
            Err(AuthoringError::Parse {
                span: self.cur_span(),
                message: "unexpected end of input".into(),
            })
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if !self.pending_gt && matches!(self.peek(), Some(ATokKind::Word(w)) if w == kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<AuthoringSpan, AuthoringError> {
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Word(w) if w == kw => Ok(tok.span),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected keyword '{kw}', found {other:?}"),
            }),
        }
    }

    fn expect_ident(&mut self) -> Result<(String, AuthoringSpan), AuthoringError> {
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Word(w) => Ok((w, tok.span)),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected identifier, found {other:?}"),
            }),
        }
    }

    fn expect_num(&mut self) -> Result<(u64, AuthoringSpan), AuthoringError> {
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Num(v) => Ok((v, tok.span)),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected integer literal, found {other:?}"),
            }),
        }
    }

    fn expect_str(&mut self) -> Result<(String, AuthoringSpan), AuthoringError> {
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Str(s) => Ok((s, tok.span)),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected string literal, found {other:?}"),
            }),
        }
    }

    fn eat_pun(&mut self, ch: u8) -> bool {
        if !self.pending_gt && matches!(self.peek(), Some(ATokKind::Pun(c)) if *c == ch) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_pun(&mut self, ch: u8) -> Result<AuthoringSpan, AuthoringError> {
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Pun(c) if c == ch => Ok(tok.span),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected '{}', found {other:?}", ch as char),
            }),
        }
    }

    fn eat_op(&mut self, op: CanonV4BinOp) -> bool {
        if self.pending_gt {
            if op == CanonV4BinOp::Gt {
                self.pending_gt = false;
                return true;
            }
            return false;
        }
        if matches!(self.peek(), Some(ATokKind::Op(o)) if *o == op) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_op(&mut self, op: CanonV4BinOp) -> Result<AuthoringSpan, AuthoringError> {
        if op == CanonV4BinOp::Gt {
            if self.pending_gt {
                self.pending_gt = false;
                return Ok(self.cur_span());
            }
            if matches!(self.peek(), Some(ATokKind::Op(CanonV4BinOp::Shr))) {
                let sp = self.cur_span();
                self.pos += 1;
                self.pending_gt = true;
                return Ok(sp);
            }
        }
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Op(o) if o == op => Ok(tok.span),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected operator {op:?}, found {other:?}"),
            }),
        }
    }

    fn expect_dotdot(&mut self) -> Result<AuthoringSpan, AuthoringError> {
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::DotDot => Ok(tok.span),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected '..', found {other:?}"),
            }),
        }
    }

    fn eat_dotdot(&mut self) -> bool {
        if !self.pending_gt && matches!(self.peek(), Some(ATokKind::DotDot)) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eat_semi(&mut self) {
        let _ = self.eat_pun(b';');
    }

    fn parse_signed_i64(&mut self) -> Result<i64, AuthoringError> {
        let neg = self.eat_op(CanonV4BinOp::Sub);
        let (mag, span) = self.expect_num()?;
        if neg {
            if mag == (i64::MAX as u64) + 1 {
                Ok(i64::MIN)
            } else if mag <= i64::MAX as u64 {
                Ok(-(mag as i64))
            } else {
                Err(AuthoringError::Parse {
                    span,
                    message: "i64 negative literal overflow".into(),
                })
            }
        } else if mag <= i64::MAX as u64 {
            Ok(mag as i64)
        } else {
            Err(AuthoringError::Parse {
                span,
                message: "i64 positive literal overflow".into(),
            })
        }
    }

    fn parse_const_expr(&mut self, depth: usize) -> Result<ConstExpr, AuthoringError> {
        self.parse_const_add(depth)
    }

    fn parse_const_add(&mut self, depth: usize) -> Result<ConstExpr, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: "const expression nesting exceeds cap".into(),
        })?;
        let mut lhs = self.parse_const_mul(d)?;
        loop {
            if self.eat_op(CanonV4BinOp::Add) {
                let rhs = self.parse_const_mul(d)?;
                lhs = ConstExpr::BinOp {
                    op: CanonV4BinOp::Add,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
            } else if self.eat_op(CanonV4BinOp::Sub) {
                let rhs = self.parse_const_mul(d)?;
                lhs = ConstExpr::BinOp {
                    op: CanonV4BinOp::Sub,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_const_mul(&mut self, depth: usize) -> Result<ConstExpr, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: "const expression nesting exceeds cap".into(),
        })?;
        let mut lhs = self.parse_const_atom(d)?;
        loop {
            if self.eat_op(CanonV4BinOp::Mul) {
                let rhs = self.parse_const_atom(d)?;
                lhs = ConstExpr::BinOp {
                    op: CanonV4BinOp::Mul,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
            } else if self.eat_op(CanonV4BinOp::Div) {
                let rhs = self.parse_const_atom(d)?;
                lhs = ConstExpr::BinOp {
                    op: CanonV4BinOp::Div,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_const_atom(&mut self, depth: usize) -> Result<ConstExpr, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: "const expression nesting exceeds cap".into(),
        })?;
        if self.eat_pun(b'(') {
            let e = self.parse_const_expr(d)?;
            self.expect_pun(b')')?;
            return Ok(e);
        }
        let tok = self.next_tok()?;
        match tok.kind {
            ATokKind::Num(v) => Ok(ConstExpr::U64(v)),
            ATokKind::Word(w) => Ok(ConstExpr::Var(w)),
            other => Err(AuthoringError::Parse {
                span: tok.span,
                message: format!("expected compile-time integer/const identifier, found {other:?}"),
            }),
        }
    }

    fn parse_template_params(&mut self) -> Result<Vec<TemplateParam>, AuthoringError> {
        self.expect_op(CanonV4BinOp::Lt)?;
        let mut params = Vec::new();
        if self.eat_op(CanonV4BinOp::Gt) {
            return Ok(params);
        }
        loop {
            if self.eat_kw("const") {
                let (name, _) = self.expect_ident()?;
                self.expect_pun(b':')?;
                let (ty, span) = self.expect_ident()?;
                if !matches!(ty.as_str(), "U64" | "Nat" | "U8" | "Int") {
                    return Err(AuthoringError::Parse {
                        span,
                        message: format!(
                            "const parameter '{name}' must have compile-time integer type (U64/Nat/U8/Int), found '{ty}'"
                        ),
                    });
                }
                params.push(TemplateParam::Const { name, ty });
            } else {
                let (name, _) = self.expect_ident()?;
                params.push(TemplateParam::Type(name));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_op(CanonV4BinOp::Gt)?;
            break;
        }
        Ok(params)
    }

    fn parse_template_args(&mut self, depth: usize) -> Result<Vec<TemplateArg>, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: "template arg nesting exceeds cap".into(),
        })?;
        self.expect_op(CanonV4BinOp::Lt)?;
        let mut args = Vec::new();
        if self.eat_op(CanonV4BinOp::Gt) {
            return Ok(args);
        }
        loop {
            let span = self.cur_span();
            // Reject executable expressions like `let ...`, `if ...`, `fn(...)`, `{ ... }` in template args!
            let is_exec = matches!(
                self.peek(),
                Some(ATokKind::Word(w)) if matches!(w.as_str(), "let" | "if" | "match" | "forall" | "exists" | "best" | "fn")
            ) || matches!(self.peek(), Some(ATokKind::Pun(b'{' | b'[')))
                || (matches!(self.peek(), Some(ATokKind::Word(_)))
                    && matches!(self.peek_n(1), Some(ATokKind::Pun(b'('))));
            if is_exec {
                // Consume tokens until matching `,` or `>` so we report a crisp NonConstTemplateArg.
                let mut desc = Vec::new();
                let mut paren = 0usize;
                let mut brace = 0usize;
                let mut bracket = 0usize;
                while let Some(k) = self.peek().cloned() {
                    if paren == 0
                        && brace == 0
                        && bracket == 0
                        && matches!(
                            k,
                            ATokKind::Pun(b',')
                                | ATokKind::Op(CanonV4BinOp::Gt | CanonV4BinOp::Shr)
                        )
                    {
                        break;
                    }
                    let t = self.next_tok()?;
                    match &t.kind {
                        ATokKind::Pun(b'(') => paren += 1,
                        ATokKind::Pun(b')') => paren = paren.saturating_sub(1),
                        ATokKind::Pun(b'{') => brace += 1,
                        ATokKind::Pun(b'}') => brace = brace.saturating_sub(1),
                        ATokKind::Pun(b'[') => bracket += 1,
                        ATokKind::Pun(b']') => bracket = bracket.saturating_sub(1),
                        _ => {}
                    }
                    desc.push(format!("{:?}", t.kind));
                }
                args.push(TemplateArg::InvalidExpr {
                    desc: desc.join(" "),
                    span,
                });
            } else if matches!(self.peek(), Some(ATokKind::Num(_) | ATokKind::Pun(b'(')))
                || (matches!(self.peek(), Some(ATokKind::Word(_)))
                    && matches!(
                        self.peek_n(1),
                        Some(ATokKind::Op(
                            CanonV4BinOp::Add
                                | CanonV4BinOp::Sub
                                | CanonV4BinOp::Mul
                                | CanonV4BinOp::Div
                        ))
                    ))
            {
                let ce = self.parse_const_expr(d)?;
                args.push(TemplateArg::Const(ce));
            } else {
                let ty = self.parse_type(d)?;
                args.push(TemplateArg::Type(ty));
            }
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_op(CanonV4BinOp::Gt)?;
            break;
        }
        Ok(args)
    }

    fn parse_seq_bounds(&mut self, depth: usize) -> Result<(ConstExpr, ConstExpr), AuthoringError> {
        self.expect_pun(b'[')?;
        let first = self.parse_const_expr(depth)?;
        let (min_len, max_len) = if self.eat_dotdot() {
            let hi = self.parse_const_expr(depth)?;
            (first, hi)
        } else {
            (first.clone(), first)
        };
        self.expect_pun(b']')?;
        Ok((min_len, max_len))
    }

    fn parse_type(&mut self, depth: usize) -> Result<AType, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: format!("type nesting exceeds cap {MAX_AUTHORING_PARSE_DEPTH}"),
        })?;
        let (w, _span) = self.expect_ident()?;
        Ok(match w.as_str() {
            "Unit" => AType::Unit,
            "Bool" => AType::Bool,
            "U8" => AType::U8,
            "U64" => AType::U64,
            "I64" => AType::I64,
            "Int" => AType::Int,
            "Rat" => AType::Rat,
            "BitVec" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let width = self.parse_const_expr(d)?;
                self.expect_op(CanonV4BinOp::Gt)?;
                AType::BitVec(width)
            }
            "Seq" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let elem = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                let (min_len, max_len) = self.parse_seq_bounds(d)?;
                AType::Seq {
                    elem,
                    min_len,
                    max_len,
                }
            }
            "Bytes" => {
                let (min_len, max_len) = self.parse_seq_bounds(d)?;
                AType::Bytes { min_len, max_len }
            }
            "Map" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let key = Box::new(self.parse_type(d)?);
                self.expect_pun(b',')?;
                let val = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                self.expect_pun(b'[')?;
                let max_cap = self.parse_const_expr(d)?;
                self.expect_pun(b']')?;
                AType::Map { key, val, max_cap }
            }
            "Set" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let elem = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                let max_cap = if self.eat_pun(b'[') {
                    let c = self.parse_const_expr(d)?;
                    self.expect_pun(b']')?;
                    c
                } else {
                    ConstExpr::U64(256)
                };
                AType::Set { elem, max_cap }
            }
            "Result" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let ok = Box::new(self.parse_type(d)?);
                self.expect_pun(b',')?;
                let err = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                AType::Result { ok, err }
            }
            "Option" => {
                self.expect_op(CanonV4BinOp::Lt)?;
                let inner = Box::new(self.parse_type(d)?);
                self.expect_op(CanonV4BinOp::Gt)?;
                AType::Option(inner)
            }
            "linear" => AType::Linear(Box::new(self.parse_type(d)?)),
            "secret" => AType::Secret(Box::new(self.parse_type(d)?)),
            _ => {
                let args = if matches!(self.peek(), Some(ATokKind::Op(CanonV4BinOp::Lt))) {
                    self.parse_template_args(d)?
                } else {
                    Vec::new()
                };
                AType::Named { name: w, args }
            }
        })
    }

    // ---- Expression Precedence Climbing ----

    fn parse_expr(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let e = self.parse_iff(depth)?;
        if self.eat_kw("order") {
            let span = self.cur_span();
            self.expect_kw("by")?;
            let keys = self.parse_order_keys()?;
            let tie = if self.eat_kw("tie") {
                Some(self.parse_order_tie()?)
            } else {
                None
            };
            return Ok(AExpr::OrderBy {
                source: Box::new(e),
                keys,
                tie,
                span,
            });
        }
        Ok(e)
    }

    fn parse_order_keys(&mut self) -> Result<Vec<OrderKey>, AuthoringError> {
        let mut keys = Vec::new();
        if self.eat_pun(b'(') {
            loop {
                let (field, _) = self.expect_ident()?;
                let dir = if self.eat_kw("desc") {
                    SortDir::Desc
                } else {
                    let _ = self.eat_kw("asc");
                    SortDir::Asc
                };
                keys.push(OrderKey { field, dir });
                if self.eat_pun(b',') {
                    continue;
                }
                self.expect_pun(b')')?;
                break;
            }
        } else {
            let (field, _) = self.expect_ident()?;
            let dir = if self.eat_kw("desc") {
                SortDir::Desc
            } else {
                let _ = self.eat_kw("asc");
                SortDir::Asc
            };
            keys.push(OrderKey { field, dir });
        }
        if keys.is_empty() {
            return Err(AuthoringError::Parse {
                span: self.cur_span(),
                message: "`order by` requires at least one sort key".into(),
            });
        }
        Ok(keys)
    }

    fn parse_order_tie(&mut self) -> Result<OrderTie, AuthoringError> {
        let (w, _span) = self.expect_ident()?;
        Ok(match w.as_str() {
            "lexicographic" => OrderTie::Lexicographic,
            "smallest" => OrderTie::Smallest,
            "largest" => OrderTie::Largest,
            "unique" => OrderTie::Unique,
            "any" => OrderTie::Any,
            other => {
                if let Some(field) = other.strip_suffix("_asc")
                    && !field.is_empty()
                {
                    OrderTie::FieldAsc(field.to_string())
                } else if let Some(field) = other.strip_suffix("_desc")
                    && !field.is_empty()
                {
                    OrderTie::FieldDesc(field.to_string())
                } else if self.eat_kw("desc") {
                    OrderTie::FieldDesc(other.to_string())
                } else {
                    let _ = self.eat_kw("asc");
                    OrderTie::FieldAsc(other.to_string())
                }
            }
        })
    }

    fn parse_iff(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: "expression nesting exceeds cap".into(),
        })?;
        let mut lhs = self.parse_imp(d)?;
        while self.eat_op(CanonV4BinOp::Iff) {
            let rhs = self.parse_imp(d)?;
            lhs = AExpr::BinOp {
                op: CanonV4BinOp::Iff,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_imp(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let lhs = self.parse_or(depth)?;
        if self.eat_op(CanonV4BinOp::Imp) {
            let rhs = self.parse_imp(depth)?;
            return Ok(AExpr::BinOp {
                op: CanonV4BinOp::Imp,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            });
        }
        Ok(lhs)
    }

    fn parse_or(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_and(depth)?;
        while self.eat_op(CanonV4BinOp::Or) {
            let rhs = self.parse_and(depth)?;
            lhs = AExpr::BinOp {
                op: CanonV4BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_cmp(depth)?;
        while self.eat_op(CanonV4BinOp::And) {
            let rhs = self.parse_cmp(depth)?;
            lhs = AExpr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_bitor(depth)?;
        while let Some(ATokKind::Op(
            o @ (CanonV4BinOp::Eq
            | CanonV4BinOp::Ne
            | CanonV4BinOp::Lt
            | CanonV4BinOp::Le
            | CanonV4BinOp::Gt
            | CanonV4BinOp::Ge),
        )) = self.peek()
        {
            let op = *o;
            self.pos += 1;
            let rhs = self.parse_bitor(depth)?;
            lhs = AExpr::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_bitxor(depth)?;
        while self.eat_op(CanonV4BinOp::BitOr) {
            let rhs = self.parse_bitxor(depth)?;
            lhs = AExpr::BinOp {
                op: CanonV4BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_bitand(depth)?;
        while self.eat_op(CanonV4BinOp::BitXor) {
            let rhs = self.parse_bitand(depth)?;
            lhs = AExpr::BinOp {
                op: CanonV4BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_shift(depth)?;
        while self.eat_op(CanonV4BinOp::BitAnd) {
            let rhs = self.parse_shift(depth)?;
            lhs = AExpr::BinOp {
                op: CanonV4BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_add(depth)?;
        while let Some(ATokKind::Op(o @ (CanonV4BinOp::Shl | CanonV4BinOp::Shr))) = self.peek() {
            let op = *o;
            self.pos += 1;
            let rhs = self.parse_add(depth)?;
            lhs = AExpr::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_mul(depth)?;
        while let Some(ATokKind::Op(o @ (CanonV4BinOp::Add | CanonV4BinOp::Sub))) = self.peek() {
            let op = *o;
            self.pos += 1;
            let rhs = self.parse_mul(depth)?;
            lhs = AExpr::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut lhs = self.parse_unary(depth)?;
        while let Some(ATokKind::Op(
            o @ (CanonV4BinOp::Mul | CanonV4BinOp::Div | CanonV4BinOp::Mod),
        )) = self.peek()
        {
            let op = *o;
            let op_span = self.cur_span();
            self.pos += 1;
            let rhs = self.parse_unary(depth)?;
            // Convert non-integral positive rational literal `11/10` (e.g., `11/10 * optimum`)
            // into canonical `RatLit { num, den }` (rejecting `/ 0`).
            if op == CanonV4BinOp::Div
                && let (AExpr::U64Lit(n), AExpr::U64Lit(d)) = (&lhs, &rhs)
            {
                if *d == 0 {
                    return Err(AuthoringError::Semantic {
                        span: op_span,
                        message: "division by zero in rational literal".into(),
                    });
                }
                if *d > 1 && *n % *d != 0 && *n <= i64::MAX as u64 {
                    let g = gcd_u64(*n, *d);
                    lhs = AExpr::RatLit {
                        num: (*n / g) as i64,
                        den: *d / g,
                    };
                    continue;
                }
            }
            lhs = AExpr::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: "expression nesting exceeds cap".into(),
        })?;
        if self.eat_pun(b'!') {
            return Ok(AExpr::UnOp {
                op: CanonV4UnOp::Not,
                arg: Box::new(self.parse_unary(d)?),
            });
        }
        if self.eat_pun(b'~') {
            return Ok(AExpr::UnOp {
                op: CanonV4UnOp::BitNot,
                arg: Box::new(self.parse_unary(d)?),
            });
        }
        if self.eat_op(CanonV4BinOp::Sub) {
            return Ok(AExpr::UnOp {
                op: CanonV4UnOp::Neg,
                arg: Box::new(self.parse_unary(d)?),
            });
        }
        self.parse_postfix(d)
    }

    fn parse_postfix(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let mut base = self.parse_atom(depth)?;
        let mut pdepth = depth;
        loop {
            if self.eat_pun(b'\'') {
                if let AExpr::Var(nm) = base {
                    base = AExpr::Prime(nm);
                } else {
                    return Err(AuthoringError::Parse {
                        span: self.cur_span(),
                        message: "post-state prime `'` is only valid on state variable names"
                            .into(),
                    });
                }
            } else if self.eat_pun(b'.') {
                pdepth = pdepth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
                    span: self.cur_span(),
                    message: "expression nesting exceeds cap".into(),
                })?;
                let (field, _) = self.expect_ident()?;
                base = AExpr::Field {
                    base: Box::new(base),
                    field,
                };
            } else if self.eat_pun(b'[') {
                pdepth = pdepth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
                    span: self.cur_span(),
                    message: "expression nesting exceeds cap".into(),
                })?;
                let idx = Box::new(self.parse_expr(pdepth)?);
                self.expect_pun(b']')?;
                base = AExpr::Index {
                    base: Box::new(base),
                    idx,
                };
            } else {
                break;
            }
        }
        Ok(base)
    }

    fn parse_atom(&mut self, depth: usize) -> Result<AExpr, AuthoringError> {
        let d = depth.checked_sub(1).ok_or_else(|| AuthoringError::Parse {
            span: self.cur_span(),
            message: format!("expression nesting exceeds cap {MAX_AUTHORING_PARSE_DEPTH}"),
        })?;
        let span = self.cur_span();
        match self.peek().cloned() {
            Some(ATokKind::Pun(b'(')) => {
                self.pos += 1;
                if self.eat_pun(b')') {
                    return Ok(AExpr::UnitLit);
                }
                let inner = self.parse_expr(d)?;
                self.expect_pun(b')')?;
                Ok(inner)
            }
            Some(ATokKind::Pun(b'[')) => {
                // Bounded sequence comprehension: `[expr for x in src (where pred)?]`
                self.pos += 1;
                let elem_expr = Box::new(self.parse_expr(d)?);
                self.expect_kw("for")?;
                let (var, _) = self.expect_ident()?;
                self.expect_kw("in")?;
                let source = Box::new(self.parse_expr(d)?);
                let filter = if self.eat_kw("where") {
                    Some(Box::new(self.parse_expr(d)?))
                } else {
                    None
                };
                self.expect_pun(b']')?;
                Ok(AExpr::Comprehension {
                    elem_expr,
                    var,
                    source,
                    filter,
                    span,
                })
            }
            Some(ATokKind::Num(v)) => {
                self.pos += 1;
                Ok(AExpr::U64Lit(v))
            }
            Some(ATokKind::Str(s)) => {
                self.pos += 1;
                Ok(AExpr::StrLit(s))
            }
            Some(ATokKind::Word(w)) => {
                self.pos += 1;
                match w.as_str() {
                    "true" => Ok(AExpr::BoolLit(true)),
                    "false" => Ok(AExpr::BoolLit(false)),
                    "i64" if self.eat_pun(b'(') => {
                        let v = self.parse_signed_i64()?;
                        self.expect_pun(b')')?;
                        Ok(AExpr::I64Lit(v))
                    }
                    "rat" if self.eat_pun(b'(') => {
                        let num = self.parse_signed_i64()?;
                        self.expect_op(CanonV4BinOp::Div)?;
                        let (den, dspan) = self.expect_num()?;
                        self.expect_pun(b')')?;
                        if den == 0 {
                            return Err(AuthoringError::Semantic {
                                span: dspan,
                                message: "rational denominator cannot be zero".into(),
                            });
                        }
                        let (cnum, cden) = if num == 0 {
                            (0, 1)
                        } else {
                            let g = gcd_u64(num.unsigned_abs(), den);
                            (num / (g as i64), den / g)
                        };
                        Ok(AExpr::RatLit {
                            num: cnum,
                            den: cden,
                        })
                    }
                    "old" if self.eat_pun(b'(') => {
                        let (nm, _) = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        Ok(AExpr::Old(nm))
                    }
                    "next" if self.eat_pun(b'(') => {
                        let (nm, _) = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        Ok(AExpr::Next(nm))
                    }
                    "let" => {
                        let parens = self.eat_pun(b'(');
                        let (name, _) = self.expect_ident()?;
                        self.expect_pun(b'=')?;
                        let val = Box::new(self.parse_expr(d)?);
                        if parens {
                            self.expect_pun(b')')?;
                        }
                        self.expect_kw("in")?;
                        let body = Box::new(self.parse_expr(d)?);
                        Ok(AExpr::Let { name, val, body })
                    }
                    "if" => {
                        let cond = Box::new(self.parse_expr(d)?);
                        self.expect_kw("then")?;
                        let then_e = Box::new(self.parse_expr(d)?);
                        self.expect_kw("else")?;
                        let else_e = Box::new(self.parse_expr(d)?);
                        Ok(AExpr::If {
                            cond,
                            then_e,
                            else_e,
                        })
                    }
                    "match" => {
                        let scrut = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b'{')?;
                        let mut arms = Vec::new();
                        while !self.eat_pun(b'}') {
                            let (ctor, _) = self.expect_ident()?;
                            let mut binds = Vec::new();
                            if self.eat_pun(b'(') && !self.eat_pun(b')') {
                                loop {
                                    let (b, _) = self.expect_ident()?;
                                    binds.push(b);
                                    if self.eat_pun(b',') {
                                        continue;
                                    }
                                    self.expect_pun(b')')?;
                                    break;
                                }
                            }
                            self.expect_op(CanonV4BinOp::Imp)?;
                            let body = self.parse_expr(d)?;
                            self.eat_semi();
                            let _ = self.eat_pun(b',');
                            arms.push((ctor, binds, body));
                        }
                        if arms.is_empty() {
                            return Err(AuthoringError::Parse {
                                span,
                                message: "`match` requires at least one arm".into(),
                            });
                        }
                        Ok(AExpr::Match { scrut, arms })
                    }
                    "best" => self.parse_best_expr(span, d),
                    "distinct" if self.eat_pun(b'(') => {
                        let src = Box::new(self.parse_expr(d)?);
                        self.expect_pun(b')')?;
                        Ok(AExpr::Distinct { source: src, span })
                    }
                    "group" => {
                        let (var, _) = self.expect_ident()?;
                        self.expect_kw("in")?;
                        let source = Box::new(self.parse_expr(d)?);
                        self.expect_kw("by")?;
                        let key_expr = Box::new(self.parse_expr(d)?);
                        Ok(AExpr::GroupBy {
                            var,
                            source,
                            key_expr,
                            span,
                        })
                    }
                    q @ ("forall" | "exists" | "sum" | "count")
                        if matches!(self.peek(), Some(ATokKind::Pun(b'(')))
                            || (matches!(self.peek(), Some(ATokKind::Word(_)))
                                && matches!(self.peek_n(1), Some(ATokKind::Word(nx)) if nx == "in")) =>
                    {
                        self.parse_quant_or_agg(q, span, d)
                    }
                    _ if self.eat_pun(b'(') => {
                        let mut args = Vec::new();
                        if !self.eat_pun(b')') {
                            loop {
                                args.push(self.parse_expr(d)?);
                                if self.eat_pun(b',') {
                                    continue;
                                }
                                self.expect_pun(b')')?;
                                break;
                            }
                        }
                        Ok(AExpr::Call { func: w, args })
                    }
                    _ => Ok(AExpr::Var(w)),
                }
            }
            other => Err(AuthoringError::Parse {
                span,
                message: format!("expected expression, found {other:?}"),
            }),
        }
    }

    fn parse_quant_or_agg(
        &mut self,
        q: &str,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<AExpr, AuthoringError> {
        let kind = match q {
            "forall" => CanonV4QuantKind::Forall,
            "exists" => CanonV4QuantKind::Exists,
            "sum" => CanonV4QuantKind::Sum,
            _ => CanonV4QuantKind::Count,
        };
        let has_paren = self.eat_pun(b'(');
        // Check for canonical quantifier form: `quant var in lo .. hi : body`
        let is_range_quant = matches!(self.peek(), Some(ATokKind::Word(_)))
            && matches!(self.peek_n(1), Some(ATokKind::Word(w)) if w == "in");
        if is_range_quant {
            let (var, _) = self.expect_ident()?;
            self.expect_kw("in")?;
            let lo = Box::new(self.parse_expr(depth)?);
            self.expect_dotdot()?;
            let hi = Box::new(self.parse_expr(depth)?);
            self.expect_pun(b':')?;
            let body = Box::new(self.parse_expr(depth)?);
            if has_paren {
                self.expect_pun(b')')?;
            }
            return Ok(AExpr::Quant {
                kind,
                var,
                lo,
                hi,
                body,
            });
        }

        // Comprehension-style aggregation: `sum(e.diff for e in src [where p] [group by k])`
        // or plain function call `sum(xs)` / `count(xs)`
        if has_paren && matches!(kind, CanonV4QuantKind::Sum | CanonV4QuantKind::Count) {
            let first = self.parse_expr(depth)?;
            if self.eat_kw("for") {
                let (var, _) = self.expect_ident()?;
                self.expect_kw("in")?;
                let source = Box::new(self.parse_expr(depth)?);
                let range_hi = if self.eat_dotdot() {
                    Some(Box::new(self.parse_expr(depth)?))
                } else {
                    None
                };
                let filter = if self.eat_kw("where") {
                    Some(Box::new(self.parse_expr(depth)?))
                } else {
                    None
                };
                let group_by = if self.eat_kw("group") {
                    self.expect_kw("by")?;
                    Some(Box::new(self.parse_expr(depth)?))
                } else {
                    None
                };
                self.expect_pun(b')')?;
                return Ok(AExpr::AggComp {
                    kind,
                    elem_expr: Box::new(first),
                    var,
                    source,
                    range_hi,
                    filter,
                    group_by,
                    span,
                });
            }
            let mut args = vec![first];
            while self.eat_pun(b',') {
                args.push(self.parse_expr(depth)?);
            }
            self.expect_pun(b')')?;
            return Ok(AExpr::Call {
                func: q.to_string(),
                args,
            });
        }

        Err(AuthoringError::Parse {
            span,
            message: format!("malformed '{q}' quantifier/aggregation expression"),
        })
    }

    fn parse_best_expr(
        &mut self,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<AExpr, AuthoringError> {
        self.expect_pun(b'{')?;
        let (var, _) = self.expect_ident()?;
        self.expect_pun(b':')?;
        let domain_ty = self.parse_type(depth)?;
        let explicit_range = if self.eat_kw("in") {
            let lo = Box::new(self.parse_expr(depth)?);
            self.expect_dotdot()?;
            let hi = Box::new(self.parse_expr(depth)?);
            Some((lo, hi))
        } else {
            None
        };
        let where_pred = if self.eat_kw("where") {
            Box::new(self.parse_expr(depth)?)
        } else {
            Box::new(AExpr::BoolLit(true))
        };
        let dir = if self.eat_kw("minimize") {
            OptDir::Minimize
        } else if self.eat_kw("maximize") {
            OptDir::Maximize
        } else {
            return Err(AuthoringError::Parse {
                span: self.cur_span(),
                message: "`best` requires `minimize` or `maximize` objective".into(),
            });
        };
        let mut objectives = Vec::new();
        if self.eat_pun(b'(') {
            loop {
                objectives.push(self.parse_expr(depth)?);
                if self.eat_pun(b',') {
                    continue;
                }
                self.expect_pun(b')')?;
                break;
            }
        } else {
            objectives.push(self.parse_expr(depth)?);
        }
        let mut tie = CanonV4TiePolicy::Lexicographic;
        let mut empty = None;
        loop {
            if self.eat_kw("tie") {
                let (tw, tspan) = self.expect_ident()?;
                tie = parse_tie_policy_kw(&tw, tspan)?;
                self.eat_semi();
            } else if self.eat_kw("empty") {
                let (ew, espan) = self.expect_ident()?;
                empty = Some(match ew.as_str() {
                    "None" => BestEmptyOutcome::NoneVal,
                    "Reject" | "Err" => {
                        self.expect_pun(b'(')?;
                        let (code, _) = self.expect_ident()?;
                        self.expect_pun(b')')?;
                        BestEmptyOutcome::Reject(code)
                    }
                    other => {
                        return Err(AuthoringError::Parse {
                            span: espan,
                            message: format!(
                                "expected `None` or `Reject(Code)` after `empty`, found '{other}'"
                            ),
                        });
                    }
                });
                self.eat_semi();
            } else {
                break;
            }
        }
        self.expect_pun(b'}')?;
        Ok(AExpr::Best {
            var,
            domain_ty,
            explicit_range,
            where_pred,
            dir,
            objectives,
            tie,
            empty,
            span,
        })
    }

    // ---- Declarations ----

    fn parse_params(&mut self) -> Result<Vec<AParam>, AuthoringError> {
        self.expect_pun(b'(')?;
        let mut out = Vec::new();
        if self.eat_pun(b')') {
            return Ok(out);
        }
        loop {
            let (name, span) = self.expect_ident()?;
            self.expect_pun(b':')?;
            let ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
            out.push(AParam { name, ty, span });
            if self.eat_pun(b',') {
                continue;
            }
            self.expect_pun(b')')?;
            break;
        }
        Ok(out)
    }

    fn parse_type_alias(&mut self, span: AuthoringSpan) -> Result<TypeAliasDecl, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        let params = if matches!(self.peek(), Some(ATokKind::Op(CanonV4BinOp::Lt))) {
            self.parse_template_params()?
        } else {
            Vec::new()
        };
        self.expect_pun(b'=')?;
        let base_ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
        let refinement = if self.eat_kw("where") {
            Some(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?)
        } else {
            None
        };
        self.eat_semi();
        Ok(TypeAliasDecl {
            name,
            params,
            base_ty,
            refinement,
            span,
        })
    }

    fn parse_view_decl(&mut self, span: AuthoringSpan) -> Result<AViewDecl, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        let params = if matches!(self.peek(), Some(ATokKind::Pun(b'('))) {
            self.parse_params()?
        } else {
            Vec::new()
        };
        self.expect_pun(b'=')?;
        let body = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        Ok(AViewDecl {
            name,
            params,
            body,
            span,
        })
    }

    fn parse_pure(&mut self, span: AuthoringSpan) -> Result<APure, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        let params = self.parse_params()?;
        self.expect_op(CanonV4BinOp::Imp)?;
        let ret_ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
        self.expect_pun(b'{')?;
        let mut lets = Vec::new();
        let mut doms = Vec::new();
        let mut accept = None;
        let mut ensures = Vec::new();
        let mut assumes = Vec::new();
        let mut tie = None;
        while !self.eat_pun(b'}') {
            if self.eat_kw("let") {
                let (v, _) = self.expect_ident()?;
                self.expect_pun(b'=')?;
                let e = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
                self.eat_semi();
                lets.push((v, e));
            } else if self.eat_kw("dom") || self.eat_kw("require") {
                doms.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("accept") {
                self.expect_kw("iff")?;
                accept = Some(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("ensure") {
                ensures.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("assume") {
                assumes.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("tie") {
                let (tw, tspan) = self.expect_ident()?;
                tie = Some(parse_tie_policy_kw(&tw, tspan)?);
                self.eat_semi();
            } else {
                let tok = self.next_tok()?;
                return Err(AuthoringError::Parse {
                    span: tok.span,
                    message: format!("unexpected token {:?} inside pure/spec body", tok.kind),
                });
            }
        }
        Ok(APure {
            name,
            params,
            ret_ty,
            lets,
            doms,
            accept,
            ensures,
            assumes,
            tie,
            span,
        })
    }

    fn parse_transition_body(
        &mut self,
        name: String,
        span: AuthoringSpan,
    ) -> Result<ATransition, AuthoringError> {
        self.expect_pun(b'{')?;
        let mut tr = ATransition {
            name,
            local_types: Vec::new(),
            views: Vec::new(),
            states: Vec::new(),
            handlers: Vec::new(),
            invariants: Vec::new(),
            conserves: Vec::new(),
            uniques: Vec::new(),
            preserves: Vec::new(),
            nondecreasings: Vec::new(),
            nonincreasings: Vec::new(),
            assumes: Vec::new(),
            releases: Vec::new(),
            nested_instantiations: Vec::new(),
            span,
        };
        while !self.eat_pun(b'}') {
            let item_span = self.cur_span();
            if self.eat_kw("type") {
                tr.local_types.push(self.parse_type_alias(item_span)?);
            } else if self.eat_kw("view") {
                tr.views.push(self.parse_view_decl(item_span)?);
            } else if self.eat_kw("state") {
                let (dw, dspan) = self.expect_ident()?;
                let durability = match dw.as_str() {
                    "durable" => CanonV4Durability::Durable,
                    "ephemeral" => CanonV4Durability::Ephemeral,
                    "secret" => CanonV4Durability::Secret,
                    o => {
                        return Err(AuthoringError::Parse {
                            span: dspan,
                            message: format!("unknown state durability '{o}'"),
                        });
                    }
                };
                let (sname, _) = self.expect_ident()?;
                self.expect_pun(b':')?;
                let ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
                self.expect_pun(b'=')?;
                let init = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
                self.eat_semi();
                tr.states.push(AStateField {
                    durability,
                    name: sname,
                    ty,
                    init,
                    span: item_span,
                });
            } else if self.eat_kw("on") {
                tr.handlers.push(self.parse_handler(item_span)?);
            } else if self.eat_kw("invariant") {
                tr.invariants
                    .push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("conserve") {
                tr.conserves
                    .push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, item_span));
                self.eat_semi();
            } else if self.eat_kw("unique") {
                tr.uniques
                    .push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, item_span));
                self.eat_semi();
            } else if self.eat_kw("preserves") {
                tr.preserves
                    .push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, item_span));
                self.eat_semi();
            } else if self.eat_kw("nondecreasing") {
                tr.nondecreasings
                    .push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, item_span));
                self.eat_semi();
            } else if self.eat_kw("nonincreasing") {
                tr.nonincreasings
                    .push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, item_span));
                self.eat_semi();
            } else if self.eat_kw("assume") {
                tr.assumes
                    .push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, item_span));
                self.eat_semi();
            } else if self.eat_kw("release") {
                tr.releases.push(self.parse_release(item_span)?);
            } else if self.eat_kw("instantiate") {
                tr.nested_instantiations
                    .push(self.parse_instantiate(item_span)?);
            } else {
                let tok = self.next_tok()?;
                return Err(AuthoringError::Parse {
                    span: tok.span,
                    message: format!("unexpected token {:?} inside machine/transition", tok.kind),
                });
            }
        }
        Ok(tr)
    }

    fn parse_handler(&mut self, span: AuthoringSpan) -> Result<AHandler, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        let params = self.parse_params()?;
        self.expect_op(CanonV4BinOp::Imp)?;
        self.expect_kw("Result")?;
        self.expect_op(CanonV4BinOp::Lt)?;
        let ok_ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
        self.expect_pun(b',')?;
        let err_ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
        self.expect_op(CanonV4BinOp::Gt)?;
        self.expect_pun(b'{')?;
        let mut lets = Vec::new();
        let mut doms = Vec::new();
        let mut accept = None;
        let mut changes = None;
        let mut emits = Vec::new();
        let mut ensures = Vec::new();
        let mut assumes = Vec::new();
        while !self.eat_pun(b'}') {
            if self.eat_kw("let") {
                let (v, _) = self.expect_ident()?;
                self.expect_pun(b'=')?;
                let e = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
                self.eat_semi();
                lets.push((v, e));
            } else if self.eat_kw("dom") || self.eat_kw("require") {
                doms.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("accept") {
                self.expect_kw("iff")?;
                accept = Some(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("changes") {
                self.expect_kw("only")?;
                let mut list = Vec::new();
                if !self.eat_pun(b';') {
                    // Check if next token starts another handler clause keyword or `}`
                    while let Some(ATokKind::Word(w)) = self.peek().cloned() {
                        if matches!(
                            w.as_str(),
                            "dom"
                                | "require"
                                | "accept"
                                | "changes"
                                | "emit"
                                | "ensure"
                                | "assume"
                                | "let"
                        ) {
                            break;
                        }
                        self.pos += 1;
                        list.push(w);
                        if !self.eat_pun(b',') {
                            break;
                        }
                    }
                    self.eat_semi();
                }
                changes = Some(list);
            } else if self.eat_kw("emit") {
                if !self.eat_pun(b';') {
                    loop {
                        let (ename, _) = self.expect_ident()?;
                        self.expect_pun(b'(')?;
                        let mut args = Vec::new();
                        if !self.eat_pun(b')') {
                            loop {
                                args.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                                if self.eat_pun(b',') {
                                    continue;
                                }
                                self.expect_pun(b')')?;
                                break;
                            }
                        }
                        emits.push(AEffectCall { name: ename, args });
                        if emits.len() > CANON_V4_MAX_EFFECTS_PER_STEP {
                            return Err(AuthoringError::Parse {
                                span,
                                message: format!(
                                    "handler exceeds max {CANON_V4_MAX_EFFECTS_PER_STEP} effects"
                                ),
                            });
                        }
                        if !self.eat_pun(b',') {
                            break;
                        }
                    }
                    self.eat_semi();
                }
            } else if self.eat_kw("ensure") {
                ensures.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else if self.eat_kw("assume") {
                assumes.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else {
                let tok = self.next_tok()?;
                return Err(AuthoringError::Parse {
                    span: tok.span,
                    message: format!("unexpected token {:?} inside handler '{name}'", tok.kind),
                });
            }
        }
        Ok(AHandler {
            name,
            params,
            ok_ty,
            err_ty,
            lets,
            doms,
            accept,
            changes,
            emits,
            ensures,
            assumes,
            span,
        })
    }

    fn parse_release(&mut self, span: AuthoringSpan) -> Result<ARelease, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        self.expect_kw("on")?;
        let (handler, _) = self.expect_ident()?;
        let when_e = if self.eat_kw("when") {
            self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?
        } else {
            let _ = self.eat_kw("accepted");
            if self.eat_kw("to") {
                let _ = self.expect_ident()?;
            }
            AExpr::BoolLit(true)
        };
        if !self.eat_kw("reveal") {
            self.expect_pun(b'=')?;
        }
        let reveal_e = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        Ok(ARelease {
            name,
            handler,
            when_e,
            reveal_e,
            span,
        })
    }

    fn parse_birel(&mut self, span: AuthoringSpan) -> Result<ABiRel, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        self.expect_pun(b'(')?;
        let (a_name, _) = self.expect_ident()?;
        self.expect_pun(b':')?;
        let a_ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
        self.expect_op(CanonV4BinOp::Iff)?;
        let (b_name, _) = self.expect_ident()?;
        self.expect_pun(b':')?;
        let b_ty = self.parse_type(MAX_AUTHORING_PARSE_DEPTH)?;
        self.expect_pun(b')')?;
        self.expect_pun(b'{')?;
        self.expect_kw("dom_fwd")?;
        let dom_fwd = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        self.expect_kw("dom_inv")?;
        let dom_inv = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        self.expect_kw("canon_a")?;
        let canon_a = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        self.expect_kw("canon_b")?;
        let canon_b = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        self.expect_kw("rel")?;
        let rel = self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?;
        self.eat_semi();
        self.expect_pun(b'}')?;
        Ok(ABiRel {
            name,
            a_name,
            a_ty,
            b_name,
            b_ty,
            dom_fwd,
            dom_inv,
            canon_a,
            canon_b,
            rel,
            span,
        })
    }

    fn parse_compose(&mut self, span: AuthoringSpan) -> Result<ACompose, AuthoringError> {
        let (name, _) = self.expect_ident()?;
        self.expect_pun(b'{')?;
        let mut children = Vec::new();
        let mut routes = Vec::new();
        let mut invariants = Vec::new();
        while !self.eat_pun(b'}') {
            if self.eat_kw("child") {
                let (alias, _) = self.expect_ident()?;
                self.expect_pun(b':')?;
                let (hex, hspan) = self.expect_str()?;
                if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                    return Err(AuthoringError::Parse {
                        span: hspan,
                        message: "compose child behavior_id must be 64 lowercase hex chars".into(),
                    });
                }
                self.eat_semi();
                children.push(CanonV4Child {
                    alias,
                    behavior_id_hex: hex,
                });
            } else if self.eat_kw("route") {
                let (src_alias, _) = self.expect_ident()?;
                self.expect_pun(b'.')?;
                let (src_eff, _) = self.expect_ident()?;
                self.expect_op(CanonV4BinOp::Imp)?;
                let (dst_alias, _) = self.expect_ident()?;
                self.expect_pun(b'.')?;
                let (dst_cmd, _) = self.expect_ident()?;
                self.eat_semi();
                routes.push(CanonV4Route {
                    src_alias,
                    src_eff,
                    dst_alias,
                    dst_cmd,
                });
            } else if self.eat_kw("invariant") {
                invariants.push(self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?);
                self.eat_semi();
            } else {
                let tok = self.next_tok()?;
                return Err(AuthoringError::Parse {
                    span: tok.span,
                    message: format!("unexpected token {:?} in compose", tok.kind),
                });
            }
        }
        Ok(ACompose {
            name,
            children,
            routes,
            invariants,
            span,
        })
    }

    fn parse_template(&mut self, span: AuthoringSpan) -> Result<ATemplate, AuthoringError> {
        // Supports BOTH:
        //   1. `template <T, const CAP : U64> machine Queue { ... }`
        //   2. `template Queue<T, const CAP : U64> { ... }`
        if matches!(self.peek(), Some(ATokKind::Op(CanonV4BinOp::Lt))) {
            let params = self.parse_template_params()?;
            let bspan = self.cur_span();
            let (body, name) = if self.eat_kw("pure") || self.eat_kw("spec") {
                let p = self.parse_pure(bspan)?;
                let nm = p.name.clone();
                (ABehavior::Pure(Box::new(p)), nm)
            } else if self.eat_kw("machine") || self.eat_kw("transition") {
                let (nm, _) = self.expect_ident()?;
                let tr = self.parse_transition_body(nm.clone(), bspan)?;
                (ABehavior::Transition(Box::new(tr)), nm)
            } else if self.eat_kw("birel") || self.eat_kw("relate") {
                let b = self.parse_birel(bspan)?;
                let nm = b.name.clone();
                (ABehavior::BiRel(Box::new(b)), nm)
            } else if self.eat_kw("compose") {
                let c = self.parse_compose(bspan)?;
                let nm = c.name.clone();
                (ABehavior::Compose(Box::new(c)), nm)
            } else {
                return Err(AuthoringError::Parse {
                    span: bspan,
                    message:
                        "expected pure|spec|machine|transition|birel|compose after template <...>"
                            .into(),
                });
            };
            Ok(ATemplate {
                name,
                params,
                body,
                span,
            })
        } else {
            let (name, _) = self.expect_ident()?;
            let params = self.parse_template_params()?;
            // If `{ machine ... }` or `{ pure ... }`, unwrap inner decl; else treat as transition body!
            if matches!(self.peek(), Some(ATokKind::Pun(b'{'))) {
                let is_wrapped = matches!(
                    self.peek_n(1),
                    Some(ATokKind::Word(w))
                        if matches!(w.as_str(), "pure" | "spec" | "machine" | "transition" | "birel" | "relate" | "compose")
                );
                if is_wrapped {
                    self.expect_pun(b'{')?;
                    let bspan = self.cur_span();
                    let body = if self.eat_kw("pure") || self.eat_kw("spec") {
                        ABehavior::Pure(Box::new(self.parse_pure(bspan)?))
                    } else if self.eat_kw("machine") || self.eat_kw("transition") {
                        let (inner_nm, _) = self.expect_ident()?;
                        ABehavior::Transition(Box::new(
                            self.parse_transition_body(inner_nm, bspan)?,
                        ))
                    } else if self.eat_kw("birel") || self.eat_kw("relate") {
                        ABehavior::BiRel(Box::new(self.parse_birel(bspan)?))
                    } else {
                        self.expect_kw("compose")?;
                        ABehavior::Compose(Box::new(self.parse_compose(bspan)?))
                    };
                    self.expect_pun(b'}')?;
                    return Ok(ATemplate {
                        name,
                        params,
                        body,
                        span,
                    });
                }
            }
            let tr = self.parse_transition_body(name.clone(), span)?;
            Ok(ATemplate {
                name,
                params,
                body: ABehavior::Transition(Box::new(tr)),
                span,
            })
        }
    }

    fn parse_instantiate(&mut self, span: AuthoringSpan) -> Result<AInstantiate, AuthoringError> {
        let (template_name, _) = self.expect_ident()?;
        let args = if matches!(self.peek(), Some(ATokKind::Op(CanonV4BinOp::Lt))) {
            self.parse_template_args(MAX_AUTHORING_PARSE_DEPTH)?
        } else {
            Vec::new()
        };
        let alias_name = if self.eat_kw("as") {
            self.expect_ident()?.0
        } else {
            template_name.clone()
        };
        let mut extra_invariants = Vec::new();
        let mut extra_ensures = Vec::new();
        let mut extra_assumes = Vec::new();
        let mut extra_views = Vec::new();
        let mut deploy = None;
        if self.eat_pun(b'{') {
            while !self.eat_pun(b'}') {
                let sp = self.cur_span();
                if self.eat_kw("invariant") {
                    extra_invariants.push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, sp));
                    self.eat_semi();
                } else if self.eat_kw("ensure") {
                    extra_ensures.push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, sp));
                    self.eat_semi();
                } else if self.eat_kw("assume") {
                    extra_assumes.push((self.parse_expr(MAX_AUTHORING_PARSE_DEPTH)?, sp));
                    self.eat_semi();
                } else if self.eat_kw("view") {
                    extra_views.push(self.parse_view_decl(sp)?);
                } else if self.eat_kw("deploy") {
                    deploy = Some(self.parse_deploy()?);
                } else {
                    let tok = self.next_tok()?;
                    return Err(AuthoringError::Parse {
                        span: tok.span,
                        message: format!(
                            "unexpected token {:?} inside `instantiate` block",
                            tok.kind
                        ),
                    });
                }
            }
        }
        self.eat_semi();
        Ok(AInstantiate {
            template_name,
            args,
            alias_name,
            extra_invariants,
            extra_ensures,
            extra_assumes,
            extra_views,
            deploy,
            span,
        })
    }

    fn parse_deploy(&mut self) -> Result<CanonV4Deploy, AuthoringError> {
        self.expect_pun(b'{')?;
        let mut checker_version = CANON_V4_CHECKER_VERSION;
        let mut target = "rv64im".to_string();
        let mut step_budget = CanonV4StepBudget {
            lin_num: 16,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 128,
        };
        let mut max_effects = 0u64;
        let mut max_mem_bytes = 65_536u64;
        let mut memory_mode = CanonV4MemoryMode::PrivateV1;
        let mut extra_constraints: BTreeMap<String, String> = BTreeMap::new();

        while !self.eat_pun(b'}') {
            if self.eat_kw("checker_version") {
                let (v, sp) = self.expect_num()?;
                if v != CANON_V4_CHECKER_VERSION {
                    return Err(AuthoringError::Parse {
                        span: sp,
                        message: format!(
                            "unsupported checker_version {v} (expected {CANON_V4_CHECKER_VERSION})"
                        ),
                    });
                }
                checker_version = v;
                self.eat_semi();
            } else if self.eat_kw("target") {
                target = self.expect_ident()?.0;
                self.eat_semi();
            } else if self.eat_kw("budget") {
                self.expect_kw("steps")?;
                self.expect_op(CanonV4BinOp::Le)?;
                step_budget = self.parse_step_budget()?;
                self.eat_semi();
            } else if self.eat_kw("max_effects") {
                self.expect_op(CanonV4BinOp::Le)?;
                max_effects = self.expect_num()?.0;
                self.eat_semi();
            } else if self.eat_kw("max_mem_bytes") {
                self.expect_op(CanonV4BinOp::Le)?;
                max_mem_bytes = self.expect_num()?.0;
                self.eat_semi();
            } else if self.eat_kw("memory_mode") {
                let (mw, mspan) = self.expect_ident()?;
                memory_mode = match mw.as_str() {
                    "private_v1" => CanonV4MemoryMode::PrivateV1,
                    "shared_regions_v1" => CanonV4MemoryMode::SharedRegionsV1,
                    o => {
                        return Err(AuthoringError::Parse {
                            span: mspan,
                            message: format!("unknown memory_mode '{o}'"),
                        });
                    }
                };
                self.eat_semi();
            } else if self.eat_kw("constraint") {
                let (k, kspan) = self.expect_ident()?;
                self.expect_pun(b'=')?;
                let (v, _) = self.expect_str()?;
                self.eat_semi();
                if extra_constraints.contains_key(&k) {
                    return Err(AuthoringError::Parse {
                        span: kspan,
                        message: format!("duplicate deploy constraint '{k}'"),
                    });
                }
                extra_constraints.insert(k, v);
            } else {
                let tok = self.next_tok()?;
                return Err(AuthoringError::Parse {
                    span: tok.span,
                    message: format!("unexpected token {:?} in deploy block", tok.kind),
                });
            }
        }
        Ok(CanonV4Deploy {
            checker_version,
            target,
            step_budget,
            max_effects,
            max_mem_bytes,
            memory_mode,
            extra_constraints: extra_constraints.into_iter().collect(),
        })
    }

    fn parse_step_budget(&mut self) -> Result<CanonV4StepBudget, AuthoringError> {
        let (lin_num, _) = self.expect_num()?;
        let lin_den = if self.eat_op(CanonV4BinOp::Div) {
            let (d, sp) = self.expect_num()?;
            if d == 0 {
                return Err(AuthoringError::Parse {
                    span: sp,
                    message: "step budget denominator cannot be 0".into(),
                });
            }
            d
        } else {
            1
        };
        if !self.eat_op(CanonV4BinOp::Mul) {
            // Constant-only shorthand: `budget steps <= 256;`
            return Ok(CanonV4StepBudget {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: lin_num,
            });
        }
        self.expect_kw("n")?;
        let mut log_mul = 0u64;
        let mut quad_mul = 0u64;
        let mut const_val = 0u64;
        while self.eat_op(CanonV4BinOp::Add) {
            let (coeff, _) = self.expect_num()?;
            if self.eat_op(CanonV4BinOp::Mul) {
                let (kw, sp) = self.expect_ident()?;
                if kw == "log2" {
                    self.expect_pun(b'(')?;
                    self.expect_kw("n")?;
                    self.expect_pun(b')')?;
                    log_mul = coeff;
                } else if kw == "n" {
                    self.expect_op(CanonV4BinOp::BitXor)?;
                    let (exp, esp) = self.expect_num()?;
                    if exp != 2 {
                        return Err(AuthoringError::Parse {
                            span: esp,
                            message: "expected `n ^ 2` in step budget".into(),
                        });
                    }
                    quad_mul = coeff;
                } else {
                    return Err(AuthoringError::Parse {
                        span: sp,
                        message: format!("unexpected step budget term '{kw}'"),
                    });
                }
            } else {
                const_val = coeff;
            }
        }
        Ok(CanonV4StepBudget {
            lin_num,
            lin_den,
            log_mul,
            quad_mul,
            const_val,
        })
    }

    fn parse_file(&mut self) -> Result<AFile, AuthoringError> {
        let mut file = AFile {
            imports: Vec::new(),
            type_aliases: Vec::new(),
            views: Vec::new(),
            templates: Vec::new(),
            instantiations: Vec::new(),
            behaviors: Vec::new(),
            deploy: None,
        };
        while self.peek().is_some() {
            let sp = self.cur_span();
            if self.eat_kw("import") {
                let (mut pkg, _) = self.expect_ident()?;
                while self.eat_pun(b'.') {
                    let (seg, _) = self.expect_ident()?;
                    pkg.push('.');
                    pkg.push_str(&seg);
                }
                self.eat_semi();
                file.imports.push((pkg, sp));
            } else if self.eat_kw("type") {
                file.type_aliases.push(self.parse_type_alias(sp)?);
            } else if self.eat_kw("view") {
                file.views.push(self.parse_view_decl(sp)?);
            } else if self.eat_kw("template") {
                file.templates.push(self.parse_template(sp)?);
            } else if self.eat_kw("instantiate") {
                file.instantiations.push(self.parse_instantiate(sp)?);
            } else if self.eat_kw("pure") || self.eat_kw("spec") {
                file.behaviors
                    .push(ABehavior::Pure(Box::new(self.parse_pure(sp)?)));
            } else if self.eat_kw("machine") || self.eat_kw("transition") {
                let (nm, _) = self.expect_ident()?;
                file.behaviors.push(ABehavior::Transition(Box::new(
                    self.parse_transition_body(nm, sp)?,
                )));
            } else if self.eat_kw("birel") || self.eat_kw("relate") {
                file.behaviors
                    .push(ABehavior::BiRel(Box::new(self.parse_birel(sp)?)));
            } else if self.eat_kw("compose") {
                file.behaviors
                    .push(ABehavior::Compose(Box::new(self.parse_compose(sp)?)));
            } else if self.eat_kw("deploy") {
                file.deploy = Some(self.parse_deploy()?);
            } else {
                let tok = self.next_tok()?;
                return Err(AuthoringError::Parse {
                    span: tok.span,
                    message: format!("unexpected top-level token {:?}", tok.kind),
                });
            }
        }
        Ok(file)
    }
}

fn parse_tie_policy_kw(w: &str, span: AuthoringSpan) -> Result<CanonV4TiePolicy, AuthoringError> {
    match w {
        "any" => Ok(CanonV4TiePolicy::Any),
        "smallest" => Ok(CanonV4TiePolicy::Smallest),
        "largest" => Ok(CanonV4TiePolicy::Largest),
        "lexicographic" => Ok(CanonV4TiePolicy::Lexicographic),
        "unique" => Ok(CanonV4TiePolicy::Unique),
        o => Err(AuthoringError::Parse {
            span,
            message: format!("unknown tie policy '{o}'"),
        }),
    }
}

// ============================================================================
// Hygienic Expander & Lowering to Canonical v4
// ============================================================================

#[derive(Debug, Clone)]
struct TypeEnvEntry {
    params: Vec<TemplateParam>,
    base_ty: AType,
    refinement: Option<AExpr>,
    span: AuthoringSpan,
}

struct Expander<'a> {
    templates: BTreeMap<String, &'a ATemplate>,
    type_aliases: BTreeMap<String, TypeEnvEntry>,
    views: BTreeMap<String, AViewDecl>,
    active_stack: Vec<String>,
    active_views: Vec<String>,
    instantiations: Vec<InstantiationRecord>,
    steps: Vec<ElaborationStep>,
    obligations: ObligationSummary,
    hyg_seq: usize,
    total_instantiations: usize,
    has_approximation: bool,
    has_comprehension: bool,
    has_ordered_view: bool,
    has_best: bool,
    has_conservation: bool,
    has_monotonicity: bool,
    has_release: bool,
    detected_tie_override: Option<CanonV4TiePolicy>,
}

impl<'a> Expander<'a> {
    fn new(file: &'a AFile) -> Self {
        let mut templates = BTreeMap::new();
        for t in &file.templates {
            templates.insert(t.name.clone(), t);
        }
        let mut type_aliases = BTreeMap::new();
        for ta in &file.type_aliases {
            type_aliases.insert(
                ta.name.clone(),
                TypeEnvEntry {
                    params: ta.params.clone(),
                    base_ty: ta.base_ty.clone(),
                    refinement: ta.refinement.clone(),
                    span: ta.span,
                },
            );
        }
        let mut views = BTreeMap::new();
        for v in &file.views {
            views.insert(v.name.clone(), v.clone());
        }
        Self {
            templates,
            type_aliases,
            views,
            active_stack: Vec::new(),
            active_views: Vec::new(),
            instantiations: Vec::new(),
            steps: Vec::new(),
            obligations: ObligationSummary::default(),
            hyg_seq: 0,
            total_instantiations: 0,
            has_approximation: false,
            has_comprehension: false,
            has_ordered_view: false,
            has_best: false,
            has_conservation: false,
            has_monotonicity: false,
            has_release: false,
            detected_tie_override: None,
        }
    }

    fn fresh_name(&mut self, base: &str, tag: &str) -> String {
        self.hyg_seq += 1;
        format!("{base}__{tag}_{}", self.hyg_seq)
    }

    fn record_step(
        &mut self,
        rule: &str,
        detail: impl Into<String>,
        span: AuthoringSpan,
        before: impl Into<String>,
        after: impl Into<String>,
    ) {
        let step_index = self.steps.len();
        self.steps.push(ElaborationStep {
            step_index,
            rule: rule.to_string(),
            detail: detail.into(),
            authored_span: span,
            instantiation_stack: self.active_stack.clone(),
            before_fragment: before.into(),
            after_fragment: after.into(),
        });
    }

    fn eval_const(
        &self,
        ce: &ConstExpr,
        const_env: &BTreeMap<String, u64>,
        span: AuthoringSpan,
    ) -> Result<u64, AuthoringError> {
        match ce {
            ConstExpr::U64(v) => Ok(*v),
            ConstExpr::Var(nm) => {
                const_env
                    .get(nm)
                    .copied()
                    .ok_or_else(|| AuthoringError::UninstantiatedBound {
                        name: nm.clone(),
                        span,
                        message: format!(
                            "const bound '{nm}' is not bound to a compile-time integer"
                        ),
                    })
            }
            ConstExpr::BinOp { op, lhs, rhs } => {
                let l = self.eval_const(lhs, const_env, span)?;
                let r = self.eval_const(rhs, const_env, span)?;
                match op {
                    CanonV4BinOp::Add => l.checked_add(r).ok_or_else(|| AuthoringError::Semantic {
                        span,
                        message: "const integer overflow in '+'".into(),
                    }),
                    CanonV4BinOp::Sub => l.checked_sub(r).ok_or_else(|| AuthoringError::Semantic {
                        span,
                        message: "const integer underflow in '-'".into(),
                    }),
                    CanonV4BinOp::Mul => l.checked_mul(r).ok_or_else(|| AuthoringError::Semantic {
                        span,
                        message: "const integer overflow in '*'".into(),
                    }),
                    CanonV4BinOp::Div => l.checked_div(r).ok_or_else(|| AuthoringError::Semantic {
                        span,
                        message: "const division by zero".into(),
                    }),
                    _ => Err(AuthoringError::Semantic {
                        span,
                        message: "unsupported const binary operator".into(),
                    }),
                }
            }
        }
    }

    /// Lower an `AType` into `(CanonV4Type, Vec<refinement_predicates_on_self>)`.
    /// Validates that all type/const parameters are instantiated and all free variables
    /// in refinement predicates are lexically well-scoped in `visible_scope`.
    fn lower_type(
        &mut self,
        ty: &AType,
        type_env: &BTreeMap<String, AType>,
        const_env: &BTreeMap<String, u64>,
        visible_scope: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<(CanonV4Type, Vec<AExpr>), AuthoringError> {
        let d = depth
            .checked_sub(1)
            .ok_or(AuthoringError::RunawayExpansion {
                kind: "type_expansion_depth",
                actual: MAX_TEMPLATE_DEPTH + 1,
                limit: MAX_TEMPLATE_DEPTH,
                span,
            })?;
        match ty {
            AType::Unit => Ok((CanonV4Type::Unit, Vec::new())),
            AType::Bool => Ok((CanonV4Type::Bool, Vec::new())),
            AType::U8 => Ok((CanonV4Type::U8, Vec::new())),
            AType::U64 => Ok((CanonV4Type::U64, Vec::new())),
            AType::I64 => Ok((CanonV4Type::I64, Vec::new())),
            AType::Int => Ok((CanonV4Type::Int, Vec::new())),
            AType::Rat => Ok((CanonV4Type::Rat, Vec::new())),
            AType::BitVec(w) => {
                let wv = self.eval_const(w, const_env, span)?;
                if !(1..=256).contains(&wv) {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: format!("BitVec width {wv} outside 1..=256"),
                    });
                }
                Ok((CanonV4Type::BitVec(wv), Vec::new()))
            }
            AType::Bytes { min_len, max_len } => {
                let lo = self.eval_const(min_len, const_env, span)?;
                let hi = self.eval_const(max_len, const_env, span)?;
                if lo > hi {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: format!("Bytes min_len ({lo}) > max_len ({hi})"),
                    });
                }
                Ok((
                    CanonV4Type::Seq {
                        elem: Box::new(CanonV4Type::U8),
                        min_len: lo,
                        max_len: hi,
                    },
                    Vec::new(),
                ))
            }
            AType::Seq {
                elem,
                min_len,
                max_len,
            } => {
                let (celem, elem_refs) =
                    self.lower_type(elem, type_env, const_env, visible_scope, span, d)?;
                let mut seq_refs = Vec::new();
                if !elem_refs.is_empty() {
                    let idx_var = self.fresh_name("i", "ref");
                    let elem_pred = conjoin_aexprs(elem_refs);
                    let mut smap = BTreeMap::new();
                    smap.insert(
                        "self".into(),
                        AExpr::Index {
                            base: Box::new(AExpr::Var("self".into())),
                            idx: Box::new(AExpr::Var(idx_var.clone())),
                        },
                    );
                    let body = self.hygienic_subst(&elem_pred, &smap, span);
                    seq_refs.push(AExpr::Quant {
                        kind: CanonV4QuantKind::Forall,
                        var: idx_var,
                        lo: Box::new(AExpr::U64Lit(0)),
                        hi: Box::new(AExpr::Call {
                            func: "len".into(),
                            args: vec![AExpr::Var("self".into())],
                        }),
                        body: Box::new(body),
                    });
                    self.record_step(
                        "refinement_desugar",
                        "lifted nested Seq element refinement to bounded forall quantifier",
                        span,
                        "Seq<Refined>[..]",
                        "forall (i in 0..len(self) : P[self[i]/self])",
                    );
                }
                // Dependent bound: if min_len/max_len is a visible runtime variable (earlier param/state)
                // rather than a const, emit a bounded Seq + length refinement `len(self) == var`!
                if let (ConstExpr::Var(lo_v), ConstExpr::Var(hi_v)) = (min_len, max_len)
                    && !const_env.contains_key(lo_v)
                    && lo_v == hi_v
                {
                    if visible_scope.contains(lo_v) {
                        self.record_step(
                            "dependent_bound_desugar",
                            format!("lowered dependent Seq length bound [{lo_v}]"),
                            span,
                            format!("Seq<...>[{lo_v}]"),
                            format!("Seq<...>[0..1024] with len(self) == {lo_v}"),
                        );
                        let mut refs = vec![AExpr::BinOp {
                            op: CanonV4BinOp::Eq,
                            lhs: Box::new(AExpr::Call {
                                func: "len".into(),
                                args: vec![AExpr::Var("self".into())],
                            }),
                            rhs: Box::new(AExpr::Var(lo_v.clone())),
                        }];
                        refs.extend(seq_refs);
                        return Ok((
                            CanonV4Type::Seq {
                                elem: Box::new(celem),
                                min_len: 0,
                                max_len: 1024,
                            },
                            refs,
                        ));
                    }
                    return Err(AuthoringError::UninstantiatedBound {
                        name: lo_v.clone(),
                        span,
                        message: format!(
                            "dependent bound '{lo_v}' is neither an instantiated const nor an earlier in-scope parameter/state"
                        ),
                    });
                }
                let lo = self.eval_const(min_len, const_env, span)?;
                let hi = self.eval_const(max_len, const_env, span)?;
                if lo > hi {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: format!("Seq min_len ({lo}) > max_len ({hi})"),
                    });
                }
                Ok((
                    CanonV4Type::Seq {
                        elem: Box::new(celem),
                        min_len: lo,
                        max_len: hi,
                    },
                    seq_refs,
                ))
            }
            AType::Map { key, val, max_cap } => {
                let (ck, k_refs) =
                    self.lower_type(key, type_env, const_env, visible_scope, span, d)?;
                let (cv, v_refs) =
                    self.lower_type(val, type_env, const_env, visible_scope, span, d)?;
                if !k_refs.is_empty() || !v_refs.is_empty() {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: "nested type refinement inside `Map<K, V>` cannot be lifted to Canonical v4 without erasure; declare an explicit domain/invariant constraint instead".into(),
                    });
                }
                let cap = self.eval_const(max_cap, const_env, span)?;
                if cap == 0 {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: "Map capacity must be >= 1".into(),
                    });
                }
                Ok((
                    CanonV4Type::Map {
                        key: Box::new(ck),
                        val: Box::new(cv),
                        max_cap: cap,
                    },
                    Vec::new(),
                ))
            }
            AType::Set { elem, max_cap } => {
                let (ce, e_refs) =
                    self.lower_type(elem, type_env, const_env, visible_scope, span, d)?;
                if !e_refs.is_empty() {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: "nested type refinement inside `Set<T>` cannot be lifted to Canonical v4 without erasure; declare an explicit domain/invariant constraint instead".into(),
                    });
                }
                let cap = self.eval_const(max_cap, const_env, span)?;
                if cap == 0 {
                    return Err(AuthoringError::Semantic {
                        span,
                        message: "Set capacity must be >= 1".into(),
                    });
                }
                Ok((
                    CanonV4Type::Map {
                        key: Box::new(ce),
                        val: Box::new(CanonV4Type::Unit),
                        max_cap: cap,
                    },
                    Vec::new(),
                ))
            }
            AType::Result { ok, err } => {
                let (co, ok_refs) =
                    self.lower_type(ok, type_env, const_env, visible_scope, span, d)?;
                let (ce, err_refs) =
                    self.lower_type(err, type_env, const_env, visible_scope, span, d)?;
                let mut res_refs = Vec::new();
                if !ok_refs.is_empty() || !err_refs.is_empty() {
                    let ok_var = self.fresh_name("v", "ref");
                    let err_var = self.fresh_name("e", "ref");
                    let ok_body = if ok_refs.is_empty() {
                        AExpr::BoolLit(true)
                    } else {
                        let p = conjoin_aexprs(ok_refs);
                        let mut smap = BTreeMap::new();
                        smap.insert("self".into(), AExpr::Var(ok_var.clone()));
                        self.hygienic_subst(&p, &smap, span)
                    };
                    let err_body = if err_refs.is_empty() {
                        AExpr::BoolLit(true)
                    } else {
                        let p = conjoin_aexprs(err_refs);
                        let mut smap = BTreeMap::new();
                        smap.insert("self".into(), AExpr::Var(err_var.clone()));
                        self.hygienic_subst(&p, &smap, span)
                    };
                    res_refs.push(AExpr::Match {
                        scrut: Box::new(AExpr::Var("self".into())),
                        arms: vec![
                            ("Ok".into(), vec![ok_var], ok_body),
                            ("Err".into(), vec![err_var], err_body),
                        ],
                    });
                    self.record_step(
                        "refinement_desugar",
                        "lifted nested Result refinement to match predicate",
                        span,
                        "Result<Ok, Err>",
                        "match (self) { Ok(v) -> P_ok[v/self]; Err(e) -> P_err[e/self]; }",
                    );
                }
                Ok((
                    CanonV4Type::Result {
                        ok: Box::new(co),
                        err: Box::new(ce),
                    },
                    res_refs,
                ))
            }
            AType::Option(inner) => {
                let (ci, inner_refs) =
                    self.lower_type(inner, type_env, const_env, visible_scope, span, d)?;
                let mut opt_refs = Vec::new();
                if !inner_refs.is_empty() {
                    let v_var = self.fresh_name("v", "ref");
                    let inner_pred = conjoin_aexprs(inner_refs);
                    let mut smap = BTreeMap::new();
                    smap.insert("self".into(), AExpr::Var(v_var.clone()));
                    let some_body = self.hygienic_subst(&inner_pred, &smap, span);
                    opt_refs.push(AExpr::Match {
                        scrut: Box::new(AExpr::Var("self".into())),
                        arms: vec![
                            ("Some".into(), vec![v_var], some_body),
                            ("None".into(), Vec::new(), AExpr::BoolLit(true)),
                        ],
                    });
                    self.record_step(
                        "refinement_desugar",
                        "lifted nested Option refinement to match predicate",
                        span,
                        "Option<Refined>",
                        "match (self) { Some(v) -> P[v/self]; None() -> true; }",
                    );
                }
                Ok((CanonV4Type::Option(Box::new(ci)), opt_refs))
            }
            AType::Linear(inner) => {
                let (ci, r) =
                    self.lower_type(inner, type_env, const_env, visible_scope, span, d)?;
                Ok((CanonV4Type::Linear(Box::new(ci)), r))
            }
            AType::Secret(inner) => {
                let (ci, r) =
                    self.lower_type(inner, type_env, const_env, visible_scope, span, d)?;
                Ok((CanonV4Type::Secret(Box::new(ci)), r))
            }
            AType::Named { name, args } => {
                if args.is_empty()
                    && let Some(bound_ty) = type_env.get(name).cloned()
                {
                    return self.lower_type(
                        &bound_ty,
                        &BTreeMap::new(),
                        const_env,
                        visible_scope,
                        span,
                        d,
                    );
                }
                if let Some(alias) = self.type_aliases.get(name).cloned() {
                    if alias.params.len() != args.len() {
                        return Err(AuthoringError::UninstantiatedBound {
                            name: name.clone(),
                            span,
                            message: format!(
                                "type alias '{name}' expects {} parameter(s), got {}",
                                alias.params.len(),
                                args.len()
                            ),
                        });
                    }
                    let mut sub_types = type_env.clone();
                    let mut sub_consts = const_env.clone();
                    for (param, arg) in alias.params.iter().zip(args.iter()) {
                        match (param, arg) {
                            (TemplateParam::Type(pn), TemplateArg::Type(at)) => {
                                sub_types.insert(pn.clone(), at.clone());
                            }
                            (TemplateParam::Const { name: pn, .. }, TemplateArg::Const(ce)) => {
                                let v = self.eval_const(ce, const_env, span)?;
                                sub_consts.insert(pn.clone(), v);
                            }
                            (
                                TemplateParam::Const { name: pn, .. },
                                TemplateArg::Type(AType::Named {
                                    name: var_nm,
                                    args: empty_a,
                                }),
                            ) if empty_a.is_empty() => {
                                if let Some(&v) = const_env.get(var_nm) {
                                    sub_consts.insert(pn.clone(), v);
                                } else {
                                    return Err(AuthoringError::UninstantiatedBound {
                                        name: var_nm.clone(),
                                        span,
                                        message: format!(
                                            "uninstantiated const argument '{var_nm}' for type '{name}'"
                                        ),
                                    });
                                }
                            }
                            (p, TemplateArg::InvalidExpr { desc, span: aspan }) => {
                                let pn = match p {
                                    TemplateParam::Type(s)
                                    | TemplateParam::Const { name: s, .. } => s.clone(),
                                };
                                return Err(AuthoringError::NonConstTemplateArg {
                                    template: name.clone(),
                                    param: pn,
                                    span: *aspan,
                                    message: format!(
                                        "executable expression ({desc}) not permitted as type/const argument"
                                    ),
                                });
                            }
                            (p, _) => {
                                let pn = match p {
                                    TemplateParam::Type(s)
                                    | TemplateParam::Const { name: s, .. } => s.clone(),
                                };
                                return Err(AuthoringError::NonConstTemplateArg {
                                    template: name.clone(),
                                    param: pn,
                                    span,
                                    message: format!(
                                        "argument kind mismatch for type alias '{name}'"
                                    ),
                                });
                            }
                        }
                    }
                    self.total_instantiations += 1;
                    if self.total_instantiations > MAX_INSTANTIATIONS {
                        return Err(AuthoringError::RunawayExpansion {
                            kind: "instantiation_count",
                            actual: self.total_instantiations,
                            limit: MAX_INSTANTIATIONS,
                            span,
                        });
                    }
                    let (base_c, mut refs) = self.lower_type(
                        &alias.base_ty,
                        &sub_types,
                        &sub_consts,
                        visible_scope,
                        alias.span,
                        d,
                    )?;
                    if let Some(ref pred) = alias.refinement {
                        let pred_sub = subst_consts_in_expr(pred, &sub_consts);
                        // Check that every free var in refinement (other than `self`) is in visible_scope!
                        let mut fvs = BTreeSet::new();
                        collect_free_vars(&pred_sub, &BTreeSet::new(), &mut fvs);
                        for fv in &fvs {
                            if fv != "self" && !visible_scope.contains(fv) {
                                return Err(AuthoringError::ScopeError {
                                    span,
                                    message: format!(
                                        "refinement on type '{name}' references out-of-scope identifier '{fv}' (only consts, state fields, and earlier parameters are in scope)"
                                    ),
                                });
                            }
                        }
                        self.record_step(
                            "refinement_desugar",
                            format!("desugared refinement type '{name}' to base type"),
                            span,
                            format!("type {name}"),
                            format_canon_type(&base_c),
                        );
                        refs.push(pred_sub);
                    } else if !alias.params.is_empty() {
                        self.record_step(
                            "dependent_bound_desugar",
                            format!("instantiated generic type alias '{name}'"),
                            span,
                            name.clone(),
                            format_canon_type(&base_c),
                        );
                    }
                    return Ok((base_c, refs));
                }
                if !args.is_empty() {
                    return Err(AuthoringError::UninstantiatedBound {
                        name: name.clone(),
                        span,
                        message: format!("unknown parameterized type '{name}'"),
                    });
                }
                // Detect uninstantiated single-uppercase-letter type param like `T` if clearly unbound
                // when templates exist or if it looks like an unresolved generic type parameter.
                Ok((CanonV4Type::Named(name.clone()), Vec::new()))
            }
        }
    }

    fn extract_refinement_upper_bound(
        &self,
        ty: &AType,
        const_env: &BTreeMap<String, u64>,
    ) -> Option<AExpr> {
        if let AType::Named { name, args } = ty
            && args.is_empty()
            && let Some(alias) = self.type_aliases.get(name)
            && let Some(AExpr::BinOp {
                op: CanonV4BinOp::Lt,
                lhs,
                rhs,
            }) = &alias.refinement
            && matches!(lhs.as_ref(), AExpr::Var(v) if v == "self")
        {
            return Some(subst_consts_in_expr(rhs, const_env));
        }
        None
    }

    /// Hygienic capture-avoiding substitution of `var := replacement` in `expr`.
    /// Alpha-renames any binder in `expr` that collides with free variables of `replacement`
    /// and records every alpha-renaming in `ElaborationWitness`.
    fn hygienic_subst(
        &mut self,
        expr: &AExpr,
        subst_map: &BTreeMap<String, AExpr>,
        span: AuthoringSpan,
    ) -> AExpr {
        if subst_map.is_empty() {
            return expr.clone();
        }
        let mut repl_fvs = BTreeSet::new();
        for v in subst_map.values() {
            collect_free_vars(v, &BTreeSet::new(), &mut repl_fvs);
        }
        self.hygienic_subst_inner(expr, subst_map, &repl_fvs, span)
    }

    fn hygienic_subst_inner(
        &mut self,
        expr: &AExpr,
        subst_map: &BTreeMap<String, AExpr>,
        repl_fvs: &BTreeSet<String>,
        span: AuthoringSpan,
    ) -> AExpr {
        match expr {
            AExpr::Var(nm) => subst_map.get(nm).cloned().unwrap_or_else(|| expr.clone()),
            AExpr::UnitLit
            | AExpr::BoolLit(_)
            | AExpr::U64Lit(_)
            | AExpr::I64Lit(_)
            | AExpr::RatLit { .. }
            | AExpr::StrLit(_)
            | AExpr::Old(_)
            | AExpr::Next(_)
            | AExpr::Prime(_) => expr.clone(),
            AExpr::Field { base, field } => AExpr::Field {
                base: Box::new(self.hygienic_subst_inner(base, subst_map, repl_fvs, span)),
                field: field.clone(),
            },
            AExpr::Index { base, idx } => AExpr::Index {
                base: Box::new(self.hygienic_subst_inner(base, subst_map, repl_fvs, span)),
                idx: Box::new(self.hygienic_subst_inner(idx, subst_map, repl_fvs, span)),
            },
            AExpr::Call { func, args } => AExpr::Call {
                func: func.clone(),
                args: args
                    .iter()
                    .map(|a| self.hygienic_subst_inner(a, subst_map, repl_fvs, span))
                    .collect(),
            },
            AExpr::UnOp { op, arg } => AExpr::UnOp {
                op: *op,
                arg: Box::new(self.hygienic_subst_inner(arg, subst_map, repl_fvs, span)),
            },
            AExpr::BinOp { op, lhs, rhs } => AExpr::BinOp {
                op: *op,
                lhs: Box::new(self.hygienic_subst_inner(lhs, subst_map, repl_fvs, span)),
                rhs: Box::new(self.hygienic_subst_inner(rhs, subst_map, repl_fvs, span)),
            },
            AExpr::Let { name, val, body } => {
                let new_val = Box::new(self.hygienic_subst_inner(val, subst_map, repl_fvs, span));
                let mut inner_map = subst_map.clone();
                inner_map.remove(name);
                if repl_fvs.contains(name) {
                    let fresh = self.fresh_name(name, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed internal let binder '{name}' -> '{fresh}' to prevent variable capture"),
                        span,
                        format!("let {name} = ..."),
                        format!("let {fresh} = ..."),
                    );
                    let renamed_body = alpha_rename_var(body, name, &fresh);
                    let new_body = Box::new(self.hygienic_subst_inner(
                        &renamed_body,
                        &inner_map,
                        repl_fvs,
                        span,
                    ));
                    AExpr::Let {
                        name: fresh,
                        val: new_val,
                        body: new_body,
                    }
                } else {
                    let new_body =
                        Box::new(self.hygienic_subst_inner(body, &inner_map, repl_fvs, span));
                    AExpr::Let {
                        name: name.clone(),
                        val: new_val,
                        body: new_body,
                    }
                }
            }
            AExpr::If {
                cond,
                then_e,
                else_e,
            } => AExpr::If {
                cond: Box::new(self.hygienic_subst_inner(cond, subst_map, repl_fvs, span)),
                then_e: Box::new(self.hygienic_subst_inner(then_e, subst_map, repl_fvs, span)),
                else_e: Box::new(self.hygienic_subst_inner(else_e, subst_map, repl_fvs, span)),
            },
            AExpr::Match { scrut, arms } => {
                let new_scrut =
                    Box::new(self.hygienic_subst_inner(scrut, subst_map, repl_fvs, span));
                let mut new_arms = Vec::with_capacity(arms.len());
                for (ctor, binds, body) in arms {
                    let mut inner_map = subst_map.clone();
                    let mut cur_body = body.clone();
                    let mut new_binds = Vec::with_capacity(binds.len());
                    for b in binds {
                        inner_map.remove(b);
                        if repl_fvs.contains(b) {
                            let fresh = self.fresh_name(b, "hyg");
                            self.record_step(
                                "hygienic_alpha_rename",
                                format!("alpha-renamed match pattern binder '{b}' -> '{fresh}'"),
                                span,
                                b.clone(),
                                fresh.clone(),
                            );
                            cur_body = alpha_rename_var(&cur_body, b, &fresh);
                            new_binds.push(fresh);
                        } else {
                            new_binds.push(b.clone());
                        }
                    }
                    let nb = self.hygienic_subst_inner(&cur_body, &inner_map, repl_fvs, span);
                    new_arms.push((ctor.clone(), new_binds, nb));
                }
                AExpr::Match {
                    scrut: new_scrut,
                    arms: new_arms,
                }
            }
            AExpr::Quant {
                kind,
                var,
                lo,
                hi,
                body,
            } => {
                let new_lo = Box::new(self.hygienic_subst_inner(lo, subst_map, repl_fvs, span));
                let new_hi = Box::new(self.hygienic_subst_inner(hi, subst_map, repl_fvs, span));
                let mut inner_map = subst_map.clone();
                inner_map.remove(var);
                if repl_fvs.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed internal quantifier binder '{var}' -> '{fresh}' to prevent variable capture"),
                        span,
                        format!("{var} in ..."),
                        format!("{fresh} in ..."),
                    );
                    let renamed = alpha_rename_var(body, var, &fresh);
                    let new_body =
                        Box::new(self.hygienic_subst_inner(&renamed, &inner_map, repl_fvs, span));
                    AExpr::Quant {
                        kind: *kind,
                        var: fresh,
                        lo: new_lo,
                        hi: new_hi,
                        body: new_body,
                    }
                } else {
                    let new_body =
                        Box::new(self.hygienic_subst_inner(body, &inner_map, repl_fvs, span));
                    AExpr::Quant {
                        kind: *kind,
                        var: var.clone(),
                        lo: new_lo,
                        hi: new_hi,
                        body: new_body,
                    }
                }
            }
            AExpr::Comprehension {
                elem_expr,
                var,
                source,
                filter,
                span: cspan,
            } => {
                let new_src =
                    Box::new(self.hygienic_subst_inner(source, subst_map, repl_fvs, span));
                let mut inner_map = subst_map.clone();
                inner_map.remove(var);
                let (vname, el, flt) = if repl_fvs.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed comprehension binder '{var}' -> '{fresh}'"),
                        *cspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    let r_el = alpha_rename_var(elem_expr, var, &fresh);
                    let r_fl = filter.as_ref().map(|f| alpha_rename_var(f, var, &fresh));
                    (fresh, r_el, r_fl)
                } else {
                    (
                        var.clone(),
                        (**elem_expr).clone(),
                        filter.as_ref().map(|f| (**f).clone()),
                    )
                };
                AExpr::Comprehension {
                    elem_expr: Box::new(self.hygienic_subst_inner(&el, &inner_map, repl_fvs, span)),
                    var: vname,
                    source: new_src,
                    filter: flt.map(|f| {
                        Box::new(self.hygienic_subst_inner(&f, &inner_map, repl_fvs, span))
                    }),
                    span: *cspan,
                }
            }
            AExpr::AggComp {
                kind,
                elem_expr,
                var,
                source,
                range_hi,
                filter,
                group_by,
                span: aspan,
            } => {
                let new_src =
                    Box::new(self.hygienic_subst_inner(source, subst_map, repl_fvs, span));
                let new_hi = range_hi
                    .as_ref()
                    .map(|h| Box::new(self.hygienic_subst_inner(h, subst_map, repl_fvs, span)));
                let mut inner_map = subst_map.clone();
                inner_map.remove(var);
                let (vname, el, flt, grp) = if repl_fvs.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed aggregation binder '{var}' -> '{fresh}'"),
                        *aspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    (
                        fresh.clone(),
                        alpha_rename_var(elem_expr, var, &fresh),
                        filter.as_ref().map(|f| alpha_rename_var(f, var, &fresh)),
                        group_by.as_ref().map(|g| alpha_rename_var(g, var, &fresh)),
                    )
                } else {
                    (
                        var.clone(),
                        (**elem_expr).clone(),
                        filter.as_ref().map(|f| (**f).clone()),
                        group_by.as_ref().map(|g| (**g).clone()),
                    )
                };
                AExpr::AggComp {
                    kind: *kind,
                    elem_expr: Box::new(self.hygienic_subst_inner(&el, &inner_map, repl_fvs, span)),
                    var: vname,
                    source: new_src,
                    range_hi: new_hi,
                    filter: flt.map(|f| {
                        Box::new(self.hygienic_subst_inner(&f, &inner_map, repl_fvs, span))
                    }),
                    group_by: grp.map(|g| {
                        Box::new(self.hygienic_subst_inner(&g, &inner_map, repl_fvs, span))
                    }),
                    span: *aspan,
                }
            }
            AExpr::OrderBy {
                source,
                keys,
                tie,
                span: ospan,
            } => AExpr::OrderBy {
                source: Box::new(self.hygienic_subst_inner(source, subst_map, repl_fvs, span)),
                keys: keys.clone(),
                tie: tie.clone(),
                span: *ospan,
            },
            AExpr::Best {
                var,
                domain_ty,
                explicit_range,
                where_pred,
                dir,
                objectives,
                tie,
                empty,
                span: bspan,
            } => {
                let new_range = explicit_range.as_ref().map(|(lo, hi)| {
                    (
                        Box::new(self.hygienic_subst_inner(lo, subst_map, repl_fvs, span)),
                        Box::new(self.hygienic_subst_inner(hi, subst_map, repl_fvs, span)),
                    )
                });
                let mut inner_map = subst_map.clone();
                inner_map.remove(var);
                let (vname, wp, objs) = if repl_fvs.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed `best` binder '{var}' -> '{fresh}'"),
                        *bspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    (
                        fresh.clone(),
                        alpha_rename_var(where_pred, var, &fresh),
                        objectives
                            .iter()
                            .map(|o| alpha_rename_var(o, var, &fresh))
                            .collect::<Vec<_>>(),
                    )
                } else {
                    (var.clone(), (**where_pred).clone(), objectives.clone())
                };
                AExpr::Best {
                    var: vname,
                    domain_ty: domain_ty.clone(),
                    explicit_range: new_range,
                    where_pred: Box::new(
                        self.hygienic_subst_inner(&wp, &inner_map, repl_fvs, span),
                    ),
                    dir: *dir,
                    objectives: objs
                        .iter()
                        .map(|o| self.hygienic_subst_inner(o, &inner_map, repl_fvs, span))
                        .collect(),
                    tie: *tie,
                    empty: empty.clone(),
                    span: *bspan,
                }
            }
            AExpr::Distinct {
                source,
                span: dspan,
            } => AExpr::Distinct {
                source: Box::new(self.hygienic_subst_inner(source, subst_map, repl_fvs, span)),
                span: *dspan,
            },
            AExpr::GroupBy {
                var,
                source,
                key_expr,
                span: gspan,
            } => {
                let new_src =
                    Box::new(self.hygienic_subst_inner(source, subst_map, repl_fvs, span));
                let mut inner_map = subst_map.clone();
                inner_map.remove(var);
                let (vname, ke) = if repl_fvs.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    (fresh.clone(), alpha_rename_var(key_expr, var, &fresh))
                } else {
                    (var.clone(), (**key_expr).clone())
                };
                AExpr::GroupBy {
                    var: vname,
                    source: new_src,
                    key_expr: Box::new(self.hygienic_subst_inner(&ke, &inner_map, repl_fvs, span)),
                    span: *gspan,
                }
            }
        }
    }

    /// Lower an `AExpr` (expanding views, comprehensions, grouping, ordering, `best`,
    /// rational approximation, primes, and const bindings) into normalized `CanonV4Expr`.
    fn lower_expr(
        &mut self,
        expr: &AExpr,
        const_env: &BTreeMap<String, u64>,
        state_names: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<CanonV4Expr, AuthoringError> {
        let d = depth
            .checked_sub(1)
            .ok_or(AuthoringError::RunawayExpansion {
                kind: "expr_lowering_depth",
                actual: MAX_AUTHORING_PARSE_DEPTH + 1,
                limit: MAX_AUTHORING_PARSE_DEPTH,
                span,
            })?;

        // Special high-level relational equalities:
        // `lhs == [expr for x in src where pred]`, `lhs == (... order by ...)`,
        // `lhs == best { ... }`, `lhs == distinct(xs)`, `lhs == view_call(...)`!
        if let AExpr::BinOp {
            op: CanonV4BinOp::Eq,
            lhs,
            rhs,
        } = expr
        {
            // Depth-bounded view chain expansion on RHS (with cycle detection) so chained views
            // like `view alias_book() = base_book(); ensure result == alias_book()` lower cleanly!
            let expanded_chain = self.expand_view_chain(rhs, span)?;
            let pushed_len = if let Some((ref chain, _)) = expanded_chain {
                self.active_views.extend(chain.iter().cloned());
                chain.len()
            } else {
                0
            };
            let rhs_ref = expanded_chain.as_ref().map(|(_, e)| e).unwrap_or(rhs);
            let special_res: Option<Result<CanonV4Expr, AuthoringError>> = match rhs_ref {
                AExpr::Comprehension {
                    elem_expr,
                    var,
                    source,
                    filter,
                    span: cspan,
                } => Some(self.lower_eq_comprehension(
                    lhs,
                    elem_expr,
                    var,
                    source,
                    filter.as_deref(),
                    const_env,
                    state_names,
                    *cspan,
                    d,
                )),
                AExpr::OrderBy {
                    source,
                    keys,
                    tie,
                    span: ospan,
                } => Some(self.lower_eq_order_by(
                    lhs,
                    source,
                    keys,
                    tie.as_ref(),
                    const_env,
                    state_names,
                    *ospan,
                    d,
                )),
                AExpr::Best {
                    var,
                    domain_ty,
                    explicit_range,
                    where_pred,
                    dir,
                    objectives,
                    tie,
                    empty,
                    span: bspan,
                } => Some(self.lower_eq_best(
                    lhs,
                    var,
                    domain_ty,
                    explicit_range.as_ref(),
                    where_pred,
                    *dir,
                    objectives,
                    *tie,
                    empty.as_ref(),
                    const_env,
                    state_names,
                    *bspan,
                    d,
                )),
                AExpr::Distinct {
                    source,
                    span: dspan,
                } => Some(self.lower_eq_distinct(lhs, source, const_env, state_names, *dspan, d)),
                AExpr::AggComp {
                    kind,
                    elem_expr,
                    var,
                    source,
                    range_hi: None,
                    filter,
                    group_by: Some(key_expr),
                    span: gspan,
                } => Some(self.lower_eq_grouped_agg(
                    lhs,
                    *kind,
                    elem_expr,
                    var,
                    source,
                    filter.as_deref(),
                    key_expr,
                    const_env,
                    state_names,
                    *gspan,
                    d,
                )),
                _ => {
                    if let Some((_, ref erhs)) = expanded_chain {
                        let cl = self.lower_expr(lhs, const_env, state_names, span, d);
                        let cr = cl.and_then(|cl_ok| {
                            self.lower_expr(erhs, const_env, state_names, span, d)
                                .map(|cr_ok| CanonV4Expr::BinOp {
                                    op: CanonV4BinOp::Eq,
                                    lhs: Box::new(cl_ok),
                                    rhs: Box::new(cr_ok),
                                })
                        });
                        Some(cr)
                    } else {
                        None
                    }
                }
            };
            if pushed_len > 0 {
                let new_len = self.active_views.len().saturating_sub(pushed_len);
                self.active_views.truncate(new_len);
            }
            if let Some(res) = special_res {
                return res;
            }
        }

        // Detect approximation pattern `cost(...) <= rat * optimum`
        if let AExpr::BinOp {
            op: CanonV4BinOp::Le | CanonV4BinOp::Lt,
            lhs,
            rhs,
        } = expr
            && expr_mentions_var(rhs, "optimum")
        {
            self.has_approximation = true;
            self.record_step(
                "approximation_expand",
                "recorded behavioral approximation guarantee relative to optimum",
                span,
                "cost <= ratio * optimum",
                "exact rational approximation inequality",
            );
            let cl = self.lower_expr(lhs, const_env, state_names, span, d)?;
            let cr = self.lower_expr(rhs, const_env, state_names, span, d)?;
            let op = match expr {
                AExpr::BinOp { op, .. } => *op,
                _ => unreachable!(),
            };
            return Ok(CanonV4Expr::BinOp {
                op,
                lhs: Box::new(cl),
                rhs: Box::new(cr),
            });
        }

        match expr {
            AExpr::UnitLit => Ok(CanonV4Expr::UnitLit),
            AExpr::BoolLit(b) => Ok(CanonV4Expr::BoolLit(*b)),
            AExpr::U64Lit(v) => Ok(CanonV4Expr::U64Lit(*v)),
            AExpr::I64Lit(v) => Ok(CanonV4Expr::I64Lit(*v)),
            AExpr::RatLit { num, den } => Ok(CanonV4Expr::RatLit {
                num: *num,
                den: *den,
            }),
            AExpr::StrLit(s) => Ok(CanonV4Expr::StrLit(s.clone())),
            AExpr::Var(nm) => {
                if let Some(&v) = const_env.get(nm) {
                    return Ok(CanonV4Expr::U64Lit(v));
                }
                if let Some((vname, expanded)) = self.try_expand_view_expr(expr, span)? {
                    self.active_views.push(vname);
                    let res = self.lower_expr(&expanded, const_env, state_names, span, d);
                    self.active_views.pop();
                    return res;
                }
                Ok(CanonV4Expr::Var(nm.clone()))
            }
            AExpr::Old(nm) => Ok(CanonV4Expr::Old(nm.clone())),
            AExpr::Next(nm) => Ok(CanonV4Expr::Next(nm.clone())),
            AExpr::Prime(nm) => {
                if !state_names.is_empty() && !state_names.contains(nm) {
                    return Err(AuthoringError::ScopeError {
                        span,
                        message: format!(
                            "post-state reference `{nm}'` refers to unknown state field '{nm}'"
                        ),
                    });
                }
                Ok(CanonV4Expr::Next(nm.clone()))
            }
            AExpr::Field { base, field } => Ok(CanonV4Expr::Field {
                base: Box::new(self.lower_expr(base, const_env, state_names, span, d)?),
                field: field.clone(),
            }),
            AExpr::Index { base, idx } => {
                // Support `sum(e.val for e in xs group by e.key)[k]`!
                if let AExpr::AggComp {
                    kind,
                    elem_expr,
                    var,
                    source,
                    range_hi: None,
                    filter,
                    group_by: Some(key_expr),
                    span: gspan,
                } = base.as_ref()
                {
                    let key_val = self.lower_expr(idx, const_env, state_names, span, d)?;
                    let src_c = self.lower_expr(source, const_env, state_names, *gspan, d)?;
                    let ivar = self.fresh_name("i", "grp");
                    let item = AExpr::Index {
                        base: source.clone(),
                        idx: Box::new(AExpr::Var(ivar.clone())),
                    };
                    let mut smap = BTreeMap::new();
                    smap.insert(var.clone(), item);
                    let key_sub = self.hygienic_subst(key_expr, &smap, *gspan);
                    let key_sub_c =
                        self.lower_expr(&key_sub, const_env, state_names, *gspan, d)?;
                    let key_match = CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Eq,
                        lhs: Box::new(key_sub_c),
                        rhs: Box::new(key_val),
                    };
                    let cond = if let Some(flt) = filter {
                        let flt_sub = self.hygienic_subst(flt, &smap, *gspan);
                        let flt_c = self.lower_expr(&flt_sub, const_env, state_names, *gspan, d)?;
                        CanonV4Expr::BinOp {
                            op: CanonV4BinOp::And,
                            lhs: Box::new(key_match),
                            rhs: Box::new(flt_c),
                        }
                    } else {
                        key_match
                    };
                    let body_c = match kind {
                        CanonV4QuantKind::Sum => {
                            let el_sub = self.hygienic_subst(elem_expr, &smap, *gspan);
                            let el_c =
                                self.lower_expr(&el_sub, const_env, state_names, *gspan, d)?;
                            CanonV4Expr::If {
                                cond: Box::new(cond),
                                then_e: Box::new(el_c),
                                else_e: Box::new(CanonV4Expr::U64Lit(0)),
                            }
                        }
                        _ => cond,
                    };
                    self.record_step(
                        "grouping_expand",
                        format!("lowered keyed group-by {:?} aggregation", kind),
                        *gspan,
                        "group by",
                        format!("quant({ivar})"),
                    );
                    return Ok(CanonV4Expr::Quant {
                        kind: *kind,
                        var: ivar,
                        lo: Box::new(CanonV4Expr::U64Lit(0)),
                        hi: Box::new(CanonV4Expr::Call {
                            func: "len".into(),
                            args: vec![src_c],
                        }),
                        body: Box::new(body_c),
                    });
                }
                Ok(CanonV4Expr::Index {
                    base: Box::new(self.lower_expr(base, const_env, state_names, span, d)?),
                    idx: Box::new(self.lower_expr(idx, const_env, state_names, span, d)?),
                })
            }
            AExpr::Call { func, args } => {
                if let Some((vname, expanded)) = self.try_expand_view_expr(expr, span)? {
                    self.active_views.push(vname);
                    let res = self.lower_expr(&expanded, const_env, state_names, span, d);
                    self.active_views.pop();
                    return res;
                }
                let mut cargs = Vec::with_capacity(args.len());
                for a in args {
                    cargs.push(self.lower_expr(a, const_env, state_names, span, d)?);
                }
                Ok(CanonV4Expr::Call {
                    func: func.clone(),
                    args: cargs,
                })
            }
            AExpr::UnOp { op, arg } => Ok(CanonV4Expr::UnOp {
                op: *op,
                arg: Box::new(self.lower_expr(arg, const_env, state_names, span, d)?),
            }),
            AExpr::BinOp { op, lhs, rhs } => Ok(CanonV4Expr::BinOp {
                op: *op,
                lhs: Box::new(self.lower_expr(lhs, const_env, state_names, span, d)?),
                rhs: Box::new(self.lower_expr(rhs, const_env, state_names, span, d)?),
            }),
            AExpr::Let { name, val, body } => {
                let cv = self.lower_expr(val, const_env, state_names, span, d)?;
                let mut inner_consts = const_env.clone();
                inner_consts.remove(name);
                let cb = self.lower_expr(body, &inner_consts, state_names, span, d)?;
                Ok(CanonV4Expr::Let {
                    name: name.clone(),
                    val: Box::new(cv),
                    body: Box::new(cb),
                })
            }
            AExpr::If {
                cond,
                then_e,
                else_e,
            } => Ok(CanonV4Expr::If {
                cond: Box::new(self.lower_expr(cond, const_env, state_names, span, d)?),
                then_e: Box::new(self.lower_expr(then_e, const_env, state_names, span, d)?),
                else_e: Box::new(self.lower_expr(else_e, const_env, state_names, span, d)?),
            }),
            AExpr::Match { scrut, arms } => {
                let cs = self.lower_expr(scrut, const_env, state_names, span, d)?;
                let mut carms = Vec::with_capacity(arms.len());
                for (ctor, binds, body) in arms {
                    let mut inner_consts = const_env.clone();
                    for b in binds {
                        inner_consts.remove(b);
                    }
                    let cb = self.lower_expr(body, &inner_consts, state_names, span, d)?;
                    carms.push((ctor.clone(), binds.clone(), cb));
                }
                Ok(CanonV4Expr::Match {
                    scrut: Box::new(cs),
                    arms: carms,
                })
            }
            AExpr::Quant {
                kind,
                var,
                lo,
                hi,
                body,
            } => {
                let clo = self.lower_expr(lo, const_env, state_names, span, d)?;
                let chi = self.lower_expr(hi, const_env, state_names, span, d)?;
                let mut inner_consts = const_env.clone();
                inner_consts.remove(var);
                let cbody = self.lower_expr(body, &inner_consts, state_names, span, d)?;
                Ok(CanonV4Expr::Quant {
                    kind: *kind,
                    var: var.clone(),
                    lo: Box::new(clo),
                    hi: Box::new(chi),
                    body: Box::new(cbody),
                })
            }
            AExpr::AggComp {
                kind,
                elem_expr,
                var,
                source,
                range_hi,
                filter,
                group_by,
                span: aspan,
            } => {
                if group_by.is_some() {
                    return Err(AuthoringError::Semantic {
                        span: *aspan,
                        message: "`group by` aggregation must be indexed by key (`...[k]`) or bound to a map (`result == ...`)".into(),
                    });
                }
                if let Some(hi) = range_hi {
                    // Range form: `sum(balance[i] for i in 0..accounts [where p])`
                    let clo = self.lower_expr(source, const_env, state_names, *aspan, d)?;
                    let chi = self.lower_expr(hi, const_env, state_names, *aspan, d)?;
                    let mut inner_consts = const_env.clone();
                    inner_consts.remove(var);
                    let cel = self.lower_expr(elem_expr, &inner_consts, state_names, *aspan, d)?;
                    let body = if let Some(flt) = filter {
                        let cf = self.lower_expr(flt, &inner_consts, state_names, *aspan, d)?;
                        match kind {
                            CanonV4QuantKind::Sum => CanonV4Expr::If {
                                cond: Box::new(cf),
                                then_e: Box::new(cel),
                                else_e: Box::new(CanonV4Expr::U64Lit(0)),
                            },
                            _ => cf,
                        }
                    } else {
                        cel
                    };
                    self.record_step(
                        "comprehension_expand",
                        format!("lowered range aggregation {:?} over '{var}'", kind),
                        *aspan,
                        format!("{:?}(... for {var} in ...)", kind),
                        format!("quant({var})"),
                    );
                    return Ok(CanonV4Expr::Quant {
                        kind: *kind,
                        var: var.clone(),
                        lo: Box::new(clo),
                        hi: Box::new(chi),
                        body: Box::new(body),
                    });
                }
                // Sequence form: `sum(e.diff for e in accepted.entries where e.key == k)`
                let src_c = self.lower_expr(source, const_env, state_names, *aspan, d)?;
                let ivar = self.fresh_name("i", "agg");
                let item = AExpr::Index {
                    base: source.clone(),
                    idx: Box::new(AExpr::Var(ivar.clone())),
                };
                let mut smap = BTreeMap::new();
                smap.insert(var.clone(), item);
                let el_sub = self.hygienic_subst(elem_expr, &smap, *aspan);
                let el_c = self.lower_expr(&el_sub, const_env, state_names, *aspan, d)?;
                let body = if let Some(flt) = filter {
                    let flt_sub = self.hygienic_subst(flt, &smap, *aspan);
                    let flt_c = self.lower_expr(&flt_sub, const_env, state_names, *aspan, d)?;
                    match kind {
                        CanonV4QuantKind::Sum => CanonV4Expr::If {
                            cond: Box::new(flt_c),
                            then_e: Box::new(el_c),
                            else_e: Box::new(CanonV4Expr::U64Lit(0)),
                        },
                        _ => flt_c,
                    }
                } else {
                    match kind {
                        CanonV4QuantKind::Count => CanonV4Expr::BoolLit(true),
                        _ => el_c,
                    }
                };
                self.record_step(
                    "comprehension_expand",
                    format!("lowered sequence aggregation {:?} over '{var}'", kind),
                    *aspan,
                    format!("{:?}(... for {var} in ...)", kind),
                    format!("quant({ivar} in 0..len(...))"),
                );
                Ok(CanonV4Expr::Quant {
                    kind: *kind,
                    var: ivar,
                    lo: Box::new(CanonV4Expr::U64Lit(0)),
                    hi: Box::new(CanonV4Expr::Call {
                        func: "len".into(),
                        args: vec![src_c],
                    }),
                    body: Box::new(body),
                })
            }
            AExpr::Best { empty: None, span: bspan, .. } => {
                Err(AuthoringError::AmbiguousEmptyObjective {
                    span: *bspan,
                    message: "`best { ... }` MUST declare an explicit `empty None` or `empty Reject(Code)` outcome"
                        .into(),
                })
            }
            AExpr::Best { span: bspan, .. } => Err(AuthoringError::Semantic {
                span: *bspan,
                message: "`best { ... }` must appear as the RHS of a result specification (`result == best { ... }`)"
                    .into(),
            }),
            AExpr::OrderBy { tie: None, span: ospan, .. } => {
                Err(AuthoringError::AmbiguousTiePolicy {
                    span: *ospan,
                    message: "`order by (...)` MUST declare an explicit `tie <policy>`".into(),
                })
            }
            AExpr::OrderBy { span: ospan, .. } => Err(AuthoringError::Semantic {
                span: *ospan,
                message: "`order by` must appear in a view or result equality (`result == ... order by ... tie ...`)"
                    .into(),
            }),
            AExpr::Comprehension { span: cspan, .. } => Err(AuthoringError::Semantic {
                span: *cspan,
                message: "sequence comprehension `[e for x in src ...]` must appear in a result equality (`result == [...]`) or `order by`"
                    .into(),
            }),
            AExpr::Distinct { source, span: dspan } => {
                let s = self.lower_expr(source, const_env, state_names, *dspan, d)?;
                Ok(CanonV4Expr::Call {
                    func: "distinct".into(),
                    args: vec![s],
                })
            }
            AExpr::GroupBy { span: gspan, .. } => Err(AuthoringError::Semantic {
                span: *gspan,
                message: "`group ... by ...` must appear in a result equality or keyed aggregation"
                    .into(),
            }),
        }
    }

    fn try_expand_view_expr(
        &mut self,
        expr: &AExpr,
        span: AuthoringSpan,
    ) -> Result<Option<(String, AExpr)>, AuthoringError> {
        let (vname, call_args) = match expr {
            AExpr::Call { func, args } => (func.as_str(), args.as_slice()),
            AExpr::Var(nm) => (nm.as_str(), &[][..]),
            _ => return Ok(None),
        };
        let Some(view) = self.views.get(vname).cloned() else {
            return Ok(None);
        };
        if matches!(expr, AExpr::Var(_)) && !view.params.is_empty() {
            return Ok(None);
        }
        if let Some(pos) = self.active_views.iter().position(|n| n == vname) {
            let mut cycle = self.active_views[pos..].to_vec();
            cycle.push(vname.to_string());
            return Err(AuthoringError::Semantic {
                span,
                message: format!("cyclic view expansion detected: {}", cycle.join(" -> ")),
            });
        }
        if view.params.len() != call_args.len() {
            return Err(AuthoringError::Semantic {
                span,
                message: format!(
                    "view '{}' expects {} arg(s), got {}",
                    view.name,
                    view.params.len(),
                    call_args.len()
                ),
            });
        }
        let mut smap = BTreeMap::new();
        for (p, a) in view.params.iter().zip(call_args.iter()) {
            smap.insert(p.name.clone(), a.clone());
        }
        let expanded = self.hygienic_subst(&view.body, &smap, span);
        self.record_step(
            "view_expand",
            format!("hygienically expanded derived view '{}'", view.name),
            span,
            format!("{}(...)", view.name),
            "inlined view body".to_string(),
        );
        Ok(Some((view.name, expanded)))
    }

    fn expand_view_chain(
        &mut self,
        expr: &AExpr,
        span: AuthoringSpan,
    ) -> Result<Option<(Vec<String>, AExpr)>, AuthoringError> {
        let mut current = expr.clone();
        let mut seen: Vec<String> = Vec::new();
        for _ in 0..MAX_TEMPLATE_DEPTH {
            let Some((vname, next)) = self.try_expand_view_expr(&current, span)? else {
                return Ok(if seen.is_empty() {
                    None
                } else {
                    Some((seen, current))
                });
            };
            if let Some(pos) = seen.iter().position(|n| n == &vname) {
                let mut cycle = seen[pos..].to_vec();
                cycle.push(vname);
                return Err(AuthoringError::Semantic {
                    span,
                    message: format!("cyclic view expansion detected: {}", cycle.join(" -> ")),
                });
            }
            seen.push(vname);
            current = next;
        }
        // If another view expansion step still remains after MAX_TEMPLATE_DEPTH steps, fail closed!
        if let Some((vname, _)) = self.try_expand_view_expr(&current, span)? {
            if let Some(pos) = seen.iter().position(|n| n == &vname) {
                let mut cycle = seen[pos..].to_vec();
                cycle.push(vname);
                return Err(AuthoringError::Semantic {
                    span,
                    message: format!("cyclic view expansion detected: {}", cycle.join(" -> ")),
                });
            }
            return Err(AuthoringError::RunawayExpansion {
                kind: "view_expansion_depth",
                actual: MAX_TEMPLATE_DEPTH + 1,
                limit: MAX_TEMPLATE_DEPTH,
                span,
            });
        }
        Ok(Some((seen, current)))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_eq_comprehension(
        &mut self,
        lhs: &AExpr,
        elem_expr: &AExpr,
        var: &str,
        source: &AExpr,
        filter: Option<&AExpr>,
        const_env: &BTreeMap<String, u64>,
        state_names: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<CanonV4Expr, AuthoringError> {
        self.has_comprehension = true;
        let res_c = self.lower_expr(lhs, const_env, state_names, span, depth)?;
        let src_c = self.lower_expr(source, const_env, state_names, span, depth)?;
        let len_res = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![res_c.clone()],
        };
        let len_src = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![src_c.clone()],
        };

        if let Some(flt) = filter {
            let i1 = self.fresh_name("i", "comp");
            let k1 = self.fresh_name("k", "comp");
            let i2 = self.fresh_name("i", "comp");
            let j1 = self.fresh_name("j", "comp");

            let pred_at = |exp: &mut Self, idx_var: &str| -> Result<CanonV4Expr, AuthoringError> {
                let mut smap = BTreeMap::new();
                smap.insert(
                    var.to_string(),
                    AExpr::Index {
                        base: Box::new(source.clone()),
                        idx: Box::new(AExpr::Var(idx_var.to_string())),
                    },
                );
                let sub = exp.hygienic_subst(flt, &smap, span);
                exp.lower_expr(&sub, const_env, state_names, span, depth)
            };
            let elem_at = |exp: &mut Self, idx_var: &str| -> Result<CanonV4Expr, AuthoringError> {
                let mut smap = BTreeMap::new();
                smap.insert(
                    var.to_string(),
                    AExpr::Index {
                        base: Box::new(source.clone()),
                        idx: Box::new(AExpr::Var(idx_var.to_string())),
                    },
                );
                let sub = exp.hygienic_subst(elem_expr, &smap, span);
                exp.lower_expr(&sub, const_env, state_names, span, depth)
            };

            let p_i1 = pred_at(self, &i1)?;
            let p_i2 = pred_at(self, &i2)?;
            let p_j1 = pred_at(self, &j1)?;
            let e_i2 = elem_at(self, &i2)?;

            let len_eq = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(len_res.clone()),
                rhs: Box::new(CanonV4Expr::Quant {
                    kind: CanonV4QuantKind::Count,
                    var: i1,
                    lo: Box::new(CanonV4Expr::U64Lit(0)),
                    hi: Box::new(len_src.clone()),
                    body: Box::new(p_i1),
                }),
            };
            let prefix_rank_eq = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(CanonV4Expr::Quant {
                    kind: CanonV4QuantKind::Count,
                    var: j1,
                    lo: Box::new(CanonV4Expr::U64Lit(0)),
                    hi: Box::new(CanonV4Expr::Var(i2.clone())),
                    body: Box::new(p_j1),
                }),
                rhs: Box::new(CanonV4Expr::Var(k1.clone())),
            };
            let val_eq = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(CanonV4Expr::Index {
                    base: Box::new(res_c),
                    idx: Box::new(CanonV4Expr::Var(k1.clone())),
                }),
                rhs: Box::new(e_i2),
            };
            let stable_order = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: k1,
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res),
                body: Box::new(CanonV4Expr::Quant {
                    kind: CanonV4QuantKind::Exists,
                    var: i2,
                    lo: Box::new(CanonV4Expr::U64Lit(0)),
                    hi: Box::new(len_src),
                    body: Box::new(CanonV4Expr::BinOp {
                        op: CanonV4BinOp::And,
                        lhs: Box::new(val_eq),
                        rhs: Box::new(CanonV4Expr::BinOp {
                            op: CanonV4BinOp::And,
                            lhs: Box::new(p_i2),
                            rhs: Box::new(prefix_rank_eq),
                        }),
                    }),
                }),
            };
            self.record_step(
                "comprehension_expand",
                format!("lowered duplicate-preserving, stable-order comprehension over '{var}'"),
                span,
                format!("[... for {var} in ... where ...]"),
                "exact count + prefix-rank subsequence bijection".to_string(),
            );
            Ok(CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(len_eq),
                rhs: Box::new(stable_order),
            })
        } else {
            let k1 = self.fresh_name("k", "comp");
            let mut smap = BTreeMap::new();
            smap.insert(
                var.to_string(),
                AExpr::Index {
                    base: Box::new(source.clone()),
                    idx: Box::new(AExpr::Var(k1.clone())),
                },
            );
            let el_sub = self.hygienic_subst(elem_expr, &smap, span);
            let el_c = self.lower_expr(&el_sub, const_env, state_names, span, depth)?;
            let len_eq = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(len_res.clone()),
                rhs: Box::new(len_src),
            };
            let map_eq = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: k1.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c),
                        idx: Box::new(CanonV4Expr::Var(k1)),
                    }),
                    rhs: Box::new(el_c),
                }),
            };
            self.record_step(
                "comprehension_expand",
                format!("lowered total map comprehension over '{var}'"),
                span,
                format!("[... for {var} in ...]"),
                "exact length + pointwise equality".to_string(),
            );
            Ok(CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(len_eq),
                rhs: Box::new(map_eq),
            })
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_eq_order_by(
        &mut self,
        lhs: &AExpr,
        source: &AExpr,
        keys: &[OrderKey],
        tie: Option<&OrderTie>,
        const_env: &BTreeMap<String, u64>,
        state_names: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<CanonV4Expr, AuthoringError> {
        let Some(tie_policy) = tie else {
            return Err(AuthoringError::AmbiguousTiePolicy {
                span,
                message: "`order by (...)` MUST declare an explicit `tie <policy>`".into(),
            });
        };
        self.has_ordered_view = true;
        let res_c = self.lower_expr(lhs, const_env, state_names, span, depth)?;
        let len_res = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![res_c.clone()],
        };

        // Unwrap optional comprehension source: `[o for o in orders where o.active] order by ...`
        let (base_src, filter_opt, comp_var) = match source {
            AExpr::Comprehension {
                elem_expr,
                var,
                source: inner_src,
                filter,
                ..
            } if matches!(elem_expr.as_ref(), AExpr::Var(v) if v == var) => {
                (inner_src.as_ref(), filter.as_deref(), Some(var.as_str()))
            }
            other => (other, None, None),
        };
        let src_c = self.lower_expr(base_src, const_env, state_names, span, depth)?;
        let len_src = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![src_c.clone()],
        };

        // 1. Exact filtered count + multiset preservation
        let i_cnt = self.fresh_name("i", "ord");
        let k_m = self.fresh_name("k", "ord");
        let a_m = self.fresh_name("a", "ord");
        let b_m = self.fresh_name("b", "ord");

        let (len_eq, multiset_eq) = if let (Some(flt), Some(cv)) = (filter_opt, comp_var) {
            let mut smap_i = BTreeMap::new();
            smap_i.insert(
                cv.to_string(),
                AExpr::Index {
                    base: Box::new(base_src.clone()),
                    idx: Box::new(AExpr::Var(i_cnt.clone())),
                },
            );
            let p_i = self.hygienic_subst(flt, &smap_i, span);
            let p_i_c = self.lower_expr(&p_i, const_env, state_names, span, depth)?;

            let mut smap_k = BTreeMap::new();
            smap_k.insert(
                cv.to_string(),
                AExpr::Index {
                    base: Box::new(lhs.clone()),
                    idx: Box::new(AExpr::Var(k_m.clone())),
                },
            );
            let p_k = self.hygienic_subst(flt, &smap_k, span);
            let p_k_c = self.lower_expr(&p_k, const_env, state_names, span, depth)?;

            let mut smap_b = BTreeMap::new();
            smap_b.insert(
                cv.to_string(),
                AExpr::Index {
                    base: Box::new(base_src.clone()),
                    idx: Box::new(AExpr::Var(b_m.clone())),
                },
            );
            let p_b = self.hygienic_subst(flt, &smap_b, span);
            let p_b_c = self.lower_expr(&p_b, const_env, state_names, span, depth)?;

            let le = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(len_res.clone()),
                rhs: Box::new(CanonV4Expr::Quant {
                    kind: CanonV4QuantKind::Count,
                    var: i_cnt,
                    lo: Box::new(CanonV4Expr::U64Lit(0)),
                    hi: Box::new(len_src.clone()),
                    body: Box::new(p_i_c),
                }),
            };
            let res_k = CanonV4Expr::Index {
                base: Box::new(res_c.clone()),
                idx: Box::new(CanonV4Expr::Var(k_m.clone())),
            };
            let cnt_res = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Count,
                var: a_m.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res.clone()),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c.clone()),
                        idx: Box::new(CanonV4Expr::Var(a_m)),
                    }),
                    rhs: Box::new(res_k.clone()),
                }),
            };
            let cnt_src = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Count,
                var: b_m.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_src),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::And,
                    lhs: Box::new(p_b_c),
                    rhs: Box::new(CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Eq,
                        lhs: Box::new(CanonV4Expr::Index {
                            base: Box::new(src_c),
                            idx: Box::new(CanonV4Expr::Var(b_m)),
                        }),
                        rhs: Box::new(res_k),
                    }),
                }),
            };
            let ms = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: k_m,
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res.clone()),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::And,
                    lhs: Box::new(p_k_c),
                    rhs: Box::new(CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Eq,
                        lhs: Box::new(cnt_res),
                        rhs: Box::new(cnt_src),
                    }),
                }),
            };
            (le, ms)
        } else {
            let le = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(len_res.clone()),
                rhs: Box::new(len_src.clone()),
            };
            let res_k = CanonV4Expr::Index {
                base: Box::new(res_c.clone()),
                idx: Box::new(CanonV4Expr::Var(k_m.clone())),
            };
            let cnt_res = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Count,
                var: a_m.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res.clone()),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c.clone()),
                        idx: Box::new(CanonV4Expr::Var(a_m)),
                    }),
                    rhs: Box::new(res_k.clone()),
                }),
            };
            let cnt_src = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Count,
                var: b_m.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_src),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(src_c),
                        idx: Box::new(CanonV4Expr::Var(b_m)),
                    }),
                    rhs: Box::new(res_k),
                }),
            };
            let ms = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: k_m,
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res.clone()),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(cnt_res),
                    rhs: Box::new(cnt_src),
                }),
            };
            (le, ms)
        };

        // 2. Pairwise lexicographic sort order + explicit tie-breaker!
        let i_ord = self.fresh_name("i", "ord");
        let j_ord = self.fresh_name("j", "ord");
        let ei = CanonV4Expr::Index {
            base: Box::new(res_c.clone()),
            idx: Box::new(CanonV4Expr::Var(i_ord.clone())),
        };
        let ej = CanonV4Expr::Index {
            base: Box::new(res_c),
            idx: Box::new(CanonV4Expr::Var(j_ord.clone())),
        };

        let tie_pred = match tie_policy {
            OrderTie::FieldAsc(f) => {
                self.obligations
                    .exposed_choices
                    .push(format!("order_by tie policy: {f}_asc (deterministic)"));
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Le,
                    lhs: Box::new(CanonV4Expr::Field {
                        base: Box::new(ei.clone()),
                        field: f.clone(),
                    }),
                    rhs: Box::new(CanonV4Expr::Field {
                        base: Box::new(ej.clone()),
                        field: f.clone(),
                    }),
                }
            }
            OrderTie::FieldDesc(f) => {
                self.obligations
                    .exposed_choices
                    .push(format!("order_by tie policy: {f}_desc (deterministic)"));
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Ge,
                    lhs: Box::new(CanonV4Expr::Field {
                        base: Box::new(ei.clone()),
                        field: f.clone(),
                    }),
                    rhs: Box::new(CanonV4Expr::Field {
                        base: Box::new(ej.clone()),
                        field: f.clone(),
                    }),
                }
            }
            OrderTie::Lexicographic | OrderTie::Smallest => {
                self.obligations
                    .exposed_choices
                    .push("order_by tie policy: lexicographic/smallest (deterministic)".into());
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Le,
                    lhs: Box::new(ei.clone()),
                    rhs: Box::new(ej.clone()),
                }
            }
            OrderTie::Largest => {
                self.obligations
                    .exposed_choices
                    .push("order_by tie policy: largest (deterministic)".into());
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Ge,
                    lhs: Box::new(ei.clone()),
                    rhs: Box::new(ej.clone()),
                }
            }
            OrderTie::Unique => {
                self.obligations
                    .exposed_choices
                    .push("order_by tie policy: unique (strict)".into());
                CanonV4Expr::BoolLit(false)
            }
            OrderTie::Any => {
                self.obligations.exposed_choices.push(
                    "order_by tie policy: any (permitted nondeterministic tie choice)".into(),
                );
                CanonV4Expr::BoolLit(true)
            }
        };

        // Fold sort keys right-to-left: (k_i < k_j) || ((k_i == k_j) && rest)
        let mut order_pred = tie_pred;
        for key in keys.iter().rev() {
            let ki = CanonV4Expr::Field {
                base: Box::new(ei.clone()),
                field: key.field.clone(),
            };
            let kj = CanonV4Expr::Field {
                base: Box::new(ej.clone()),
                field: key.field.clone(),
            };
            let strict_op = match key.dir {
                SortDir::Asc => CanonV4BinOp::Lt,
                SortDir::Desc => CanonV4BinOp::Gt,
            };
            let strict_cmp = CanonV4Expr::BinOp {
                op: strict_op,
                lhs: Box::new(ki.clone()),
                rhs: Box::new(kj.clone()),
            };
            let eq_cmp = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(ki),
                rhs: Box::new(kj),
            };
            order_pred = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Or,
                lhs: Box::new(strict_cmp),
                rhs: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::And,
                    lhs: Box::new(eq_cmp),
                    rhs: Box::new(order_pred),
                }),
            };
        }

        let sorted_pred = CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Forall,
            var: i_ord.clone(),
            lo: Box::new(CanonV4Expr::U64Lit(0)),
            hi: Box::new(len_res.clone()),
            body: Box::new(CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: j_ord,
                lo: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Add,
                    lhs: Box::new(CanonV4Expr::Var(i_ord)),
                    rhs: Box::new(CanonV4Expr::U64Lit(1)),
                }),
                hi: Box::new(len_res),
                body: Box::new(order_pred),
            }),
        };

        let key_names: Vec<String> = keys
            .iter()
            .map(|k| {
                format!(
                    "{} {}",
                    k.field,
                    if k.dir == SortDir::Asc { "asc" } else { "desc" }
                )
            })
            .collect();
        self.record_step(
            "ordered_view_expand",
            format!(
                "lowered multi-key `order by ({})` with explicit tie policy",
                key_names.join(", ")
            ),
            span,
            format!("order by ({})", key_names.join(", ")),
            "multiset preservation + lexicographic pairwise total order + tie-breaker".to_string(),
        );

        Ok(CanonV4Expr::BinOp {
            op: CanonV4BinOp::And,
            lhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(len_eq),
                rhs: Box::new(multiset_eq),
            }),
            rhs: Box::new(sorted_pred),
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_eq_best(
        &mut self,
        lhs: &AExpr,
        var: &str,
        domain_ty: &AType,
        explicit_range: Option<&(Box<AExpr>, Box<AExpr>)>,
        where_pred: &AExpr,
        dir: OptDir,
        objectives: &[AExpr],
        tie: CanonV4TiePolicy,
        empty: Option<&BestEmptyOutcome>,
        const_env: &BTreeMap<String, u64>,
        state_names: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<CanonV4Expr, AuthoringError> {
        let Some(empty_outcome) = empty else {
            return Err(AuthoringError::AmbiguousEmptyObjective {
                span,
                message: "`best { ... }` MUST declare an explicit `empty None` or `empty Reject(Code)` outcome"
                    .into(),
            });
        };
        self.has_best = true;
        self.detected_tie_override = Some(tie);

        let (lo_c, hi_c) = if let Some((lo, hi)) = explicit_range {
            (
                self.lower_expr(lo, const_env, state_names, span, depth)?,
                self.lower_expr(hi, const_env, state_names, span, depth)?,
            )
        } else if let Some(ub) = self.extract_refinement_upper_bound(domain_ty, const_env) {
            (
                CanonV4Expr::U64Lit(0),
                self.lower_expr(&ub, const_env, state_names, span, depth)?,
            )
        } else {
            return Err(AuthoringError::UninstantiatedBound {
                name: var.to_string(),
                span,
                message: "`best` domain type must have a finite refinement upper bound (e.g. `type Path = U64 where self < 256`) or explicit `in lo..hi` range"
                    .into(),
            });
        };

        let res_c = self.lower_expr(lhs, const_env, state_names, span, depth)?;
        let p_ex = self.fresh_name(var, "best");
        let sel_v = self.fresh_name(var, "sel");
        let q_v = self.fresh_name("q", "best");

        let subst_var =
            |exp: &mut Self, e: &AExpr, target: &str| -> Result<CanonV4Expr, AuthoringError> {
                let mut smap = BTreeMap::new();
                smap.insert(var.to_string(), AExpr::Var(target.to_string()));
                let sub = exp.hygienic_subst(e, &smap, span);
                exp.lower_expr(&sub, const_env, state_names, span, depth)
            };

        let pred_ex = subst_var(self, where_pred, &p_ex)?;
        let pred_sel = subst_var(self, where_pred, &sel_v)?;
        let pred_q = subst_var(self, where_pred, &q_v)?;

        let exists_feasible = CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Exists,
            var: p_ex,
            lo: Box::new(lo_c.clone()),
            hi: Box::new(hi_c.clone()),
            body: Box::new(pred_ex),
        };

        // Build lexicographic comparison across objectives + tie policy
        let tie_cmp = match tie {
            CanonV4TiePolicy::Lexicographic | CanonV4TiePolicy::Smallest => {
                self.obligations.exposed_choices.push(format!(
                    "best selection tie policy: {:?} (deterministic)",
                    tie
                ));
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Le,
                    lhs: Box::new(CanonV4Expr::Var(sel_v.clone())),
                    rhs: Box::new(CanonV4Expr::Var(q_v.clone())),
                }
            }
            CanonV4TiePolicy::Largest => {
                self.obligations
                    .exposed_choices
                    .push("best selection tie policy: Largest (deterministic)".into());
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Ge,
                    lhs: Box::new(CanonV4Expr::Var(sel_v.clone())),
                    rhs: Box::new(CanonV4Expr::Var(q_v.clone())),
                }
            }
            CanonV4TiePolicy::Unique => {
                self.obligations
                    .exposed_choices
                    .push("best selection tie policy: Unique (unique optimum required)".into());
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Var(sel_v.clone())),
                    rhs: Box::new(CanonV4Expr::Var(q_v.clone())),
                }
            }
            CanonV4TiePolicy::Any => {
                self.obligations.exposed_choices.push(
                    "best selection tie policy: Any (permitted nondeterministic tie choice)".into(),
                );
                CanonV4Expr::BoolLit(true)
            }
        };

        let strict_op = match dir {
            OptDir::Minimize => CanonV4BinOp::Lt,
            OptDir::Maximize => CanonV4BinOp::Gt,
        };
        let mut opt_cmp = tie_cmp;
        for obj in objectives.iter().rev() {
            let o_sel = subst_var(self, obj, &sel_v)?;
            let o_q = subst_var(self, obj, &q_v)?;
            let strict = CanonV4Expr::BinOp {
                op: strict_op,
                lhs: Box::new(o_sel.clone()),
                rhs: Box::new(o_q.clone()),
            };
            let eq = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(o_sel),
                rhs: Box::new(o_q),
            };
            opt_cmp = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Or,
                lhs: Box::new(strict),
                rhs: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::And,
                    lhs: Box::new(eq),
                    rhs: Box::new(opt_cmp),
                }),
            };
        }

        let in_bounds = CanonV4Expr::BinOp {
            op: CanonV4BinOp::And,
            lhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Ge,
                lhs: Box::new(CanonV4Expr::Var(sel_v.clone())),
                rhs: Box::new(lo_c.clone()),
            }),
            rhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Lt,
                lhs: Box::new(CanonV4Expr::Var(sel_v.clone())),
                rhs: Box::new(hi_c.clone()),
            }),
        };
        let optimal_for_sel = CanonV4Expr::BinOp {
            op: CanonV4BinOp::And,
            lhs: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(in_bounds),
                rhs: Box::new(pred_sel),
            }),
            rhs: Box::new(CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: q_v,
                lo: Box::new(lo_c),
                hi: Box::new(hi_c),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Imp,
                    lhs: Box::new(pred_q),
                    rhs: Box::new(opt_cmp),
                }),
            }),
        };

        let result_expr = match empty_outcome {
            BestEmptyOutcome::NoneVal => {
                self.obligations
                    .rejected_domain
                    .push("best empty domain -> returns Option::None".into());
                let unused_v = self.fresh_name(var, "unused");
                CanonV4Expr::If {
                    cond: Box::new(exists_feasible),
                    then_e: Box::new(CanonV4Expr::Match {
                        scrut: Box::new(res_c.clone()),
                        arms: vec![
                            ("Some".into(), vec![sel_v], optimal_for_sel),
                            ("None".into(), vec![], CanonV4Expr::BoolLit(false)),
                        ],
                    }),
                    else_e: Box::new(CanonV4Expr::Match {
                        scrut: Box::new(res_c),
                        arms: vec![
                            ("None".into(), vec![], CanonV4Expr::BoolLit(true)),
                            ("Some".into(), vec![unused_v], CanonV4Expr::BoolLit(false)),
                        ],
                    }),
                }
            }
            BestEmptyOutcome::Reject(code) => {
                self.obligations
                    .rejected_domain
                    .push(format!("best empty domain -> Reject({code})"));
                CanonV4Expr::If {
                    cond: Box::new(exists_feasible),
                    then_e: Box::new(CanonV4Expr::Let {
                        name: sel_v,
                        val: Box::new(res_c),
                        body: Box::new(optimal_for_sel),
                    }),
                    else_e: Box::new(CanonV4Expr::BoolLit(false)),
                }
            }
        };

        self.record_step(
            "selection_best_expand",
            format!(
                "lowered `best` selection over '{var}' ({:?}, tie={:?}, empty={:?})",
                dir, tie, empty_outcome
            ),
            span,
            format!("best {{ {var} : ... }}"),
            "bounded feasibility + lexicographic optimality + tie + empty handler".to_string(),
        );
        Ok(result_expr)
    }

    fn lower_eq_distinct(
        &mut self,
        lhs: &AExpr,
        source: &AExpr,
        const_env: &BTreeMap<String, u64>,
        state_names: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<CanonV4Expr, AuthoringError> {
        let res_c = self.lower_expr(lhs, const_env, state_names, span, depth)?;
        let src_c = self.lower_expr(source, const_env, state_names, span, depth)?;
        let len_res = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![res_c.clone()],
        };
        let len_src = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![src_c.clone()],
        };
        let i1 = self.fresh_name("i", "dist");
        let j1 = self.fresh_name("j", "dist");
        let k1 = self.fresh_name("k", "dist");
        let m1 = self.fresh_name("m", "dist");
        let m2 = self.fresh_name("m", "dist");
        let k2 = self.fresh_name("k", "dist");

        let no_dups = CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Forall,
            var: i1.clone(),
            lo: Box::new(CanonV4Expr::U64Lit(0)),
            hi: Box::new(len_res.clone()),
            body: Box::new(CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: j1.clone(),
                lo: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Add,
                    lhs: Box::new(CanonV4Expr::Var(i1.clone())),
                    rhs: Box::new(CanonV4Expr::U64Lit(1)),
                }),
                hi: Box::new(len_res.clone()),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Ne,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c.clone()),
                        idx: Box::new(CanonV4Expr::Var(i1)),
                    }),
                    rhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c.clone()),
                        idx: Box::new(CanonV4Expr::Var(j1)),
                    }),
                }),
            }),
        };
        let fwd_inclusion = CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Forall,
            var: k1.clone(),
            lo: Box::new(CanonV4Expr::U64Lit(0)),
            hi: Box::new(len_src.clone()),
            body: Box::new(CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Exists,
                var: m1.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_res.clone()),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c.clone()),
                        idx: Box::new(CanonV4Expr::Var(m1)),
                    }),
                    rhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(src_c.clone()),
                        idx: Box::new(CanonV4Expr::Var(k1)),
                    }),
                }),
            }),
        };
        let rev_inclusion = CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Forall,
            var: m2.clone(),
            lo: Box::new(CanonV4Expr::U64Lit(0)),
            hi: Box::new(len_res),
            body: Box::new(CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Exists,
                var: k2.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_src),
                body: Box::new(CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(res_c),
                        idx: Box::new(CanonV4Expr::Var(m2)),
                    }),
                    rhs: Box::new(CanonV4Expr::Index {
                        base: Box::new(src_c),
                        idx: Box::new(CanonV4Expr::Var(k2)),
                    }),
                }),
            }),
        };
        self.record_step(
            "grouping_expand",
            "lowered `distinct(...)` to pairwise uniqueness + bidirectional membership equivalence",
            span,
            "distinct(...)",
            "pairwise unique + forward inclusion + reverse inclusion".to_string(),
        );
        Ok(conjoin_exprs(vec![no_dups, fwd_inclusion, rev_inclusion]))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_eq_grouped_agg(
        &mut self,
        lhs: &AExpr,
        kind: CanonV4QuantKind,
        elem_expr: &AExpr,
        var: &str,
        source: &AExpr,
        filter: Option<&AExpr>,
        key_expr: &AExpr,
        const_env: &BTreeMap<String, u64>,
        state_names: &BTreeSet<String>,
        span: AuthoringSpan,
        depth: usize,
    ) -> Result<CanonV4Expr, AuthoringError> {
        let res_c = self.lower_expr(lhs, const_env, state_names, span, depth)?;
        let src_c = self.lower_expr(source, const_env, state_names, span, depth)?;
        let len_src = CanonV4Expr::Call {
            func: "len".into(),
            args: vec![src_c.clone()],
        };
        let outer_i = self.fresh_name("g", "grp");
        let inner_j = self.fresh_name("j", "grp");

        let mut smap_outer = BTreeMap::new();
        smap_outer.insert(
            var.to_string(),
            AExpr::Index {
                base: Box::new(source.clone()),
                idx: Box::new(AExpr::Var(outer_i.clone())),
            },
        );
        let k_outer = self.hygienic_subst(key_expr, &smap_outer, span);
        let k_outer_c = self.lower_expr(&k_outer, const_env, state_names, span, depth)?;

        let mut smap_inner = BTreeMap::new();
        smap_inner.insert(
            var.to_string(),
            AExpr::Index {
                base: Box::new(source.clone()),
                idx: Box::new(AExpr::Var(inner_j.clone())),
            },
        );
        let k_inner = self.hygienic_subst(key_expr, &smap_inner, span);
        let k_inner_c = self.lower_expr(&k_inner, const_env, state_names, span, depth)?;
        let key_eq = CanonV4Expr::BinOp {
            op: CanonV4BinOp::Eq,
            lhs: Box::new(k_inner_c),
            rhs: Box::new(k_outer_c.clone()),
        };
        let cond = if let Some(flt) = filter {
            let fs = self.hygienic_subst(flt, &smap_inner, span);
            let fc = self.lower_expr(&fs, const_env, state_names, span, depth)?;
            CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(key_eq),
                rhs: Box::new(fc),
            }
        } else {
            key_eq
        };
        let inner_body = match kind {
            CanonV4QuantKind::Sum => {
                let es = self.hygienic_subst(elem_expr, &smap_inner, span);
                let ec = self.lower_expr(&es, const_env, state_names, span, depth)?;
                CanonV4Expr::If {
                    cond: Box::new(cond),
                    then_e: Box::new(ec),
                    else_e: Box::new(CanonV4Expr::U64Lit(0)),
                }
            }
            _ => cond,
        };
        self.record_step(
            "grouping_expand",
            format!("lowered grouped {:?} over '{var}'", kind),
            span,
            "group by",
            "per-key quantified aggregation equality".to_string(),
        );
        Ok(CanonV4Expr::Quant {
            kind: CanonV4QuantKind::Forall,
            var: outer_i,
            lo: Box::new(CanonV4Expr::U64Lit(0)),
            hi: Box::new(len_src.clone()),
            body: Box::new(CanonV4Expr::BinOp {
                op: CanonV4BinOp::Eq,
                lhs: Box::new(CanonV4Expr::Index {
                    base: Box::new(res_c),
                    idx: Box::new(k_outer_c),
                }),
                rhs: Box::new(CanonV4Expr::Quant {
                    kind,
                    var: inner_j,
                    lo: Box::new(CanonV4Expr::U64Lit(0)),
                    hi: Box::new(len_src),
                    body: Box::new(inner_body),
                }),
            }),
        })
    }

    fn expand_instantiation(
        &mut self,
        inst: &AInstantiate,
        outer_type_env: &BTreeMap<String, AType>,
        outer_const_env: &BTreeMap<String, u64>,
        caller_outer_scope: &BTreeSet<String>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        let depth = self.active_stack.len() + 1;
        if self.active_stack.contains(&inst.template_name) {
            let mut cycle = self.active_stack.clone();
            cycle.push(inst.template_name.clone());
            return Err(AuthoringError::CircularTemplate {
                cycle,
                span: inst.span,
            });
        }
        if depth > MAX_TEMPLATE_DEPTH {
            return Err(AuthoringError::RunawayExpansion {
                kind: "template_nesting_depth",
                actual: depth,
                limit: MAX_TEMPLATE_DEPTH,
                span: inst.span,
            });
        }
        self.total_instantiations += 1;
        if self.total_instantiations > MAX_INSTANTIATIONS {
            return Err(AuthoringError::RunawayExpansion {
                kind: "instantiation_count",
                actual: self.total_instantiations,
                limit: MAX_INSTANTIATIONS,
                span: inst.span,
            });
        }
        let Some(&tmpl) = self.templates.get(&inst.template_name) else {
            return Err(AuthoringError::UninstantiatedBound {
                name: inst.template_name.clone(),
                span: inst.span,
                message: format!("unknown template '{}'", inst.template_name),
            });
        };
        if tmpl.params.len() != inst.args.len() {
            return Err(AuthoringError::UninstantiatedBound {
                name: inst.template_name.clone(),
                span: inst.span,
                message: format!(
                    "template '{}' expects {} argument(s), got {}",
                    inst.template_name,
                    tmpl.params.len(),
                    inst.args.len()
                ),
            });
        }

        let mut type_env = BTreeMap::new();
        let mut const_env = BTreeMap::new();
        let mut arg_strs = Vec::with_capacity(inst.args.len());
        let mut typed_args = Vec::with_capacity(inst.args.len());

        for (param, arg) in tmpl.params.iter().zip(inst.args.iter()) {
            match (param, arg) {
                (TemplateParam::Type(pn), TemplateArg::Type(at)) => {
                    // Resolve through outer_type_env if nested instantiation passes an outer type param
                    let resolved_at = resolve_atype_env(at, outer_type_env);
                    arg_strs.push(format_atype_brief(&resolved_at));
                    let (cty, _) = self.lower_type(
                        &resolved_at,
                        &BTreeMap::new(),
                        outer_const_env,
                        caller_outer_scope,
                        inst.span,
                        MAX_AUTHORING_PARSE_DEPTH,
                    )?;
                    typed_args.push(ElabTemplateArg::Ty(cty));
                    type_env.insert(pn.clone(), resolved_at);
                }
                (TemplateParam::Const { name: pn, .. }, TemplateArg::Const(ce)) => {
                    let v = self.eval_const(ce, outer_const_env, inst.span)?;
                    arg_strs.push(v.to_string());
                    typed_args.push(ElabTemplateArg::Const(v));
                    const_env.insert(pn.clone(), v);
                }
                (
                    TemplateParam::Const { name: pn, .. },
                    TemplateArg::Type(AType::Named { name: vn, args }),
                ) if args.is_empty() => {
                    if let Some(&v) = outer_const_env.get(vn) {
                        arg_strs.push(v.to_string());
                        typed_args.push(ElabTemplateArg::Const(v));
                        const_env.insert(pn.clone(), v);
                    } else {
                        return Err(AuthoringError::NonConstTemplateArg {
                            template: inst.template_name.clone(),
                            param: pn.clone(),
                            span: inst.span,
                            message: format!(
                                "identifier '{vn}' is not a compile-time constant (runtime variables/code forbidden in template const args)"
                            ),
                        });
                    }
                }
                (p, TemplateArg::InvalidExpr { desc, span: aspan }) => {
                    let pn = match p {
                        TemplateParam::Type(s) | TemplateParam::Const { name: s, .. } => s.clone(),
                    };
                    return Err(AuthoringError::NonConstTemplateArg {
                        template: inst.template_name.clone(),
                        param: pn,
                        span: *aspan,
                        message: format!(
                            "executable expression ({desc}) rejected in compile-time template argument"
                        ),
                    });
                }
                (p, other) => {
                    let pn = match p {
                        TemplateParam::Type(s) | TemplateParam::Const { name: s, .. } => s.clone(),
                    };
                    return Err(AuthoringError::NonConstTemplateArg {
                        template: inst.template_name.clone(),
                        param: pn,
                        span: inst.span,
                        message: format!(
                            "template argument kind mismatch ({other:?}) for parameter"
                        ),
                    });
                }
            }
        }

        // Hygiene check: inspect template-internal binders (`let`, `forall`, `exists`, `sum`, `count`).
        // If caller supplied extra clauses inside `instantiate ... { ... }`, check that NO caller
        // free variable attempts to capture an internal binder of the template!
        let mut internal_binders = BTreeSet::new();
        collect_behavior_internal_binders(&tmpl.body, &mut internal_binders);
        let mut tmpl_public_names = BTreeSet::new();
        collect_behavior_public_names(&tmpl.body, &mut tmpl_public_names);
        tmpl_public_names.extend(caller_outer_scope.iter().cloned());
        tmpl_public_names.extend(const_env.keys().cloned());
        tmpl_public_names.insert("result".into());

        // Check caller extra clauses for capture attempts against template-internal binders!
        for (ex, esp) in inst
            .extra_invariants
            .iter()
            .chain(inst.extra_ensures.iter())
            .chain(inst.extra_assumes.iter())
        {
            let mut fvs = BTreeSet::new();
            collect_free_vars(ex, &BTreeSet::new(), &mut fvs);
            for fv in &fvs {
                if internal_binders.contains(fv) && !tmpl_public_names.contains(fv) {
                    return Err(AuthoringError::CaptureViolation {
                        name: fv.clone(),
                        binder: fv.clone(),
                        span: *esp,
                        message: format!(
                            "caller expression references free variable '{fv}' matching template-internal binder '{fv}' in '{}'; capture is forbidden",
                            inst.template_name
                        ),
                    });
                }
            }
        }

        // Alpha-rename template-internal binders that collide with any caller-side identifier
        // so caller identifiers can NEVER be accidentally captured by template-internal binders!
        let mut caller_fvs = BTreeSet::new();
        for (ex, _) in inst
            .extra_invariants
            .iter()
            .chain(inst.extra_ensures.iter())
            .chain(inst.extra_assumes.iter())
        {
            collect_free_vars(ex, &BTreeSet::new(), &mut caller_fvs);
        }
        // Also collect free variables inside any refinement predicates of passed type arguments!
        for ty_arg in type_env.values() {
            collect_type_refinement_fvs(ty_arg, &self.type_aliases, &mut caller_fvs);
        }
        // Check if any type-arg refinement attempts to capture an internal binder not in scope!
        for fv in &caller_fvs {
            if internal_binders.contains(fv) && !tmpl_public_names.contains(fv) {
                return Err(AuthoringError::CaptureViolation {
                    name: fv.clone(),
                    binder: fv.clone(),
                    span: inst.span,
                    message: format!(
                        "type-argument refinement references unbound variable '{fv}' matching template-internal binder '{fv}' in '{}'; capture is forbidden",
                        inst.template_name
                    ),
                });
            }
        }

        self.active_stack.push(inst.template_name.clone());
        self.instantiations.push(InstantiationRecord {
            template_name: inst.template_name.clone(),
            alias_name: inst.alias_name.clone(),
            args: arg_strs.clone(),
            typed_args,
            authored_span: inst.span,
            depth,
        });
        self.record_step(
            "template_instantiate",
            format!(
                "instantiated {}<{}> as {}",
                inst.template_name,
                arg_strs.join(", "),
                inst.alias_name
            ),
            inst.span,
            format!("{}<{}>", inst.template_name, arg_strs.join(", ")),
            inst.alias_name.clone(),
        );

        let mut body_clone = tmpl.body.clone();
        // Fail closed BEFORE lowering if the instantiate block supplies any extra clause not
        // supported by the template's behavior kind (NEVER silently drop user obligations!).
        match &body_clone {
            ABehavior::Pure(_) => {
                if let Some((_, sp)) = inst.extra_invariants.first() {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: *sp,
                        message: format!(
                            "instantiate block for pure template '{}' does not support extra `invariant` clauses",
                            inst.template_name
                        ),
                    });
                }
                if let Some(v) = inst.extra_views.first() {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: v.span,
                        message: format!(
                            "instantiate block for pure template '{}' does not support extra `view` declarations",
                            inst.template_name
                        ),
                    });
                }
            }
            ABehavior::Transition(_) => {
                if let Some((_, sp)) = inst.extra_ensures.first() {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: *sp,
                        message: format!(
                            "instantiate block for transition/machine template '{}' does not support top-level `ensure` clauses (use `invariant` or `assume`)",
                            inst.template_name
                        ),
                    });
                }
            }
            ABehavior::BiRel(_) => {
                if let Some((_, sp)) = inst
                    .extra_invariants
                    .first()
                    .or_else(|| inst.extra_ensures.first())
                    .or_else(|| inst.extra_assumes.first())
                {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: *sp,
                        message: format!(
                            "instantiate block for birel template '{}' does not support extra `invariant`/`ensure`/`assume` clauses",
                            inst.template_name
                        ),
                    });
                }
                if let Some(v) = inst.extra_views.first() {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: v.span,
                        message: format!(
                            "instantiate block for birel template '{}' does not support extra `view` declarations",
                            inst.template_name
                        ),
                    });
                }
            }
            ABehavior::Compose(_) => {
                if let Some((_, sp)) = inst
                    .extra_ensures
                    .first()
                    .or_else(|| inst.extra_assumes.first())
                {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: *sp,
                        message: format!(
                            "instantiate block for compose template '{}' does not support extra `ensure`/`assume` clauses (only `invariant` is supported)",
                            inst.template_name
                        ),
                    });
                }
                if let Some(v) = inst.extra_views.first() {
                    self.active_stack.pop();
                    return Err(AuthoringError::Semantic {
                        span: v.span,
                        message: format!(
                            "instantiate block for compose template '{}' does not support extra `view` declarations",
                            inst.template_name
                        ),
                    });
                }
            }
        }

        // Alpha-rename any template-internal binder (including template-level `p.lets`/`h.lets`
        // binders!) colliding with parameter names, state names, or caller free variables, AND
        // scope template-level `lets` strictly around template clauses BEFORE appending caller extras!
        let mut avoid_set = caller_fvs;
        avoid_set.extend(tmpl_public_names);
        self.alpha_rename_colliding_binders_in_behavior(&mut body_clone, &avoid_set, inst.span);

        // Apply alias name & caller extras
        match &mut body_clone {
            ABehavior::Pure(p) => {
                p.name = inst.alias_name.clone();
                for (e, _) in &inst.extra_ensures {
                    p.ensures.push(e.clone());
                }
                for (a, _) in &inst.extra_assumes {
                    p.assumes.push(a.clone());
                }
            }
            ABehavior::Transition(tr) => {
                tr.name = inst.alias_name.clone();
                for (inv, _) in &inst.extra_invariants {
                    tr.invariants.push(inv.clone());
                }
                for (a, sp) in &inst.extra_assumes {
                    tr.assumes.push((a.clone(), *sp));
                }
                for v in &inst.extra_views {
                    tr.views.push(v.clone());
                }
            }
            ABehavior::BiRel(b) => {
                b.name = inst.alias_name.clone();
            }
            ABehavior::Compose(c) => {
                c.name = inst.alias_name.clone();
                for (inv, _) in &inst.extra_invariants {
                    c.invariants.push(inv.clone());
                }
            }
        }

        let res = self.lower_behavior(&body_clone, &type_env, &const_env);
        self.active_stack.pop();
        res
    }

    fn alpha_rename_lets_and_clauses(
        &mut self,
        lets: &mut Vec<(String, AExpr)>,
        accept: &mut Option<AExpr>,
        ensures: &mut Vec<AExpr>,
        avoid: &BTreeSet<String>,
        span: AuthoringSpan,
    ) {
        for i in 0..lets.len() {
            lets[i].1 = self.alpha_rename_avoid(&lets[i].1, avoid, span);
            let old_name = lets[i].0.clone();
            if avoid.contains(&old_name) {
                let fresh = self.fresh_name(&old_name, "hyg");
                self.record_step(
                    "hygienic_alpha_rename",
                    format!(
                        "alpha-renamed template-level let binder '{old_name}' -> '{fresh}' to prevent capture"
                    ),
                    span,
                    format!("let {old_name} = ..."),
                    format!("let {fresh} = ..."),
                );
                lets[i].0 = fresh.clone();
                let mut shadowed = false;
                for (later_name, later_val) in lets.iter_mut().skip(i + 1) {
                    *later_val = alpha_rename_var(later_val, &old_name, &fresh);
                    if later_name == &old_name {
                        shadowed = true;
                        break;
                    }
                }
                if !shadowed {
                    if let Some(a) = accept.as_mut() {
                        *a = alpha_rename_var(a, &old_name, &fresh);
                    }
                    for e in ensures.iter_mut() {
                        *e = alpha_rename_var(e, &old_name, &fresh);
                    }
                }
            }
        }
        if let Some(a) = accept.as_mut() {
            *a = self.alpha_rename_avoid(a, avoid, span);
        }
        for e in ensures.iter_mut() {
            *e = self.alpha_rename_avoid(e, avoid, span);
        }
        // Scope template-level `lets` strictly around the template's own clauses so caller extras
        // appended afterwards can NEVER fall inside a template-local `let` scope!
        scope_lets_around_clauses(lets, accept, ensures);
    }

    fn alpha_rename_colliding_binders_in_behavior(
        &mut self,
        beh: &mut ABehavior,
        avoid: &BTreeSet<String>,
        span: AuthoringSpan,
    ) {
        match beh {
            ABehavior::Pure(p) => {
                let mut p_avoid = avoid.clone();
                for pm in &p.params {
                    p_avoid.insert(pm.name.clone());
                }
                for e in &mut p.doms {
                    *e = self.alpha_rename_avoid(e, &p_avoid, span);
                }
                for e in &mut p.assumes {
                    *e = self.alpha_rename_avoid(e, &p_avoid, span);
                }
                self.alpha_rename_lets_and_clauses(
                    &mut p.lets,
                    &mut p.accept,
                    &mut p.ensures,
                    &p_avoid,
                    span,
                );
            }
            ABehavior::Transition(tr) => {
                let mut tr_avoid = avoid.clone();
                for sf in &tr.states {
                    tr_avoid.insert(sf.name.clone());
                }
                for sf in &mut tr.states {
                    sf.init = self.alpha_rename_avoid(&sf.init, &tr_avoid, span);
                }
                for v in &mut tr.views {
                    let mut v_avoid = tr_avoid.clone();
                    for pm in &v.params {
                        v_avoid.insert(pm.name.clone());
                    }
                    v.body = self.alpha_rename_avoid(&v.body, &v_avoid, span);
                }
                for h in &mut tr.handlers {
                    let mut h_avoid = tr_avoid.clone();
                    for pm in &h.params {
                        h_avoid.insert(pm.name.clone());
                    }
                    for e in &mut h.doms {
                        *e = self.alpha_rename_avoid(e, &h_avoid, span);
                    }
                    for e in &mut h.assumes {
                        *e = self.alpha_rename_avoid(e, &h_avoid, span);
                    }
                    for ec in &mut h.emits {
                        for a in &mut ec.args {
                            *a = self.alpha_rename_avoid(a, &h_avoid, span);
                        }
                    }
                    self.alpha_rename_lets_and_clauses(
                        &mut h.lets,
                        &mut h.accept,
                        &mut h.ensures,
                        &h_avoid,
                        span,
                    );
                }
                for inv in &mut tr.invariants {
                    *inv = self.alpha_rename_avoid(inv, &tr_avoid, span);
                }
                for (c, _) in &mut tr.conserves {
                    *c = self.alpha_rename_avoid(c, &tr_avoid, span);
                }
                for (u, _) in &mut tr.uniques {
                    *u = self.alpha_rename_avoid(u, &tr_avoid, span);
                }
                for (pr, _) in &mut tr.preserves {
                    *pr = self.alpha_rename_avoid(pr, &tr_avoid, span);
                }
                for (nd, _) in &mut tr.nondecreasings {
                    *nd = self.alpha_rename_avoid(nd, &tr_avoid, span);
                }
                for (ni, _) in &mut tr.nonincreasings {
                    *ni = self.alpha_rename_avoid(ni, &tr_avoid, span);
                }
                for (a, _) in &mut tr.assumes {
                    *a = self.alpha_rename_avoid(a, &tr_avoid, span);
                }
                for r in &mut tr.releases {
                    r.when_e = self.alpha_rename_avoid(&r.when_e, &tr_avoid, span);
                    r.reveal_e = self.alpha_rename_avoid(&r.reveal_e, &tr_avoid, span);
                }
            }
            ABehavior::BiRel(b) => {
                let mut b_avoid = avoid.clone();
                b_avoid.insert(b.a_name.clone());
                b_avoid.insert(b.b_name.clone());
                b.dom_fwd = self.alpha_rename_avoid(&b.dom_fwd, &b_avoid, span);
                b.dom_inv = self.alpha_rename_avoid(&b.dom_inv, &b_avoid, span);
                b.canon_a = self.alpha_rename_avoid(&b.canon_a, &b_avoid, span);
                b.canon_b = self.alpha_rename_avoid(&b.canon_b, &b_avoid, span);
                b.rel = self.alpha_rename_avoid(&b.rel, &b_avoid, span);
            }
            ABehavior::Compose(c) => {
                for inv in &mut c.invariants {
                    *inv = self.alpha_rename_avoid(inv, avoid, span);
                }
            }
        }
    }

    fn alpha_rename_avoid(
        &mut self,
        expr: &AExpr,
        avoid: &BTreeSet<String>,
        span: AuthoringSpan,
    ) -> AExpr {
        match expr {
            AExpr::UnitLit
            | AExpr::BoolLit(_)
            | AExpr::U64Lit(_)
            | AExpr::I64Lit(_)
            | AExpr::RatLit { .. }
            | AExpr::StrLit(_)
            | AExpr::Var(_)
            | AExpr::Old(_)
            | AExpr::Next(_)
            | AExpr::Prime(_) => expr.clone(),
            AExpr::Let { name, val, body } => {
                let nv = Box::new(self.alpha_rename_avoid(val, avoid, span));
                if avoid.contains(name) {
                    let fresh = self.fresh_name(name, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed template-internal let binder '{name}' -> '{fresh}'"),
                        span,
                        name.clone(),
                        fresh.clone(),
                    );
                    let renamed = alpha_rename_var(body, name, &fresh);
                    AExpr::Let {
                        name: fresh,
                        val: nv,
                        body: Box::new(self.alpha_rename_avoid(&renamed, avoid, span)),
                    }
                } else {
                    AExpr::Let {
                        name: name.clone(),
                        val: nv,
                        body: Box::new(self.alpha_rename_avoid(body, avoid, span)),
                    }
                }
            }
            AExpr::Match { scrut, arms } => {
                let nscrut = Box::new(self.alpha_rename_avoid(scrut, avoid, span));
                let mut narms = Vec::with_capacity(arms.len());
                for (ctor, binds, body) in arms {
                    let mut cur_body = body.clone();
                    let mut new_binds = Vec::with_capacity(binds.len());
                    for b in binds {
                        if avoid.contains(b) {
                            let fresh = self.fresh_name(b, "hyg");
                            self.record_step(
                                "hygienic_alpha_rename",
                                format!(
                                    "alpha-renamed template-internal match binder '{b}' -> '{fresh}'"
                                ),
                                span,
                                b.clone(),
                                fresh.clone(),
                            );
                            cur_body = alpha_rename_var(&cur_body, b, &fresh);
                            new_binds.push(fresh);
                        } else {
                            new_binds.push(b.clone());
                        }
                    }
                    let nb = self.alpha_rename_avoid(&cur_body, avoid, span);
                    narms.push((ctor.clone(), new_binds, nb));
                }
                AExpr::Match {
                    scrut: nscrut,
                    arms: narms,
                }
            }
            AExpr::Quant {
                kind,
                var,
                lo,
                hi,
                body,
            } => {
                let nlo = Box::new(self.alpha_rename_avoid(lo, avoid, span));
                let nhi = Box::new(self.alpha_rename_avoid(hi, avoid, span));
                if avoid.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!(
                            "alpha-renamed template-internal quantifier binder '{var}' -> '{fresh}'"
                        ),
                        span,
                        var.clone(),
                        fresh.clone(),
                    );
                    let renamed = alpha_rename_var(body, var, &fresh);
                    AExpr::Quant {
                        kind: *kind,
                        var: fresh,
                        lo: nlo,
                        hi: nhi,
                        body: Box::new(self.alpha_rename_avoid(&renamed, avoid, span)),
                    }
                } else {
                    AExpr::Quant {
                        kind: *kind,
                        var: var.clone(),
                        lo: nlo,
                        hi: nhi,
                        body: Box::new(self.alpha_rename_avoid(body, avoid, span)),
                    }
                }
            }
            AExpr::Comprehension {
                elem_expr,
                var,
                source,
                filter,
                span: cspan,
            } => {
                let nsrc = Box::new(self.alpha_rename_avoid(source, avoid, span));
                if avoid.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!(
                            "alpha-renamed template-internal comprehension binder '{var}' -> '{fresh}'"
                        ),
                        *cspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    let r_el = alpha_rename_var(elem_expr, var, &fresh);
                    let r_fl = filter.as_ref().map(|f| alpha_rename_var(f, var, &fresh));
                    AExpr::Comprehension {
                        elem_expr: Box::new(self.alpha_rename_avoid(&r_el, avoid, span)),
                        var: fresh,
                        source: nsrc,
                        filter: r_fl.map(|f| Box::new(self.alpha_rename_avoid(&f, avoid, span))),
                        span: *cspan,
                    }
                } else {
                    AExpr::Comprehension {
                        elem_expr: Box::new(self.alpha_rename_avoid(elem_expr, avoid, span)),
                        var: var.clone(),
                        source: nsrc,
                        filter: filter
                            .as_ref()
                            .map(|f| Box::new(self.alpha_rename_avoid(f, avoid, span))),
                        span: *cspan,
                    }
                }
            }
            AExpr::AggComp {
                kind,
                elem_expr,
                var,
                source,
                range_hi,
                filter,
                group_by,
                span: aspan,
            } => {
                let nsrc = Box::new(self.alpha_rename_avoid(source, avoid, span));
                let nhi = range_hi
                    .as_ref()
                    .map(|h| Box::new(self.alpha_rename_avoid(h, avoid, span)));
                if avoid.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!(
                            "alpha-renamed template-internal aggregation binder '{var}' -> '{fresh}'"
                        ),
                        *aspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    let r_el = alpha_rename_var(elem_expr, var, &fresh);
                    let r_fl = filter.as_ref().map(|f| alpha_rename_var(f, var, &fresh));
                    let r_gb = group_by.as_ref().map(|g| alpha_rename_var(g, var, &fresh));
                    AExpr::AggComp {
                        kind: *kind,
                        elem_expr: Box::new(self.alpha_rename_avoid(&r_el, avoid, span)),
                        var: fresh,
                        source: nsrc,
                        range_hi: nhi,
                        filter: r_fl.map(|f| Box::new(self.alpha_rename_avoid(&f, avoid, span))),
                        group_by: r_gb.map(|g| Box::new(self.alpha_rename_avoid(&g, avoid, span))),
                        span: *aspan,
                    }
                } else {
                    AExpr::AggComp {
                        kind: *kind,
                        elem_expr: Box::new(self.alpha_rename_avoid(elem_expr, avoid, span)),
                        var: var.clone(),
                        source: nsrc,
                        range_hi: nhi,
                        filter: filter
                            .as_ref()
                            .map(|f| Box::new(self.alpha_rename_avoid(f, avoid, span))),
                        group_by: group_by
                            .as_ref()
                            .map(|g| Box::new(self.alpha_rename_avoid(g, avoid, span))),
                        span: *aspan,
                    }
                }
            }
            AExpr::OrderBy {
                source,
                keys,
                tie,
                span: ospan,
            } => AExpr::OrderBy {
                source: Box::new(self.alpha_rename_avoid(source, avoid, span)),
                keys: keys.clone(),
                tie: tie.clone(),
                span: *ospan,
            },
            AExpr::Best {
                var,
                domain_ty,
                explicit_range,
                where_pred,
                dir,
                objectives,
                tie,
                empty,
                span: bspan,
            } => {
                let nrange = explicit_range.as_ref().map(|(lo, hi)| {
                    (
                        Box::new(self.alpha_rename_avoid(lo, avoid, span)),
                        Box::new(self.alpha_rename_avoid(hi, avoid, span)),
                    )
                });
                if avoid.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!("alpha-renamed template-internal best binder '{var}' -> '{fresh}'"),
                        *bspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    let r_wh = alpha_rename_var(where_pred, var, &fresh);
                    let r_objs: Vec<AExpr> = objectives
                        .iter()
                        .map(|o| {
                            let ro = alpha_rename_var(o, var, &fresh);
                            self.alpha_rename_avoid(&ro, avoid, span)
                        })
                        .collect();
                    AExpr::Best {
                        var: fresh,
                        domain_ty: domain_ty.clone(),
                        explicit_range: nrange,
                        where_pred: Box::new(self.alpha_rename_avoid(&r_wh, avoid, span)),
                        dir: *dir,
                        objectives: r_objs,
                        tie: *tie,
                        empty: empty.clone(),
                        span: *bspan,
                    }
                } else {
                    AExpr::Best {
                        var: var.clone(),
                        domain_ty: domain_ty.clone(),
                        explicit_range: nrange,
                        where_pred: Box::new(self.alpha_rename_avoid(where_pred, avoid, span)),
                        dir: *dir,
                        objectives: objectives
                            .iter()
                            .map(|o| self.alpha_rename_avoid(o, avoid, span))
                            .collect(),
                        tie: *tie,
                        empty: empty.clone(),
                        span: *bspan,
                    }
                }
            }
            AExpr::Distinct {
                source,
                span: dspan,
            } => AExpr::Distinct {
                source: Box::new(self.alpha_rename_avoid(source, avoid, span)),
                span: *dspan,
            },
            AExpr::GroupBy {
                var,
                source,
                key_expr,
                span: gspan,
            } => {
                let nsrc = Box::new(self.alpha_rename_avoid(source, avoid, span));
                if avoid.contains(var) {
                    let fresh = self.fresh_name(var, "hyg");
                    self.record_step(
                        "hygienic_alpha_rename",
                        format!(
                            "alpha-renamed template-internal group-by binder '{var}' -> '{fresh}'"
                        ),
                        *gspan,
                        var.clone(),
                        fresh.clone(),
                    );
                    let r_ke = alpha_rename_var(key_expr, var, &fresh);
                    AExpr::GroupBy {
                        var: fresh,
                        source: nsrc,
                        key_expr: Box::new(self.alpha_rename_avoid(&r_ke, avoid, span)),
                        span: *gspan,
                    }
                } else {
                    AExpr::GroupBy {
                        var: var.clone(),
                        source: nsrc,
                        key_expr: Box::new(self.alpha_rename_avoid(key_expr, avoid, span)),
                        span: *gspan,
                    }
                }
            }
            AExpr::BinOp { op, lhs, rhs } => AExpr::BinOp {
                op: *op,
                lhs: Box::new(self.alpha_rename_avoid(lhs, avoid, span)),
                rhs: Box::new(self.alpha_rename_avoid(rhs, avoid, span)),
            },
            AExpr::UnOp { op, arg } => AExpr::UnOp {
                op: *op,
                arg: Box::new(self.alpha_rename_avoid(arg, avoid, span)),
            },
            AExpr::If {
                cond,
                then_e,
                else_e,
            } => AExpr::If {
                cond: Box::new(self.alpha_rename_avoid(cond, avoid, span)),
                then_e: Box::new(self.alpha_rename_avoid(then_e, avoid, span)),
                else_e: Box::new(self.alpha_rename_avoid(else_e, avoid, span)),
            },
            AExpr::Call { func, args } => AExpr::Call {
                func: func.clone(),
                args: args
                    .iter()
                    .map(|a| self.alpha_rename_avoid(a, avoid, span))
                    .collect(),
            },
            AExpr::Field { base, field } => AExpr::Field {
                base: Box::new(self.alpha_rename_avoid(base, avoid, span)),
                field: field.clone(),
            },
            AExpr::Index { base, idx } => AExpr::Index {
                base: Box::new(self.alpha_rename_avoid(base, avoid, span)),
                idx: Box::new(self.alpha_rename_avoid(idx, avoid, span)),
            },
        }
    }

    fn lower_behavior(
        &mut self,
        beh: &ABehavior,
        type_env: &BTreeMap<String, AType>,
        const_env: &BTreeMap<String, u64>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        match beh {
            ABehavior::Pure(p) => self.lower_pure(p, type_env, const_env),
            ABehavior::Transition(tr) => self.lower_transition(tr, type_env, const_env),
            ABehavior::BiRel(b) => self.lower_birel(b, type_env, const_env),
            ABehavior::Compose(c) => self.lower_compose(c, const_env),
        }
    }

    fn lower_pure(
        &mut self,
        p: &APure,
        type_env: &BTreeMap<String, AType>,
        const_env: &BTreeMap<String, u64>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        let mut visible: BTreeSet<String> = const_env.keys().cloned().collect();
        let mut active_consts = const_env.clone();
        let mut cparams = Vec::with_capacity(p.params.len());
        let mut refinement_doms = Vec::new();
        let empty_states = BTreeSet::new();

        for pm in &p.params {
            let (cty, refs) = self.lower_type(
                &pm.ty,
                type_env,
                &active_consts,
                &visible,
                pm.span,
                MAX_TEMPLATE_DEPTH,
            )?;
            active_consts.remove(&pm.name);
            for r in refs {
                let mut smap = BTreeMap::new();
                smap.insert("self".into(), AExpr::Var(pm.name.clone()));
                let inst_r = self.hygienic_subst(&r, &smap, pm.span);
                let cr = self.lower_expr(
                    &inst_r,
                    &active_consts,
                    &empty_states,
                    pm.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?;
                self.obligations.accepted_domain.push(format!(
                    "param '{}' refinement: {}",
                    pm.name,
                    format_canon_expr(&cr)
                ));
                self.obligations.rejected_domain.push(format!(
                    "malformed input outside refinement on '{}': !({})",
                    pm.name,
                    format_canon_expr(&cr)
                ));
                refinement_doms.push(cr);
            }
            visible.insert(pm.name.clone());
            cparams.push(CanonV4Param {
                name: pm.name.clone(),
                ty: cty,
            });
        }
        let (ret_ty, ret_refs) = self.lower_type(
            &p.ret_ty,
            type_env,
            &active_consts,
            &visible,
            p.span,
            MAX_TEMPLATE_DEPTH,
        )?;

        let mut dom_parts = refinement_doms;
        for d in &p.doms {
            let cd = self.lower_expr(
                d,
                &active_consts,
                &empty_states,
                p.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            self.obligations
                .accepted_domain
                .push(format!("dom: {}", format_canon_expr(&cd)));
            dom_parts.push(cd);
        }
        for a in &p.assumes {
            let ca = self.lower_expr(
                a,
                &active_consts,
                &empty_states,
                p.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            let s = format_canon_expr(&ca);
            self.obligations
                .env_assumptions
                .push(format!("[ASSUMED] {s}"));
            self.record_step(
                "assumption_record",
                format!("recorded explicit environmental assumption: {s}"),
                p.span,
                format!("assume {s}"),
                format!("dom premise ({s})"),
            );
            dom_parts.push(ca);
        }
        let dom = conjoin_exprs(dom_parts);

        let mut let_consts = active_consts.clone();
        let mut lowered_lets = Vec::with_capacity(p.lets.len());
        for (lname, lval) in &p.lets {
            let lv = self.lower_expr(
                lval,
                &let_consts,
                &empty_states,
                p.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            let_consts.remove(lname);
            lowered_lets.push((lname.clone(), lv));
        }

        let accept_raw = match &p.accept {
            Some(a) => self.lower_expr(
                a,
                &let_consts,
                &empty_states,
                p.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?,
            None => CanonV4Expr::BoolLit(true),
        };
        if accept_raw != CanonV4Expr::BoolLit(true) {
            self.obligations
                .accepted_domain
                .push(format!("accept iff {}", format_canon_expr(&accept_raw)));
            self.obligations.rejected_domain.push(format!(
                "business reject when !({})",
                format_canon_expr(&accept_raw)
            ));
        }

        let mut ensure_parts = Vec::new();
        for rr in ret_refs {
            let mut smap = BTreeMap::new();
            smap.insert("self".into(), AExpr::Var("result".into()));
            let inst_r = self.hygienic_subst(&rr, &smap, p.span);
            ensure_parts.push(self.lower_expr(
                &inst_r,
                &let_consts,
                &empty_states,
                p.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?);
        }
        for e in &p.ensures {
            ensure_parts.push(self.lower_expr(
                e,
                &let_consts,
                &empty_states,
                p.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?);
        }
        let ensure_raw = conjoin_exprs(ensure_parts);

        // Wrap `let` bindings around accept & ensure
        let mut accept = accept_raw;
        let mut ensure = ensure_raw;
        for (lname, lv) in lowered_lets.into_iter().rev() {
            if expr_mentions_canon_var(&accept, &lname) {
                accept = CanonV4Expr::Let {
                    name: lname.clone(),
                    val: Box::new(lv.clone()),
                    body: Box::new(accept),
                };
            }
            ensure = CanonV4Expr::Let {
                name: lname,
                val: Box::new(lv),
                body: Box::new(ensure),
            };
        }

        let tie = p
            .tie
            .or(self.detected_tie_override)
            .unwrap_or(CanonV4TiePolicy::Unique);
        if tie == CanonV4TiePolicy::Any {
            self.obligations
                .exposed_choices
                .push("pure tie policy: any (implementation may choose among tied optima)".into());
        } else {
            self.obligations
                .exposed_choices
                .push(format!("pure tie policy: {:?} (deterministic)", tie));
        }
        self.obligations.emitted_effects.push("none (pure)".into());

        Ok(CanonV4Behavior::Pure(CanonV4Pure {
            name: p.name.clone(),
            params: cparams,
            ret_ty,
            dom,
            accept,
            ensure,
            tie,
        }))
    }

    fn lower_transition(
        &mut self,
        tr: &ATransition,
        type_env: &BTreeMap<String, AType>,
        const_env: &BTreeMap<String, u64>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        // Temporarily extend local types & views for this transition
        let saved_types = self.type_aliases.clone();
        let saved_views = self.views.clone();
        for lt in &tr.local_types {
            self.type_aliases.insert(
                lt.name.clone(),
                TypeEnvEntry {
                    params: lt.params.clone(),
                    base_ty: lt.base_ty.clone(),
                    refinement: lt.refinement.clone(),
                    span: lt.span,
                },
            );
        }
        for v in &tr.views {
            self.views.insert(v.name.clone(), v.clone());
        }

        let result = self.lower_transition_inner(tr, type_env, const_env);
        self.type_aliases = saved_types;
        self.views = saved_views;
        result
    }

    fn lower_transition_inner(
        &mut self,
        tr: &ATransition,
        type_env: &BTreeMap<String, AType>,
        const_env: &BTreeMap<String, u64>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        let mut visible: BTreeSet<String> = const_env.keys().cloned().collect();
        let mut tr_consts = const_env.clone();
        let mut state_names: BTreeSet<String> = BTreeSet::new();
        let mut cstates = Vec::new();
        let mut state_invs = Vec::new();

        for sf in &tr.states {
            let (cty, refs) = self.lower_type(
                &sf.ty,
                type_env,
                &tr_consts,
                &visible,
                sf.span,
                MAX_TEMPLATE_DEPTH,
            )?;
            let cinit = self.lower_expr(
                &sf.init,
                &tr_consts,
                &state_names,
                sf.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            tr_consts.remove(&sf.name);
            visible.insert(sf.name.clone());
            state_names.insert(sf.name.clone());
            for r in refs {
                let mut smap = BTreeMap::new();
                smap.insert("self".into(), AExpr::Var(sf.name.clone()));
                let inst_r = self.hygienic_subst(&r, &smap, sf.span);
                state_invs.push(self.lower_expr(
                    &inst_r,
                    &tr_consts,
                    &state_names,
                    sf.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?);
            }
            cstates.push(CanonV4StateField {
                durability: sf.durability,
                name: sf.name.clone(),
                ty: cty,
                init: cinit,
            });
        }

        // Expand nested mixin instantiations inside this transition (supports chained/nested templates!)
        let mut merged_handlers: Vec<CanonV4Handler> = Vec::new();
        let mut merged_invs: Vec<CanonV4Expr> = state_invs;
        let mut merged_conserves: Vec<CanonV4Expr> = Vec::new();
        let mut merged_releases: Vec<CanonV4Release> = Vec::new();

        for ninst in &tr.nested_instantiations {
            let sub_beh = self.expand_instantiation(ninst, type_env, &tr_consts, &visible)?;
            match sub_beh {
                CanonV4Behavior::Transition(sub_tr) => {
                    let pfx = format!("{}_", ninst.alias_name);
                    let mut rename_map = BTreeMap::new();
                    for sf in sub_tr.states {
                        let new_nm = format!("{pfx}{}", sf.name);
                        rename_map.insert(sf.name.clone(), new_nm.clone());
                        tr_consts.remove(&new_nm);
                        visible.insert(new_nm.clone());
                        state_names.insert(new_nm.clone());
                        cstates.push(CanonV4StateField {
                            durability: sf.durability,
                            name: new_nm,
                            ty: sf.ty,
                            init: sf.init,
                        });
                    }
                    for h in sub_tr.handlers {
                        let new_h = CanonV4Handler {
                            name: format!("{pfx}{}", h.name),
                            params: h.params,
                            ok_ty: h.ok_ty,
                            err_ty: h.err_ty,
                            dom: rename_canon_state_refs(&h.dom, &rename_map),
                            accept: rename_canon_state_refs(&h.accept, &rename_map),
                            changes: h
                                .changes
                                .iter()
                                .map(|c| rename_map.get(c).cloned().unwrap_or_else(|| c.clone()))
                                .collect(),
                            emits: h
                                .emits
                                .iter()
                                .map(|ec| CanonV4EffectCall {
                                    name: ec.name.clone(),
                                    args: ec
                                        .args
                                        .iter()
                                        .map(|a| rename_canon_state_refs(a, &rename_map))
                                        .collect(),
                                })
                                .collect(),
                            ensure: rename_canon_state_refs(&h.ensure, &rename_map),
                        };
                        merged_handlers.push(new_h);
                    }
                    for inv in sub_tr.invariants {
                        merged_invs.push(rename_canon_state_refs(&inv, &rename_map));
                    }
                    for c in sub_tr.conserves {
                        merged_conserves.push(rename_canon_state_refs(&c, &rename_map));
                    }
                    for r in sub_tr.releases {
                        merged_releases.push(CanonV4Release {
                            name: format!("{pfx}{}", r.name),
                            handler: format!("{pfx}{}", r.handler),
                            when_e: rename_canon_state_refs(&r.when_e, &rename_map),
                            reveal_e: rename_canon_state_refs(&r.reveal_e, &rename_map),
                        });
                    }
                }
                _ => {
                    return Err(AuthoringError::Semantic {
                        span: ninst.span,
                        message: format!(
                            "nested instantiation '{}' inside machine/transition must expand to a transition",
                            ninst.template_name
                        ),
                    });
                }
            }
        }

        // Transition-level assumptions become handler domain premises AND are surfaced in env_assumptions!
        let mut tr_assumes_c = Vec::new();
        for (a, sp) in &tr.assumes {
            let ca =
                self.lower_expr(a, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
            let s = format_canon_expr(&ca);
            self.obligations
                .env_assumptions
                .push(format!("[ASSUMED] {s}"));
            self.record_step(
                "assumption_record",
                format!("recorded machine assumption: {s}"),
                *sp,
                format!("assume {s}"),
                format!("handler dom premise ({s})"),
            );
            tr_assumes_c.push(ca);
        }

        // Monotonicity clauses (`nondecreasing(e)` -> next(e) >= old(e); `nonincreasing(e)` -> next(e) <= old(e))
        // Lower FIRST (expanding views, comprehensions, if/let/match cleanly), THEN shift state
        // references on the lowered `CanonV4Expr`, and fail closed if zero state vars are referenced!
        let mut mono_clauses = Vec::new();
        for (nd, sp) in &tr.nondecreasings {
            self.has_monotonicity = true;
            let base_e =
                self.lower_expr(nd, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
            let next_e = shift_canon_state_refs(&base_e, &state_names, true);
            let old_e = shift_canon_state_refs(&base_e, &state_names, false);
            if next_e == old_e {
                return Err(AuthoringError::Semantic {
                    span: *sp,
                    message: "`nondecreasing(...)` clause references zero state variables (vacuous reflexive tautology rejected)".into(),
                });
            }
            let cl = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Ge,
                lhs: Box::new(next_e),
                rhs: Box::new(old_e),
            };
            self.record_step(
                "monotonicity_expand",
                "expanded `nondecreasing(...)` into relational transition constraint",
                *sp,
                "nondecreasing(...)",
                format_canon_expr(&cl),
            );
            mono_clauses.push(cl);
        }
        for (ni, sp) in &tr.nonincreasings {
            self.has_monotonicity = true;
            let base_e =
                self.lower_expr(ni, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
            let next_e = shift_canon_state_refs(&base_e, &state_names, true);
            let old_e = shift_canon_state_refs(&base_e, &state_names, false);
            if next_e == old_e {
                return Err(AuthoringError::Semantic {
                    span: *sp,
                    message: "`nonincreasing(...)` clause references zero state variables (vacuous reflexive tautology rejected)".into(),
                });
            }
            let cl = CanonV4Expr::BinOp {
                op: CanonV4BinOp::Le,
                lhs: Box::new(next_e),
                rhs: Box::new(old_e),
            };
            self.record_step(
                "monotonicity_expand",
                "expanded `nonincreasing(...)` into relational transition constraint",
                *sp,
                "nonincreasing(...)",
                format_canon_expr(&cl),
            );
            mono_clauses.push(cl);
        }

        // Handlers
        for h in &tr.handlers {
            let mut h_visible = visible.clone();
            let mut h_consts = tr_consts.clone();
            let mut cparams = Vec::with_capacity(h.params.len());
            let mut dom_parts = tr_assumes_c.clone();

            for pm in &h.params {
                let (cty, refs) = self.lower_type(
                    &pm.ty,
                    type_env,
                    &h_consts,
                    &h_visible,
                    pm.span,
                    MAX_TEMPLATE_DEPTH,
                )?;
                h_consts.remove(&pm.name);
                for r in refs {
                    let mut smap = BTreeMap::new();
                    smap.insert("self".into(), AExpr::Var(pm.name.clone()));
                    let inst_r = self.hygienic_subst(&r, &smap, pm.span);
                    let cr = self.lower_expr(
                        &inst_r,
                        &h_consts,
                        &state_names,
                        pm.span,
                        MAX_AUTHORING_PARSE_DEPTH,
                    )?;
                    self.obligations.accepted_domain.push(format!(
                        "{}.{}: {}",
                        h.name,
                        pm.name,
                        format_canon_expr(&cr)
                    ));
                    self.obligations.rejected_domain.push(format!(
                        "{}.{}: malformed input if !({})",
                        h.name,
                        pm.name,
                        format_canon_expr(&cr)
                    ));
                    dom_parts.push(cr);
                }
                h_visible.insert(pm.name.clone());
                cparams.push(CanonV4Param {
                    name: pm.name.clone(),
                    ty: cty,
                });
            }

            let (ok_ty, ok_refs) = self.lower_type(
                &h.ok_ty,
                type_env,
                &h_consts,
                &h_visible,
                h.span,
                MAX_TEMPLATE_DEPTH,
            )?;
            let (err_ty, err_refs) = self.lower_type(
                &h.err_ty,
                type_env,
                &h_consts,
                &h_visible,
                h.span,
                MAX_TEMPLATE_DEPTH,
            )?;
            if !err_refs.is_empty() {
                return Err(AuthoringError::Semantic {
                    span: h.span,
                    message: format!(
                        "refined error type on handler '{}' cannot be lifted to Canonical v4 without erasure",
                        h.name
                    ),
                });
            }

            for d in &h.doms {
                let cd = self.lower_expr(
                    d,
                    &h_consts,
                    &state_names,
                    h.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?;
                self.obligations.accepted_domain.push(format!(
                    "{}.dom: {}",
                    h.name,
                    format_canon_expr(&cd)
                ));
                dom_parts.push(cd);
            }
            for a in &h.assumes {
                let ca = self.lower_expr(
                    a,
                    &h_consts,
                    &state_names,
                    h.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?;
                let s = format_canon_expr(&ca);
                self.obligations
                    .env_assumptions
                    .push(format!("[ASSUMED] {}: {s}", h.name));
                self.record_step(
                    "assumption_record",
                    format!("recorded handler '{}' assumption: {s}", h.name),
                    h.span,
                    format!("assume {s}"),
                    format!("dom premise ({s})"),
                );
                dom_parts.push(ca);
            }
            let dom = conjoin_exprs(dom_parts);

            let mut h_let_consts = h_consts.clone();
            let mut h_lowered_lets = Vec::with_capacity(h.lets.len());
            for (lname, lval) in &h.lets {
                let lv = self.lower_expr(
                    lval,
                    &h_let_consts,
                    &state_names,
                    h.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?;
                h_let_consts.remove(lname);
                h_lowered_lets.push((lname.clone(), lv));
            }

            let accept_raw = match &h.accept {
                Some(a) => self.lower_expr(
                    a,
                    &h_let_consts,
                    &state_names,
                    h.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?,
                None => CanonV4Expr::BoolLit(true),
            };
            self.obligations.accepted_domain.push(format!(
                "{}.accept iff {}",
                h.name,
                format_canon_expr(&accept_raw)
            ));
            if accept_raw != CanonV4Expr::BoolLit(true) {
                self.obligations.rejected_domain.push(format!(
                    "{}: rejects with {} when !({})",
                    h.name,
                    format_canon_type(&err_ty),
                    format_canon_expr(&accept_raw)
                ));
            }

            // Closed frame validation!
            let changes = h.changes.clone().unwrap_or_default();
            let mut seen_ch = BTreeSet::new();
            for ch in &changes {
                if !state_names.contains(ch) {
                    return Err(AuthoringError::ScopeError {
                        span: h.span,
                        message: format!(
                            "handler '{}' lists unknown state field '{ch}' in `changes only`",
                            h.name
                        ),
                    });
                }
                if !seen_ch.insert(ch.clone()) {
                    return Err(AuthoringError::Semantic {
                        span: h.span,
                        message: format!(
                            "handler '{}' lists duplicate state field '{ch}' in `changes only`",
                            h.name
                        ),
                    });
                }
            }
            let unchanged: Vec<String> = state_names
                .iter()
                .filter(|s| !seen_ch.contains(*s))
                .cloned()
                .collect();
            self.record_step(
                "frame_close",
                format!(
                    "closed frame on handler '{}': mutable=[{}], frozen=[{}]",
                    h.name,
                    changes.join(", "),
                    unchanged.join(", ")
                ),
                h.span,
                format!("changes only {}", changes.join(", ")),
                format!("closed frame ({} frozen field(s))", unchanged.len()),
            );

            // Effects
            let mut cemits = Vec::with_capacity(h.emits.len());
            for ec in &h.emits {
                let mut cargs = Vec::with_capacity(ec.args.len());
                for a in &ec.args {
                    cargs.push(self.lower_expr(
                        a,
                        &h_let_consts,
                        &state_names,
                        h.span,
                        MAX_AUTHORING_PARSE_DEPTH,
                    )?);
                }
                self.obligations.emitted_effects.push(format!(
                    "{}: {}({} arg(s))",
                    h.name,
                    ec.name,
                    cargs.len()
                ));
                cemits.push(CanonV4EffectCall {
                    name: ec.name.clone(),
                    args: cargs,
                });
            }

            let mut ensure_parts = Vec::new();
            for rr in ok_refs {
                let mut smap = BTreeMap::new();
                smap.insert("self".into(), AExpr::Var("result".into()));
                let inst_r = self.hygienic_subst(&rr, &smap, h.span);
                ensure_parts.push(self.lower_expr(
                    &inst_r,
                    &h_let_consts,
                    &state_names,
                    h.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?);
            }
            for e in &h.ensures {
                ensure_parts.push(self.lower_expr(
                    e,
                    &h_let_consts,
                    &state_names,
                    h.span,
                    MAX_AUTHORING_PARSE_DEPTH,
                )?);
            }
            // Only attach monotonicity constraints whose referenced state fields are in `changes`
            // (unchanged fields trivially satisfy next == old under closed frames, and attaching
            // all monotonic constraints is always sound and explicit!).
            for mc in &mono_clauses {
                ensure_parts.push(mc.clone());
            }
            let ensure_raw = conjoin_exprs(ensure_parts);

            let mut accept = accept_raw;
            let mut ensure = ensure_raw;
            for (lname, lv) in h_lowered_lets.into_iter().rev() {
                if expr_mentions_canon_var(&accept, &lname) {
                    accept = CanonV4Expr::Let {
                        name: lname.clone(),
                        val: Box::new(lv.clone()),
                        body: Box::new(accept),
                    };
                }
                ensure = CanonV4Expr::Let {
                    name: lname,
                    val: Box::new(lv),
                    body: Box::new(ensure),
                };
            }

            merged_handlers.push(CanonV4Handler {
                name: h.name.clone(),
                params: cparams,
                ok_ty,
                err_ty,
                dom,
                accept,
                changes,
                emits: cemits,
                ensure,
            });
        }

        // Invariants, preserves, uniques
        for inv in &tr.invariants {
            merged_invs.push(self.lower_expr(
                inv,
                &tr_consts,
                &state_names,
                tr.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?);
        }
        for (pr, sp) in &tr.preserves {
            let cp =
                self.lower_expr(pr, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
            self.record_step(
                "monotonicity_expand",
                "expanded `preserves(...)` into transition invariant",
                *sp,
                "preserves(...)",
                format_canon_expr(&cp),
            );
            merged_invs.push(cp);
        }
        for (uq, sp) in &tr.uniques {
            let cu =
                self.lower_expr(uq, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
            let i_u = self.fresh_name("i", "uniq");
            let j_u = self.fresh_name("j", "uniq");
            let len_u = CanonV4Expr::Call {
                func: "len".into(),
                args: vec![cu.clone()],
            };
            let uniq_inv = CanonV4Expr::Quant {
                kind: CanonV4QuantKind::Forall,
                var: i_u.clone(),
                lo: Box::new(CanonV4Expr::U64Lit(0)),
                hi: Box::new(len_u.clone()),
                body: Box::new(CanonV4Expr::Quant {
                    kind: CanonV4QuantKind::Forall,
                    var: j_u.clone(),
                    lo: Box::new(CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Add,
                        lhs: Box::new(CanonV4Expr::Var(i_u.clone())),
                        rhs: Box::new(CanonV4Expr::U64Lit(1)),
                    }),
                    hi: Box::new(len_u),
                    body: Box::new(CanonV4Expr::BinOp {
                        op: CanonV4BinOp::Ne,
                        lhs: Box::new(CanonV4Expr::Index {
                            base: Box::new(cu.clone()),
                            idx: Box::new(CanonV4Expr::Var(i_u)),
                        }),
                        rhs: Box::new(CanonV4Expr::Index {
                            base: Box::new(cu),
                            idx: Box::new(CanonV4Expr::Var(j_u)),
                        }),
                    }),
                }),
            };
            self.record_step(
                "conservation_expand",
                "expanded `unique(...)` into pairwise distinctness invariant",
                *sp,
                "unique(...)",
                format_canon_expr(&uniq_inv),
            );
            merged_invs.push(uniq_inv);
        }

        // Conservation laws: ALWAYS relational `next_expr == old_expr` (NEVER reflexive tautology!)
        // Lower FIRST (expanding views, if/let/match, comprehensions), THEN shift state references
        // on the lowered `CanonV4Expr`, and fail closed if zero state variables are referenced!
        for (c, sp) in &tr.conserves {
            self.has_conservation = true;
            let c_expr = if matches!(
                c,
                AExpr::BinOp {
                    op: CanonV4BinOp::Eq,
                    ..
                }
            ) {
                let lowered =
                    self.lower_expr(c, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
                if let CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    ref lhs,
                    ref rhs,
                } = lowered
                    && lhs == rhs
                {
                    return Err(AuthoringError::Semantic {
                        span: *sp,
                        message: "`conserve` clause is a vacuous reflexive tautology (lhs == rhs)"
                            .into(),
                    });
                }
                lowered
            } else {
                let base_e =
                    self.lower_expr(c, &tr_consts, &state_names, *sp, MAX_AUTHORING_PARSE_DEPTH)?;
                let next_side = shift_canon_state_refs(&base_e, &state_names, true);
                let old_side = shift_canon_state_refs(&base_e, &state_names, false);
                if next_side == old_side {
                    return Err(AuthoringError::Semantic {
                        span: *sp,
                        message: "`conserve` clause references zero state variables (vacuous reflexive tautology rejected)".into(),
                    });
                }
                CanonV4Expr::BinOp {
                    op: CanonV4BinOp::Eq,
                    lhs: Box::new(next_side),
                    rhs: Box::new(old_side),
                }
            };
            self.record_step(
                "conservation_expand",
                "expanded relational conservation law `next(expr) == old(expr)`",
                *sp,
                "conserve ...",
                format_canon_expr(&c_expr),
            );
            merged_conserves.push(c_expr);
        }

        // Release projections
        for r in &tr.releases {
            self.has_release = true;
            let cw = self.lower_expr(
                &r.when_e,
                &tr_consts,
                &state_names,
                r.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            let cr = self.lower_expr(
                &r.reveal_e,
                &tr_consts,
                &state_names,
                r.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            self.record_step(
                "release_lower",
                format!(
                    "lowered named release projection '{}' on '{}'",
                    r.name, r.handler
                ),
                r.span,
                format!("release {} on {}", r.name, r.handler),
                format!("reveal {}", format_canon_expr(&cr)),
            );
            merged_releases.push(CanonV4Release {
                name: r.name.clone(),
                handler: r.handler.clone(),
                when_e: cw,
                reveal_e: cr,
            });
        }

        if self.obligations.emitted_effects.is_empty() {
            self.obligations.emitted_effects.push("none".into());
        }

        // Ensure uniqueness of states and handlers after merging
        if has_dup_str(cstates.iter().map(|s| s.name.as_str())) {
            return Err(AuthoringError::Semantic {
                span: tr.span,
                message: format!("duplicate state field name in transition '{}'", tr.name),
            });
        }
        if has_dup_str(merged_handlers.iter().map(|h| h.name.as_str())) {
            return Err(AuthoringError::Semantic {
                span: tr.span,
                message: format!("duplicate handler name in transition '{}'", tr.name),
            });
        }

        Ok(CanonV4Behavior::Transition(CanonV4Transition {
            name: tr.name.clone(),
            states: cstates,
            handlers: merged_handlers,
            invariants: merged_invs,
            conserves: merged_conserves,
            releases: merged_releases,
        }))
    }

    fn lower_birel(
        &mut self,
        b: &ABiRel,
        type_env: &BTreeMap<String, AType>,
        const_env: &BTreeMap<String, u64>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        let visible: BTreeSet<String> = const_env.keys().cloned().collect();
        let empty = BTreeSet::new();
        let (a_ty, a_refs) = self.lower_type(
            &b.a_ty,
            type_env,
            const_env,
            &visible,
            b.span,
            MAX_TEMPLATE_DEPTH,
        )?;
        let (b_ty, b_refs) = self.lower_type(
            &b.b_ty,
            type_env,
            const_env,
            &visible,
            b.span,
            MAX_TEMPLATE_DEPTH,
        )?;
        let mut dom_fwd_parts = Vec::new();
        for r in a_refs {
            let mut smap = BTreeMap::new();
            smap.insert("self".into(), AExpr::Var(b.a_name.clone()));
            let inst_r = self.hygienic_subst(&r, &smap, b.span);
            let cr = self.lower_expr(
                &inst_r,
                const_env,
                &empty,
                b.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            self.obligations.accepted_domain.push(format!(
                "birel '{}' refinement: {}",
                b.a_name,
                format_canon_expr(&cr)
            ));
            self.obligations.rejected_domain.push(format!(
                "malformed input outside refinement on '{}': !({})",
                b.a_name,
                format_canon_expr(&cr)
            ));
            dom_fwd_parts.push(cr);
        }
        dom_fwd_parts.push(self.lower_expr(
            &b.dom_fwd,
            const_env,
            &empty,
            b.span,
            MAX_AUTHORING_PARSE_DEPTH,
        )?);
        let dom_fwd = conjoin_exprs(dom_fwd_parts);

        let mut dom_inv_parts = Vec::new();
        for r in b_refs {
            let mut smap = BTreeMap::new();
            smap.insert("self".into(), AExpr::Var(b.b_name.clone()));
            let inst_r = self.hygienic_subst(&r, &smap, b.span);
            let cr = self.lower_expr(
                &inst_r,
                const_env,
                &empty,
                b.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?;
            self.obligations.accepted_domain.push(format!(
                "birel '{}' refinement: {}",
                b.b_name,
                format_canon_expr(&cr)
            ));
            self.obligations.rejected_domain.push(format!(
                "malformed input outside refinement on '{}': !({})",
                b.b_name,
                format_canon_expr(&cr)
            ));
            dom_inv_parts.push(cr);
        }
        dom_inv_parts.push(self.lower_expr(
            &b.dom_inv,
            const_env,
            &empty,
            b.span,
            MAX_AUTHORING_PARSE_DEPTH,
        )?);
        let dom_inv = conjoin_exprs(dom_inv_parts);
        let canon_a = self.lower_expr(
            &b.canon_a,
            const_env,
            &empty,
            b.span,
            MAX_AUTHORING_PARSE_DEPTH,
        )?;
        let canon_b = self.lower_expr(
            &b.canon_b,
            const_env,
            &empty,
            b.span,
            MAX_AUTHORING_PARSE_DEPTH,
        )?;
        let rel = self.lower_expr(&b.rel, const_env, &empty, b.span, MAX_AUTHORING_PARSE_DEPTH)?;
        self.obligations
            .accepted_domain
            .push(format!("dom_fwd: {}", format_canon_expr(&dom_fwd)));
        self.obligations
            .accepted_domain
            .push(format!("dom_inv: {}", format_canon_expr(&dom_inv)));
        self.obligations.emitted_effects.push("none (birel)".into());
        Ok(CanonV4Behavior::BiRel(CanonV4BiRel {
            name: b.name.clone(),
            a_name: b.a_name.clone(),
            a_ty,
            b_name: b.b_name.clone(),
            b_ty,
            dom_fwd,
            dom_inv,
            canon_a,
            canon_b,
            rel,
        }))
    }

    fn lower_compose(
        &mut self,
        c: &ACompose,
        const_env: &BTreeMap<String, u64>,
    ) -> Result<CanonV4Behavior, AuthoringError> {
        let empty = BTreeSet::new();
        let mut invs = Vec::with_capacity(c.invariants.len());
        for inv in &c.invariants {
            invs.push(self.lower_expr(
                inv,
                const_env,
                &empty,
                c.span,
                MAX_AUTHORING_PARSE_DEPTH,
            )?);
        }
        Ok(CanonV4Behavior::Compose(CanonV4Compose {
            name: c.name.clone(),
            children: c.children.clone(),
            routes: c.routes.clone(),
            invariants: invs,
        }))
    }

    fn finalize_required_proofs(
        &mut self,
        beh: &CanonV4Behavior,
        has_deploy: bool,
        is_authored: bool,
    ) {
        let rp = &mut self.obligations.required_proofs;
        rp.push("TotalityOnDomain".into());
        rp.push("TwoSidedAcceptance".into());
        rp.push("NonVacuous".into());
        match beh {
            CanonV4Behavior::Pure(_) => {
                rp.push("PureRelationalCorrectness".into());
            }
            CanonV4Behavior::Transition(_) => {
                rp.push("ClosedFramePreservation".into());
                rp.push("InvariantInductiveness".into());
            }
            CanonV4Behavior::BiRel(_) => {
                rp.push("BiRelForwardAndInverseRoundtrip".into());
            }
            CanonV4Behavior::Compose(_) => {
                rp.push("ComposeBoundedRoutingAndRollback".into());
            }
        }
        if self.has_comprehension {
            rp.push("StableOrderComprehension".into());
        }
        if self.has_ordered_view {
            rp.push("OrderedViewTotalOrderAndTie".into());
        }
        if self.has_best {
            rp.push("OptimalityAndTiePolicy".into());
        }
        if self.has_approximation {
            rp.push("ApproximationBound".into());
        }
        if self.has_conservation {
            rp.push("ExactConservation".into());
        }
        if self.has_monotonicity {
            rp.push("MonotonicityPreservation".into());
        }
        if self.has_release {
            rp.push("ReleaseDeclassifyingNonInterference".into());
        }
        if has_deploy {
            rp.push("WithinBudgetV4Rv64".into());
        }
        if is_authored {
            rp.push("PX15ElaborationWitnessCheck (pending PX-15)".into());
        }
    }
}

// ============================================================================
// AST Helpers (Free Vars, Alpha Renaming, State Shifting)
// ============================================================================

fn has_dup_str<'a>(names: impl IntoIterator<Item = &'a str>) -> bool {
    let mut set = BTreeSet::new();
    for n in names {
        if !set.insert(n) {
            return true;
        }
    }
    false
}

fn conjoin_aexprs(mut exprs: Vec<AExpr>) -> AExpr {
    if exprs.is_empty() {
        return AExpr::BoolLit(true);
    }
    let first = exprs.remove(0);
    exprs.into_iter().fold(first, |acc, next| {
        if acc == AExpr::BoolLit(true) {
            next
        } else if next == AExpr::BoolLit(true) {
            acc
        } else {
            AExpr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(acc),
                rhs: Box::new(next),
            }
        }
    })
}

fn scope_lets_around_clauses(
    lets: &mut Vec<(String, AExpr)>,
    accept: &mut Option<AExpr>,
    ensures: &mut Vec<AExpr>,
) {
    if lets.is_empty() {
        return;
    }
    let mut ensure_body = if ensures.is_empty() {
        AExpr::BoolLit(true)
    } else {
        conjoin_aexprs(std::mem::take(ensures))
    };
    for (lname, lval) in lets.iter().rev() {
        if let Some(acc) = accept.take() {
            let mut fvs = BTreeSet::new();
            collect_free_vars(&acc, &BTreeSet::new(), &mut fvs);
            if fvs.contains(lname) {
                *accept = Some(AExpr::Let {
                    name: lname.clone(),
                    val: Box::new(lval.clone()),
                    body: Box::new(acc),
                });
            } else {
                *accept = Some(acc);
            }
        }
        ensure_body = AExpr::Let {
            name: lname.clone(),
            val: Box::new(lval.clone()),
            body: Box::new(ensure_body),
        };
    }
    ensures.push(ensure_body);
    lets.clear();
}

fn conjoin_exprs(mut exprs: Vec<CanonV4Expr>) -> CanonV4Expr {
    if exprs.is_empty() {
        return CanonV4Expr::BoolLit(true);
    }
    let first = exprs.remove(0);
    exprs.into_iter().fold(first, |acc, next| {
        if acc == CanonV4Expr::BoolLit(true) {
            next
        } else if next == CanonV4Expr::BoolLit(true) {
            acc
        } else {
            CanonV4Expr::BinOp {
                op: CanonV4BinOp::And,
                lhs: Box::new(acc),
                rhs: Box::new(next),
            }
        }
    })
}

fn expr_mentions_var(e: &AExpr, target: &str) -> bool {
    match e {
        AExpr::Var(v) => v == target,
        AExpr::Field { base, .. } => expr_mentions_var(base, target),
        AExpr::Index { base, idx } => {
            expr_mentions_var(base, target) || expr_mentions_var(idx, target)
        }
        AExpr::Call { args, .. } => args.iter().any(|a| expr_mentions_var(a, target)),
        AExpr::UnOp { arg, .. } => expr_mentions_var(arg, target),
        AExpr::BinOp { lhs, rhs, .. } => {
            expr_mentions_var(lhs, target) || expr_mentions_var(rhs, target)
        }
        AExpr::Let { name, val, body } => {
            expr_mentions_var(val, target) || (name != target && expr_mentions_var(body, target))
        }
        AExpr::If {
            cond,
            then_e,
            else_e,
        } => {
            expr_mentions_var(cond, target)
                || expr_mentions_var(then_e, target)
                || expr_mentions_var(else_e, target)
        }
        _ => false,
    }
}

fn expr_mentions_canon_var(e: &CanonV4Expr, target: &str) -> bool {
    match e {
        CanonV4Expr::Var(v) => v == target,
        CanonV4Expr::Field { base, .. } => expr_mentions_canon_var(base, target),
        CanonV4Expr::Index { base, idx } => {
            expr_mentions_canon_var(base, target) || expr_mentions_canon_var(idx, target)
        }
        CanonV4Expr::Call { args, .. } => args.iter().any(|a| expr_mentions_canon_var(a, target)),
        CanonV4Expr::UnOp { arg, .. } => expr_mentions_canon_var(arg, target),
        CanonV4Expr::BinOp { lhs, rhs, .. } => {
            expr_mentions_canon_var(lhs, target) || expr_mentions_canon_var(rhs, target)
        }
        CanonV4Expr::Let { name, val, body } => {
            expr_mentions_canon_var(val, target)
                || (name != target && expr_mentions_canon_var(body, target))
        }
        CanonV4Expr::If {
            cond,
            then_e,
            else_e,
        } => {
            expr_mentions_canon_var(cond, target)
                || expr_mentions_canon_var(then_e, target)
                || expr_mentions_canon_var(else_e, target)
        }
        CanonV4Expr::Match { scrut, arms } => {
            expr_mentions_canon_var(scrut, target)
                || arms.iter().any(|(_, binds, body)| {
                    !binds.iter().any(|b| b == target) && expr_mentions_canon_var(body, target)
                })
        }
        CanonV4Expr::Quant {
            var, lo, hi, body, ..
        } => {
            expr_mentions_canon_var(lo, target)
                || expr_mentions_canon_var(hi, target)
                || (var != target && expr_mentions_canon_var(body, target))
        }
        _ => false,
    }
}

fn collect_free_vars(e: &AExpr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match e {
        AExpr::Var(nm) => {
            if !bound.contains(nm) {
                out.insert(nm.clone());
            }
        }
        AExpr::Field { base, .. } => collect_free_vars(base, bound, out),
        AExpr::Index { base, idx } => {
            collect_free_vars(base, bound, out);
            collect_free_vars(idx, bound, out);
        }
        AExpr::Call { args, .. } => {
            for a in args {
                collect_free_vars(a, bound, out);
            }
        }
        AExpr::UnOp { arg, .. } => collect_free_vars(arg, bound, out),
        AExpr::BinOp { lhs, rhs, .. } => {
            collect_free_vars(lhs, bound, out);
            collect_free_vars(rhs, bound, out);
        }
        AExpr::Let { name, val, body } => {
            collect_free_vars(val, bound, out);
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            collect_free_vars(body, &b2, out);
        }
        AExpr::If {
            cond,
            then_e,
            else_e,
        } => {
            collect_free_vars(cond, bound, out);
            collect_free_vars(then_e, bound, out);
            collect_free_vars(else_e, bound, out);
        }
        AExpr::Match { scrut, arms } => {
            collect_free_vars(scrut, bound, out);
            for (_, binds, body) in arms {
                let mut b2 = bound.clone();
                for b in binds {
                    b2.insert(b.clone());
                }
                collect_free_vars(body, &b2, out);
            }
        }
        AExpr::Quant {
            var, lo, hi, body, ..
        } => {
            collect_free_vars(lo, bound, out);
            collect_free_vars(hi, bound, out);
            let mut b2 = bound.clone();
            b2.insert(var.clone());
            collect_free_vars(body, &b2, out);
        }
        AExpr::Comprehension {
            elem_expr,
            var,
            source,
            filter,
            ..
        } => {
            collect_free_vars(source, bound, out);
            let mut b2 = bound.clone();
            b2.insert(var.clone());
            collect_free_vars(elem_expr, &b2, out);
            if let Some(f) = filter {
                collect_free_vars(f, &b2, out);
            }
        }
        AExpr::AggComp {
            elem_expr,
            var,
            source,
            range_hi,
            filter,
            group_by,
            ..
        } => {
            collect_free_vars(source, bound, out);
            if let Some(h) = range_hi {
                collect_free_vars(h, bound, out);
            }
            let mut b2 = bound.clone();
            b2.insert(var.clone());
            collect_free_vars(elem_expr, &b2, out);
            if let Some(f) = filter {
                collect_free_vars(f, &b2, out);
            }
            if let Some(g) = group_by {
                collect_free_vars(g, &b2, out);
            }
        }
        AExpr::OrderBy { source, .. } | AExpr::Distinct { source, .. } => {
            collect_free_vars(source, bound, out);
        }
        AExpr::Best {
            var,
            explicit_range,
            where_pred,
            objectives,
            ..
        } => {
            if let Some((lo, hi)) = explicit_range {
                collect_free_vars(lo, bound, out);
                collect_free_vars(hi, bound, out);
            }
            let mut b2 = bound.clone();
            b2.insert(var.clone());
            collect_free_vars(where_pred, &b2, out);
            for o in objectives {
                collect_free_vars(o, &b2, out);
            }
        }
        AExpr::GroupBy {
            var,
            source,
            key_expr,
            ..
        } => {
            collect_free_vars(source, bound, out);
            let mut b2 = bound.clone();
            b2.insert(var.clone());
            collect_free_vars(key_expr, &b2, out);
        }
        AExpr::UnitLit
        | AExpr::BoolLit(_)
        | AExpr::U64Lit(_)
        | AExpr::I64Lit(_)
        | AExpr::RatLit { .. }
        | AExpr::StrLit(_)
        | AExpr::Old(_)
        | AExpr::Next(_)
        | AExpr::Prime(_) => {}
    }
}

fn collect_expr_binders(e: &AExpr, out: &mut BTreeSet<String>) {
    match e {
        AExpr::UnitLit
        | AExpr::BoolLit(_)
        | AExpr::U64Lit(_)
        | AExpr::I64Lit(_)
        | AExpr::RatLit { .. }
        | AExpr::StrLit(_)
        | AExpr::Var(_)
        | AExpr::Old(_)
        | AExpr::Next(_)
        | AExpr::Prime(_) => {}
        AExpr::Field { base, .. } => collect_expr_binders(base, out),
        AExpr::Index { base, idx } => {
            collect_expr_binders(base, out);
            collect_expr_binders(idx, out);
        }
        AExpr::Call { args, .. } => {
            for a in args {
                collect_expr_binders(a, out);
            }
        }
        AExpr::UnOp { arg, .. } => collect_expr_binders(arg, out),
        AExpr::BinOp { lhs, rhs, .. } => {
            collect_expr_binders(lhs, out);
            collect_expr_binders(rhs, out);
        }
        AExpr::Let { name, val, body } => {
            out.insert(name.clone());
            collect_expr_binders(val, out);
            collect_expr_binders(body, out);
        }
        AExpr::If {
            cond,
            then_e,
            else_e,
        } => {
            collect_expr_binders(cond, out);
            collect_expr_binders(then_e, out);
            collect_expr_binders(else_e, out);
        }
        AExpr::Match { scrut, arms } => {
            collect_expr_binders(scrut, out);
            for (_, binds, body) in arms {
                for b in binds {
                    out.insert(b.clone());
                }
                collect_expr_binders(body, out);
            }
        }
        AExpr::Quant {
            var, lo, hi, body, ..
        } => {
            out.insert(var.clone());
            collect_expr_binders(lo, out);
            collect_expr_binders(hi, out);
            collect_expr_binders(body, out);
        }
        AExpr::Comprehension {
            var,
            elem_expr,
            source,
            filter,
            ..
        } => {
            out.insert(var.clone());
            collect_expr_binders(elem_expr, out);
            collect_expr_binders(source, out);
            if let Some(f) = filter {
                collect_expr_binders(f, out);
            }
        }
        AExpr::AggComp {
            var,
            elem_expr,
            source,
            range_hi,
            filter,
            group_by,
            ..
        } => {
            out.insert(var.clone());
            collect_expr_binders(elem_expr, out);
            collect_expr_binders(source, out);
            if let Some(h) = range_hi {
                collect_expr_binders(h, out);
            }
            if let Some(f) = filter {
                collect_expr_binders(f, out);
            }
            if let Some(g) = group_by {
                collect_expr_binders(g, out);
            }
        }
        AExpr::OrderBy { source, .. } | AExpr::Distinct { source, .. } => {
            collect_expr_binders(source, out);
        }
        AExpr::Best {
            var,
            explicit_range,
            where_pred,
            objectives,
            ..
        } => {
            out.insert(var.clone());
            if let Some((lo, hi)) = explicit_range {
                collect_expr_binders(lo, out);
                collect_expr_binders(hi, out);
            }
            collect_expr_binders(where_pred, out);
            for o in objectives {
                collect_expr_binders(o, out);
            }
        }
        AExpr::GroupBy {
            var,
            source,
            key_expr,
            ..
        } => {
            out.insert(var.clone());
            collect_expr_binders(source, out);
            collect_expr_binders(key_expr, out);
        }
    }
}

fn collect_behavior_internal_binders(beh: &ABehavior, out: &mut BTreeSet<String>) {
    match beh {
        ABehavior::Pure(p) => {
            for (nm, e) in &p.lets {
                out.insert(nm.clone());
                collect_expr_binders(e, out);
            }
            for e in p
                .doms
                .iter()
                .chain(p.ensures.iter())
                .chain(p.assumes.iter())
                .chain(p.accept.iter())
            {
                collect_expr_binders(e, out);
            }
        }
        ABehavior::Transition(tr) => {
            for sf in &tr.states {
                collect_expr_binders(&sf.init, out);
            }
            for v in &tr.views {
                for pm in &v.params {
                    out.insert(pm.name.clone());
                }
                collect_expr_binders(&v.body, out);
            }
            for h in &tr.handlers {
                for (nm, e) in &h.lets {
                    out.insert(nm.clone());
                    collect_expr_binders(e, out);
                }
                for e in h
                    .doms
                    .iter()
                    .chain(h.ensures.iter())
                    .chain(h.assumes.iter())
                    .chain(h.accept.iter())
                {
                    collect_expr_binders(e, out);
                }
                for ec in &h.emits {
                    for a in &ec.args {
                        collect_expr_binders(a, out);
                    }
                }
            }
            for inv in &tr.invariants {
                collect_expr_binders(inv, out);
            }
            for (e, _) in tr
                .conserves
                .iter()
                .chain(tr.uniques.iter())
                .chain(tr.preserves.iter())
                .chain(tr.nondecreasings.iter())
                .chain(tr.nonincreasings.iter())
                .chain(tr.assumes.iter())
            {
                collect_expr_binders(e, out);
            }
            for r in &tr.releases {
                collect_expr_binders(&r.when_e, out);
                collect_expr_binders(&r.reveal_e, out);
            }
        }
        ABehavior::BiRel(b) => {
            collect_expr_binders(&b.dom_fwd, out);
            collect_expr_binders(&b.dom_inv, out);
            collect_expr_binders(&b.canon_a, out);
            collect_expr_binders(&b.canon_b, out);
            collect_expr_binders(&b.rel, out);
        }
        ABehavior::Compose(c) => {
            for inv in &c.invariants {
                collect_expr_binders(inv, out);
            }
        }
    }
}

fn collect_behavior_public_names(beh: &ABehavior, out: &mut BTreeSet<String>) {
    match beh {
        ABehavior::Pure(p) => {
            for pm in &p.params {
                out.insert(pm.name.clone());
            }
        }
        ABehavior::Transition(tr) => {
            for sf in &tr.states {
                out.insert(sf.name.clone());
            }
            for h in &tr.handlers {
                for pm in &h.params {
                    out.insert(pm.name.clone());
                }
            }
        }
        ABehavior::BiRel(b) => {
            out.insert(b.a_name.clone());
            out.insert(b.b_name.clone());
        }
        ABehavior::Compose(c) => {
            for ch in &c.children {
                out.insert(ch.alias.clone());
            }
        }
    }
}

fn collect_type_refinement_fvs(
    ty: &AType,
    aliases: &BTreeMap<String, TypeEnvEntry>,
    out: &mut BTreeSet<String>,
) {
    match ty {
        AType::Named { name, .. } => {
            if let Some(al) = aliases.get(name)
                && let Some(ref pred) = al.refinement
            {
                let mut fvs = BTreeSet::new();
                collect_free_vars(pred, &BTreeSet::new(), &mut fvs);
                fvs.remove("self");
                out.extend(fvs);
            }
        }
        AType::Seq { elem, .. } | AType::Set { elem, .. } => {
            collect_type_refinement_fvs(elem, aliases, out);
        }
        AType::Map { key, val, .. } => {
            collect_type_refinement_fvs(key, aliases, out);
            collect_type_refinement_fvs(val, aliases, out);
        }
        AType::Result { ok, err } => {
            collect_type_refinement_fvs(ok, aliases, out);
            collect_type_refinement_fvs(err, aliases, out);
        }
        AType::Option(i) | AType::Linear(i) | AType::Secret(i) => {
            collect_type_refinement_fvs(i, aliases, out);
        }
        _ => {}
    }
}

fn alpha_rename_var(e: &AExpr, old_nm: &str, new_nm: &str) -> AExpr {
    match e {
        AExpr::Var(nm) if nm == old_nm => AExpr::Var(new_nm.to_string()),
        AExpr::Field { base, field } => AExpr::Field {
            base: Box::new(alpha_rename_var(base, old_nm, new_nm)),
            field: field.clone(),
        },
        AExpr::Index { base, idx } => AExpr::Index {
            base: Box::new(alpha_rename_var(base, old_nm, new_nm)),
            idx: Box::new(alpha_rename_var(idx, old_nm, new_nm)),
        },
        AExpr::Call { func, args } => AExpr::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|a| alpha_rename_var(a, old_nm, new_nm))
                .collect(),
        },
        AExpr::UnOp { op, arg } => AExpr::UnOp {
            op: *op,
            arg: Box::new(alpha_rename_var(arg, old_nm, new_nm)),
        },
        AExpr::BinOp { op, lhs, rhs } => AExpr::BinOp {
            op: *op,
            lhs: Box::new(alpha_rename_var(lhs, old_nm, new_nm)),
            rhs: Box::new(alpha_rename_var(rhs, old_nm, new_nm)),
        },
        AExpr::Let { name, val, body } => AExpr::Let {
            name: name.clone(),
            val: Box::new(alpha_rename_var(val, old_nm, new_nm)),
            body: if name == old_nm {
                body.clone()
            } else {
                Box::new(alpha_rename_var(body, old_nm, new_nm))
            },
        },
        AExpr::If {
            cond,
            then_e,
            else_e,
        } => AExpr::If {
            cond: Box::new(alpha_rename_var(cond, old_nm, new_nm)),
            then_e: Box::new(alpha_rename_var(then_e, old_nm, new_nm)),
            else_e: Box::new(alpha_rename_var(else_e, old_nm, new_nm)),
        },
        AExpr::Match { scrut, arms } => AExpr::Match {
            scrut: Box::new(alpha_rename_var(scrut, old_nm, new_nm)),
            arms: arms
                .iter()
                .map(|(c, bs, b)| {
                    let nb = if bs.iter().any(|x| x == old_nm) {
                        b.clone()
                    } else {
                        alpha_rename_var(b, old_nm, new_nm)
                    };
                    (c.clone(), bs.clone(), nb)
                })
                .collect(),
        },
        AExpr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => AExpr::Quant {
            kind: *kind,
            var: var.clone(),
            lo: Box::new(alpha_rename_var(lo, old_nm, new_nm)),
            hi: Box::new(alpha_rename_var(hi, old_nm, new_nm)),
            body: if var == old_nm {
                body.clone()
            } else {
                Box::new(alpha_rename_var(body, old_nm, new_nm))
            },
        },
        AExpr::Comprehension {
            elem_expr,
            var,
            source,
            filter,
            span,
        } => AExpr::Comprehension {
            elem_expr: if var == old_nm {
                elem_expr.clone()
            } else {
                Box::new(alpha_rename_var(elem_expr, old_nm, new_nm))
            },
            var: var.clone(),
            source: Box::new(alpha_rename_var(source, old_nm, new_nm)),
            filter: if var == old_nm {
                filter.clone()
            } else {
                filter
                    .as_ref()
                    .map(|f| Box::new(alpha_rename_var(f, old_nm, new_nm)))
            },
            span: *span,
        },
        AExpr::AggComp {
            kind,
            elem_expr,
            var,
            source,
            range_hi,
            filter,
            group_by,
            span,
        } => AExpr::AggComp {
            kind: *kind,
            elem_expr: if var == old_nm {
                elem_expr.clone()
            } else {
                Box::new(alpha_rename_var(elem_expr, old_nm, new_nm))
            },
            var: var.clone(),
            source: Box::new(alpha_rename_var(source, old_nm, new_nm)),
            range_hi: range_hi
                .as_ref()
                .map(|h| Box::new(alpha_rename_var(h, old_nm, new_nm))),
            filter: if var == old_nm {
                filter.clone()
            } else {
                filter
                    .as_ref()
                    .map(|f| Box::new(alpha_rename_var(f, old_nm, new_nm)))
            },
            group_by: if var == old_nm {
                group_by.clone()
            } else {
                group_by
                    .as_ref()
                    .map(|g| Box::new(alpha_rename_var(g, old_nm, new_nm)))
            },
            span: *span,
        },
        AExpr::OrderBy {
            source,
            keys,
            tie,
            span,
        } => AExpr::OrderBy {
            source: Box::new(alpha_rename_var(source, old_nm, new_nm)),
            keys: keys.clone(),
            tie: tie.clone(),
            span: *span,
        },
        AExpr::Best {
            var,
            domain_ty,
            explicit_range,
            where_pred,
            dir,
            objectives,
            tie,
            empty,
            span,
        } => AExpr::Best {
            var: var.clone(),
            domain_ty: domain_ty.clone(),
            explicit_range: explicit_range.as_ref().map(|(lo, hi)| {
                (
                    Box::new(alpha_rename_var(lo, old_nm, new_nm)),
                    Box::new(alpha_rename_var(hi, old_nm, new_nm)),
                )
            }),
            where_pred: if var == old_nm {
                where_pred.clone()
            } else {
                Box::new(alpha_rename_var(where_pred, old_nm, new_nm))
            },
            dir: *dir,
            objectives: if var == old_nm {
                objectives.clone()
            } else {
                objectives
                    .iter()
                    .map(|o| alpha_rename_var(o, old_nm, new_nm))
                    .collect()
            },
            tie: *tie,
            empty: empty.clone(),
            span: *span,
        },
        AExpr::Distinct { source, span } => AExpr::Distinct {
            source: Box::new(alpha_rename_var(source, old_nm, new_nm)),
            span: *span,
        },
        AExpr::GroupBy {
            var,
            source,
            key_expr,
            span,
        } => AExpr::GroupBy {
            var: var.clone(),
            source: Box::new(alpha_rename_var(source, old_nm, new_nm)),
            key_expr: if var == old_nm {
                key_expr.clone()
            } else {
                Box::new(alpha_rename_var(key_expr, old_nm, new_nm))
            },
            span: *span,
        },
        other => other.clone(),
    }
}

fn subst_consts_in_expr(e: &AExpr, consts: &BTreeMap<String, u64>) -> AExpr {
    if consts.is_empty() {
        return e.clone();
    }
    match e {
        AExpr::UnitLit
        | AExpr::BoolLit(_)
        | AExpr::U64Lit(_)
        | AExpr::I64Lit(_)
        | AExpr::RatLit { .. }
        | AExpr::StrLit(_)
        | AExpr::Old(_)
        | AExpr::Next(_)
        | AExpr::Prime(_) => e.clone(),
        AExpr::Var(nm) => consts
            .get(nm)
            .map_or_else(|| e.clone(), |&v| AExpr::U64Lit(v)),
        AExpr::Field { base, field } => AExpr::Field {
            base: Box::new(subst_consts_in_expr(base, consts)),
            field: field.clone(),
        },
        AExpr::Index { base, idx } => AExpr::Index {
            base: Box::new(subst_consts_in_expr(base, consts)),
            idx: Box::new(subst_consts_in_expr(idx, consts)),
        },
        AExpr::Call { func, args } => AExpr::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|a| subst_consts_in_expr(a, consts))
                .collect(),
        },
        AExpr::UnOp { op, arg } => AExpr::UnOp {
            op: *op,
            arg: Box::new(subst_consts_in_expr(arg, consts)),
        },
        AExpr::BinOp { op, lhs, rhs } => AExpr::BinOp {
            op: *op,
            lhs: Box::new(subst_consts_in_expr(lhs, consts)),
            rhs: Box::new(subst_consts_in_expr(rhs, consts)),
        },
        AExpr::Let { name, val, body } => {
            let mut c2 = consts.clone();
            c2.remove(name);
            AExpr::Let {
                name: name.clone(),
                val: Box::new(subst_consts_in_expr(val, consts)),
                body: Box::new(subst_consts_in_expr(body, &c2)),
            }
        }
        AExpr::If {
            cond,
            then_e,
            else_e,
        } => AExpr::If {
            cond: Box::new(subst_consts_in_expr(cond, consts)),
            then_e: Box::new(subst_consts_in_expr(then_e, consts)),
            else_e: Box::new(subst_consts_in_expr(else_e, consts)),
        },
        AExpr::Match { scrut, arms } => AExpr::Match {
            scrut: Box::new(subst_consts_in_expr(scrut, consts)),
            arms: arms
                .iter()
                .map(|(ctor, binds, body)| {
                    let mut c2 = consts.clone();
                    for b in binds {
                        c2.remove(b);
                    }
                    (ctor.clone(), binds.clone(), subst_consts_in_expr(body, &c2))
                })
                .collect(),
        },
        AExpr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => {
            let mut c2 = consts.clone();
            c2.remove(var);
            AExpr::Quant {
                kind: *kind,
                var: var.clone(),
                lo: Box::new(subst_consts_in_expr(lo, consts)),
                hi: Box::new(subst_consts_in_expr(hi, consts)),
                body: Box::new(subst_consts_in_expr(body, &c2)),
            }
        }
        AExpr::Comprehension {
            elem_expr,
            var,
            source,
            filter,
            span,
        } => {
            let mut c2 = consts.clone();
            c2.remove(var);
            AExpr::Comprehension {
                elem_expr: Box::new(subst_consts_in_expr(elem_expr, &c2)),
                var: var.clone(),
                source: Box::new(subst_consts_in_expr(source, consts)),
                filter: filter
                    .as_ref()
                    .map(|f| Box::new(subst_consts_in_expr(f, &c2))),
                span: *span,
            }
        }
        AExpr::AggComp {
            kind,
            elem_expr,
            var,
            source,
            range_hi,
            filter,
            group_by,
            span,
        } => {
            let mut c2 = consts.clone();
            c2.remove(var);
            AExpr::AggComp {
                kind: *kind,
                elem_expr: Box::new(subst_consts_in_expr(elem_expr, &c2)),
                var: var.clone(),
                source: Box::new(subst_consts_in_expr(source, consts)),
                range_hi: range_hi
                    .as_ref()
                    .map(|h| Box::new(subst_consts_in_expr(h, consts))),
                filter: filter
                    .as_ref()
                    .map(|f| Box::new(subst_consts_in_expr(f, &c2))),
                group_by: group_by
                    .as_ref()
                    .map(|g| Box::new(subst_consts_in_expr(g, &c2))),
                span: *span,
            }
        }
        AExpr::OrderBy {
            source,
            keys,
            tie,
            span,
        } => AExpr::OrderBy {
            source: Box::new(subst_consts_in_expr(source, consts)),
            keys: keys.clone(),
            tie: tie.clone(),
            span: *span,
        },
        AExpr::Best {
            var,
            domain_ty,
            explicit_range,
            where_pred,
            dir,
            objectives,
            tie,
            empty,
            span,
        } => {
            let mut c2 = consts.clone();
            c2.remove(var);
            AExpr::Best {
                var: var.clone(),
                domain_ty: domain_ty.clone(),
                explicit_range: explicit_range.as_ref().map(|(lo, hi)| {
                    (
                        Box::new(subst_consts_in_expr(lo, consts)),
                        Box::new(subst_consts_in_expr(hi, consts)),
                    )
                }),
                where_pred: Box::new(subst_consts_in_expr(where_pred, &c2)),
                dir: *dir,
                objectives: objectives
                    .iter()
                    .map(|o| subst_consts_in_expr(o, &c2))
                    .collect(),
                tie: *tie,
                empty: empty.clone(),
                span: *span,
            }
        }
        AExpr::Distinct { source, span } => AExpr::Distinct {
            source: Box::new(subst_consts_in_expr(source, consts)),
            span: *span,
        },
        AExpr::GroupBy {
            var,
            source,
            key_expr,
            span,
        } => {
            let mut c2 = consts.clone();
            c2.remove(var);
            AExpr::GroupBy {
                var: var.clone(),
                source: Box::new(subst_consts_in_expr(source, consts)),
                key_expr: Box::new(subst_consts_in_expr(key_expr, &c2)),
                span: *span,
            }
        }
    }
}

fn shift_canon_state_refs(
    e: &CanonV4Expr,
    state_names: &BTreeSet<String>,
    to_next: bool,
) -> CanonV4Expr {
    match e {
        CanonV4Expr::UnitLit
        | CanonV4Expr::BoolLit(_)
        | CanonV4Expr::U64Lit(_)
        | CanonV4Expr::I64Lit(_)
        | CanonV4Expr::RatLit { .. }
        | CanonV4Expr::StrLit(_)
        | CanonV4Expr::Old(_)
        | CanonV4Expr::Next(_) => e.clone(),
        CanonV4Expr::Var(nm) => {
            if state_names.contains(nm) {
                if to_next {
                    CanonV4Expr::Next(nm.clone())
                } else {
                    CanonV4Expr::Old(nm.clone())
                }
            } else {
                CanonV4Expr::Var(nm.clone())
            }
        }
        CanonV4Expr::Field { base, field } => CanonV4Expr::Field {
            base: Box::new(shift_canon_state_refs(base, state_names, to_next)),
            field: field.clone(),
        },
        CanonV4Expr::Index { base, idx } => CanonV4Expr::Index {
            base: Box::new(shift_canon_state_refs(base, state_names, to_next)),
            idx: Box::new(shift_canon_state_refs(idx, state_names, to_next)),
        },
        CanonV4Expr::Call { func, args } => CanonV4Expr::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|a| shift_canon_state_refs(a, state_names, to_next))
                .collect(),
        },
        CanonV4Expr::UnOp { op, arg } => CanonV4Expr::UnOp {
            op: *op,
            arg: Box::new(shift_canon_state_refs(arg, state_names, to_next)),
        },
        CanonV4Expr::BinOp { op, lhs, rhs } => CanonV4Expr::BinOp {
            op: *op,
            lhs: Box::new(shift_canon_state_refs(lhs, state_names, to_next)),
            rhs: Box::new(shift_canon_state_refs(rhs, state_names, to_next)),
        },
        CanonV4Expr::Let { name, val, body } => {
            let mut s2 = state_names.clone();
            s2.remove(name);
            CanonV4Expr::Let {
                name: name.clone(),
                val: Box::new(shift_canon_state_refs(val, state_names, to_next)),
                body: Box::new(shift_canon_state_refs(body, &s2, to_next)),
            }
        }
        CanonV4Expr::If {
            cond,
            then_e,
            else_e,
        } => CanonV4Expr::If {
            cond: Box::new(shift_canon_state_refs(cond, state_names, to_next)),
            then_e: Box::new(shift_canon_state_refs(then_e, state_names, to_next)),
            else_e: Box::new(shift_canon_state_refs(else_e, state_names, to_next)),
        },
        CanonV4Expr::Match { scrut, arms } => CanonV4Expr::Match {
            scrut: Box::new(shift_canon_state_refs(scrut, state_names, to_next)),
            arms: arms
                .iter()
                .map(|(ctor, binds, body)| {
                    let mut s2 = state_names.clone();
                    for b in binds {
                        s2.remove(b);
                    }
                    (
                        ctor.clone(),
                        binds.clone(),
                        shift_canon_state_refs(body, &s2, to_next),
                    )
                })
                .collect(),
        },
        CanonV4Expr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => {
            let mut s2 = state_names.clone();
            s2.remove(var);
            CanonV4Expr::Quant {
                kind: *kind,
                var: var.clone(),
                lo: Box::new(shift_canon_state_refs(lo, state_names, to_next)),
                hi: Box::new(shift_canon_state_refs(hi, state_names, to_next)),
                body: Box::new(shift_canon_state_refs(body, &s2, to_next)),
            }
        }
    }
}

fn rename_canon_state_refs(e: &CanonV4Expr, map: &BTreeMap<String, String>) -> CanonV4Expr {
    match e {
        CanonV4Expr::Var(nm) => {
            CanonV4Expr::Var(map.get(nm).cloned().unwrap_or_else(|| nm.clone()))
        }
        CanonV4Expr::Old(nm) => {
            CanonV4Expr::Old(map.get(nm).cloned().unwrap_or_else(|| nm.clone()))
        }
        CanonV4Expr::Next(nm) => {
            CanonV4Expr::Next(map.get(nm).cloned().unwrap_or_else(|| nm.clone()))
        }
        CanonV4Expr::Field { base, field } => CanonV4Expr::Field {
            base: Box::new(rename_canon_state_refs(base, map)),
            field: field.clone(),
        },
        CanonV4Expr::Index { base, idx } => CanonV4Expr::Index {
            base: Box::new(rename_canon_state_refs(base, map)),
            idx: Box::new(rename_canon_state_refs(idx, map)),
        },
        CanonV4Expr::Call { func, args } => CanonV4Expr::Call {
            func: func.clone(),
            args: args
                .iter()
                .map(|a| rename_canon_state_refs(a, map))
                .collect(),
        },
        CanonV4Expr::UnOp { op, arg } => CanonV4Expr::UnOp {
            op: *op,
            arg: Box::new(rename_canon_state_refs(arg, map)),
        },
        CanonV4Expr::BinOp { op, lhs, rhs } => CanonV4Expr::BinOp {
            op: *op,
            lhs: Box::new(rename_canon_state_refs(lhs, map)),
            rhs: Box::new(rename_canon_state_refs(rhs, map)),
        },
        CanonV4Expr::Let { name, val, body } => {
            let mut m2 = map.clone();
            m2.remove(name);
            CanonV4Expr::Let {
                name: name.clone(),
                val: Box::new(rename_canon_state_refs(val, map)),
                body: Box::new(rename_canon_state_refs(body, &m2)),
            }
        }
        CanonV4Expr::If {
            cond,
            then_e,
            else_e,
        } => CanonV4Expr::If {
            cond: Box::new(rename_canon_state_refs(cond, map)),
            then_e: Box::new(rename_canon_state_refs(then_e, map)),
            else_e: Box::new(rename_canon_state_refs(else_e, map)),
        },
        CanonV4Expr::Match { scrut, arms } => CanonV4Expr::Match {
            scrut: Box::new(rename_canon_state_refs(scrut, map)),
            arms: arms
                .iter()
                .map(|(c, bs, b)| {
                    let mut m2 = map.clone();
                    for x in bs {
                        m2.remove(x);
                    }
                    (c.clone(), bs.clone(), rename_canon_state_refs(b, &m2))
                })
                .collect(),
        },
        CanonV4Expr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => {
            let mut m2 = map.clone();
            m2.remove(var);
            CanonV4Expr::Quant {
                kind: *kind,
                var: var.clone(),
                lo: Box::new(rename_canon_state_refs(lo, map)),
                hi: Box::new(rename_canon_state_refs(hi, map)),
                body: Box::new(rename_canon_state_refs(body, &m2)),
            }
        }
        other => other.clone(),
    }
}

fn resolve_atype_env(ty: &AType, env: &BTreeMap<String, AType>) -> AType {
    match ty {
        AType::Named { name, args } if args.is_empty() => {
            env.get(name).cloned().unwrap_or_else(|| ty.clone())
        }
        AType::Seq {
            elem,
            min_len,
            max_len,
        } => AType::Seq {
            elem: Box::new(resolve_atype_env(elem, env)),
            min_len: min_len.clone(),
            max_len: max_len.clone(),
        },
        AType::Map { key, val, max_cap } => AType::Map {
            key: Box::new(resolve_atype_env(key, env)),
            val: Box::new(resolve_atype_env(val, env)),
            max_cap: max_cap.clone(),
        },
        AType::Set { elem, max_cap } => AType::Set {
            elem: Box::new(resolve_atype_env(elem, env)),
            max_cap: max_cap.clone(),
        },
        AType::Result { ok, err } => AType::Result {
            ok: Box::new(resolve_atype_env(ok, env)),
            err: Box::new(resolve_atype_env(err, env)),
        },
        AType::Option(i) => AType::Option(Box::new(resolve_atype_env(i, env))),
        AType::Linear(i) => AType::Linear(Box::new(resolve_atype_env(i, env))),
        AType::Secret(i) => AType::Secret(Box::new(resolve_atype_env(i, env))),
        other => other.clone(),
    }
}

fn format_atype_brief(ty: &AType) -> String {
    match ty {
        AType::Unit => "Unit".into(),
        AType::Bool => "Bool".into(),
        AType::U8 => "U8".into(),
        AType::U64 => "U64".into(),
        AType::I64 => "I64".into(),
        AType::Int => "Int".into(),
        AType::Rat => "Rat".into(),
        AType::BitVec(_) => "BitVec<...>".into(),
        AType::Seq { elem, .. } => format!("Seq<{}>[...]", format_atype_brief(elem)),
        AType::Bytes { .. } => "Bytes[...]".into(),
        AType::Map { key, val, .. } => {
            format!(
                "Map<{}, {}>[...]",
                format_atype_brief(key),
                format_atype_brief(val)
            )
        }
        AType::Set { elem, .. } => format!("Set<{}>[...]", format_atype_brief(elem)),
        AType::Result { ok, err } => {
            format!(
                "Result<{}, {}>",
                format_atype_brief(ok),
                format_atype_brief(err)
            )
        }
        AType::Option(i) => format!("Option<{}>", format_atype_brief(i)),
        AType::Linear(i) => format!("linear {}", format_atype_brief(i)),
        AType::Secret(i) => format!("secret {}", format_atype_brief(i)),
        AType::Named { name, .. } => name.clone(),
    }
}

// ============================================================================
// Deterministic Canonical v4 Printer (Exact Match to `wrela/GRAMMAR_V4.md`)
// ============================================================================

fn escape_canon_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            c => out.push(c as char),
        }
    }
    out.push('"');
    out
}

fn type_ends_with_gt(ty: &CanonV4Type) -> bool {
    matches!(
        ty,
        CanonV4Type::BitVec(_) | CanonV4Type::Result { .. } | CanonV4Type::Option(_)
    ) || match ty {
        CanonV4Type::Linear(i) | CanonV4Type::Secret(i) => type_ends_with_gt(i),
        _ => false,
    }
}

pub fn format_canon_type(ty: &CanonV4Type) -> String {
    match ty {
        CanonV4Type::Unit => "Unit".into(),
        CanonV4Type::Bool => "Bool".into(),
        CanonV4Type::U8 => "U8".into(),
        CanonV4Type::U64 => "U64".into(),
        CanonV4Type::I64 => "I64".into(),
        CanonV4Type::Int => "Int".into(),
        CanonV4Type::Rat => "Rat".into(),
        CanonV4Type::BitVec(w) => format!("BitVec<{w}>"),
        CanonV4Type::Seq {
            elem,
            min_len,
            max_len,
        } => {
            let sp = if type_ends_with_gt(elem) { " " } else { "" };
            format!("Seq<{}{sp}>[{min_len}..{max_len}]", format_canon_type(elem))
        }
        CanonV4Type::Map { key, val, max_cap } => {
            let sp = if type_ends_with_gt(val) { " " } else { "" };
            format!(
                "Map<{}, {}{sp}>[{max_cap}]",
                format_canon_type(key),
                format_canon_type(val)
            )
        }
        CanonV4Type::Result { ok, err } => {
            let sp = if type_ends_with_gt(err) { " " } else { "" };
            format!(
                "Result<{}, {}{sp}>",
                format_canon_type(ok),
                format_canon_type(err)
            )
        }
        CanonV4Type::Option(i) => {
            let sp = if type_ends_with_gt(i) { " " } else { "" };
            format!("Option<{}{sp}>", format_canon_type(i))
        }
        CanonV4Type::Named(nm) => nm.clone(),
        CanonV4Type::Linear(i) => format!("linear {}", format_canon_type(i)),
        CanonV4Type::Secret(i) => format!("secret {}", format_canon_type(i)),
    }
}

fn binop_str(op: CanonV4BinOp) -> &'static str {
    match op {
        CanonV4BinOp::Iff => "<->",
        CanonV4BinOp::Imp => "->",
        CanonV4BinOp::Or => "||",
        CanonV4BinOp::And => "&&",
        CanonV4BinOp::Eq => "==",
        CanonV4BinOp::Ne => "!=",
        CanonV4BinOp::Lt => "<",
        CanonV4BinOp::Le => "<=",
        CanonV4BinOp::Gt => ">",
        CanonV4BinOp::Ge => ">=",
        CanonV4BinOp::BitOr => "|",
        CanonV4BinOp::BitXor => "^",
        CanonV4BinOp::BitAnd => "&",
        CanonV4BinOp::Shl => "<<",
        CanonV4BinOp::Shr => ">>",
        CanonV4BinOp::Add => "+",
        CanonV4BinOp::Sub => "-",
        CanonV4BinOp::Mul => "*",
        CanonV4BinOp::Div => "/",
        CanonV4BinOp::Mod => "%",
    }
}

fn unop_str(op: CanonV4UnOp) -> &'static str {
    match op {
        CanonV4UnOp::Not => "!",
        CanonV4UnOp::Neg => "-",
        CanonV4UnOp::BitNot => "~",
    }
}

fn quant_str(k: CanonV4QuantKind) -> &'static str {
    match k {
        CanonV4QuantKind::Forall => "forall",
        CanonV4QuantKind::Exists => "exists",
        CanonV4QuantKind::Sum => "sum",
        CanonV4QuantKind::Count => "count",
    }
}

fn tie_str(t: CanonV4TiePolicy) -> &'static str {
    match t {
        CanonV4TiePolicy::Any => "any",
        CanonV4TiePolicy::Smallest => "smallest",
        CanonV4TiePolicy::Largest => "largest",
        CanonV4TiePolicy::Lexicographic => "lexicographic",
        CanonV4TiePolicy::Unique => "unique",
    }
}

fn dur_str(d: CanonV4Durability) -> &'static str {
    match d {
        CanonV4Durability::Durable => "durable",
        CanonV4Durability::Ephemeral => "ephemeral",
        CanonV4Durability::Secret => "secret",
    }
}

pub fn format_canon_expr(e: &CanonV4Expr) -> String {
    match e {
        CanonV4Expr::UnitLit => "()".into(),
        CanonV4Expr::BoolLit(b) => if *b { "true" } else { "false" }.into(),
        CanonV4Expr::U64Lit(v) => v.to_string(),
        CanonV4Expr::I64Lit(v) => format!("i64({v})"),
        CanonV4Expr::RatLit { num, den } => format!("rat({num} / {den})"),
        CanonV4Expr::StrLit(s) => escape_canon_str(s),
        CanonV4Expr::Var(nm) => nm.clone(),
        CanonV4Expr::Old(nm) => format!("old({nm})"),
        CanonV4Expr::Next(nm) => format!("next({nm})"),
        CanonV4Expr::Field { base, field } => format!("{}.{field}", format_canon_expr(base)),
        CanonV4Expr::Index { base, idx } => {
            format!("{}[{}]", format_canon_expr(base), format_canon_expr(idx))
        }
        CanonV4Expr::Call { func, args } => {
            let a = args
                .iter()
                .map(format_canon_expr)
                .collect::<Vec<_>>()
                .join(", ");
            format!("{func}({a})")
        }
        CanonV4Expr::UnOp { op, arg } => format!("({}{})", unop_str(*op), format_canon_expr(arg)),
        CanonV4Expr::BinOp { op, lhs, rhs } => format!(
            "({} {} {})",
            format_canon_expr(lhs),
            binop_str(*op),
            format_canon_expr(rhs)
        ),
        CanonV4Expr::Let { name, val, body } => format!(
            "let ({name} = {}) in ({})",
            format_canon_expr(val),
            format_canon_expr(body)
        ),
        CanonV4Expr::If {
            cond,
            then_e,
            else_e,
        } => format!(
            "if ({}) then ({}) else ({})",
            format_canon_expr(cond),
            format_canon_expr(then_e),
            format_canon_expr(else_e)
        ),
        CanonV4Expr::Match { scrut, arms } => {
            let arms_s = arms
                .iter()
                .map(|(c, bs, b)| format!("{c}({}) -> {};", bs.join(", "), format_canon_expr(b)))
                .collect::<Vec<_>>()
                .join(" ");
            format!("match ({}) {{ {arms_s} }}", format_canon_expr(scrut))
        }
        CanonV4Expr::Quant {
            kind,
            var,
            lo,
            hi,
            body,
        } => format!(
            "{} ({var} in {} .. {} : {})",
            quant_str(*kind),
            format_canon_expr(lo),
            format_canon_expr(hi),
            format_canon_expr(body)
        ),
    }
}

fn format_params(ps: &[CanonV4Param]) -> String {
    ps.iter()
        .map(|p| format!("{} : {}", p.name, format_canon_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Prints a `CanonV4Bundle` into 100% normalized Canonical v4 source alongside exact line-level `SourceMapEntry` records.
pub fn print_canonical_v4_with_source_map(
    bundle: &CanonV4Bundle,
    origin_span: AuthoringSpan,
    inst_stack: &[String],
) -> (String, Vec<SourceMapEntry>) {
    let mut lines: Vec<String> = Vec::new();
    let mut smap: Vec<SourceMapEntry> = Vec::new();
    let mut push = |item: String, line_str: String| {
        let line_no = lines.len() + 1;
        lines.push(line_str);
        smap.push(SourceMapEntry {
            canonical_line: line_no,
            canonical_item: item,
            authored_span: origin_span,
            instantiation_stack: inst_stack.to_vec(),
        });
    };

    push("header".into(), "canonical_v4".into());
    match &bundle.behavior {
        CanonV4Behavior::Pure(p) => {
            push(
                format!("pure {}", p.name),
                format!(
                    "pure {}({}) -> {} {{",
                    p.name,
                    format_params(&p.params),
                    format_canon_type(&p.ret_ty)
                ),
            );
            push(
                "dom".into(),
                format!("  dom {};", format_canon_expr(&p.dom)),
            );
            push(
                "accept".into(),
                format!("  accept iff {};", format_canon_expr(&p.accept)),
            );
            push(
                "ensure".into(),
                format!("  ensure {};", format_canon_expr(&p.ensure)),
            );
            push("tie".into(), format!("  tie {};", tie_str(p.tie)));
            push("pure_end".into(), "}".into());
        }
        CanonV4Behavior::Transition(tr) => {
            push(
                format!("transition {}", tr.name),
                format!("transition {} {{", tr.name),
            );
            for sf in &tr.states {
                push(
                    format!("state {}", sf.name),
                    format!(
                        "  state {} {} : {} = {};",
                        dur_str(sf.durability),
                        sf.name,
                        format_canon_type(&sf.ty),
                        format_canon_expr(&sf.init)
                    ),
                );
            }
            for h in &tr.handlers {
                let sp = if type_ends_with_gt(&h.err_ty) {
                    " "
                } else {
                    ""
                };
                push(
                    format!("handler {}", h.name),
                    format!(
                        "  on {}({}) -> Result<{}, {}{sp}> {{",
                        h.name,
                        format_params(&h.params),
                        format_canon_type(&h.ok_ty),
                        format_canon_type(&h.err_ty)
                    ),
                );
                push(
                    format!("{}.dom", h.name),
                    format!("    dom {};", format_canon_expr(&h.dom)),
                );
                push(
                    format!("{}.accept", h.name),
                    format!("    accept iff {};", format_canon_expr(&h.accept)),
                );
                let ch_line = if h.changes.is_empty() {
                    "    changes only;".to_string()
                } else {
                    format!("    changes only {};", h.changes.join(", "))
                };
                push(format!("{}.changes", h.name), ch_line);
                let em_line = if h.emits.is_empty() {
                    "    emit;".to_string()
                } else {
                    let ecs = h
                        .emits
                        .iter()
                        .map(|ec| {
                            let a = ec
                                .args
                                .iter()
                                .map(format_canon_expr)
                                .collect::<Vec<_>>()
                                .join(", ");
                            format!("{}({a})", ec.name)
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("    emit {ecs};")
                };
                push(format!("{}.emit", h.name), em_line);
                push(
                    format!("{}.ensure", h.name),
                    format!("    ensure {};", format_canon_expr(&h.ensure)),
                );
                push(format!("{}.end", h.name), "  }".into());
            }
            for (idx, inv) in tr.invariants.iter().enumerate() {
                push(
                    format!("invariant[{idx}]"),
                    format!("  invariant {};", format_canon_expr(inv)),
                );
            }
            for (idx, c) in tr.conserves.iter().enumerate() {
                push(
                    format!("conserve[{idx}]"),
                    format!("  conserve {};", format_canon_expr(c)),
                );
            }
            for r in &tr.releases {
                push(
                    format!("release {}", r.name),
                    format!(
                        "  release {} on {} when {} reveal {};",
                        r.name,
                        r.handler,
                        format_canon_expr(&r.when_e),
                        format_canon_expr(&r.reveal_e)
                    ),
                );
            }
            push("transition_end".into(), "}".into());
        }
        CanonV4Behavior::BiRel(b) => {
            push(
                format!("birel {}", b.name),
                format!(
                    "birel {}({} : {} <-> {} : {}) {{",
                    b.name,
                    b.a_name,
                    format_canon_type(&b.a_ty),
                    b.b_name,
                    format_canon_type(&b.b_ty)
                ),
            );
            push(
                "dom_fwd".into(),
                format!("  dom_fwd {};", format_canon_expr(&b.dom_fwd)),
            );
            push(
                "dom_inv".into(),
                format!("  dom_inv {};", format_canon_expr(&b.dom_inv)),
            );
            push(
                "canon_a".into(),
                format!("  canon_a {};", format_canon_expr(&b.canon_a)),
            );
            push(
                "canon_b".into(),
                format!("  canon_b {};", format_canon_expr(&b.canon_b)),
            );
            push(
                "rel".into(),
                format!("  rel {};", format_canon_expr(&b.rel)),
            );
            push("birel_end".into(), "}".into());
        }
        CanonV4Behavior::Compose(c) => {
            push(
                format!("compose {}", c.name),
                format!("compose {} {{", c.name),
            );
            for ch in &c.children {
                push(
                    format!("child {}", ch.alias),
                    format!(
                        "  child {} : {};",
                        ch.alias,
                        escape_canon_str(&ch.behavior_id_hex)
                    ),
                );
            }
            for (idx, rt) in c.routes.iter().enumerate() {
                push(
                    format!("route[{idx}]"),
                    format!(
                        "  route {}.{} -> {}.{};",
                        rt.src_alias, rt.src_eff, rt.dst_alias, rt.dst_cmd
                    ),
                );
            }
            for (idx, inv) in c.invariants.iter().enumerate() {
                push(
                    format!("invariant[{idx}]"),
                    format!("  invariant {};", format_canon_expr(inv)),
                );
            }
            push("compose_end".into(), "}".into());
        }
    }

    if let Some(dep) = &bundle.deploy {
        let b = dep.step_budget;
        push("deploy".into(), "deploy {".into());
        push(
            "deploy.checker_version".into(),
            format!("  checker_version {};", dep.checker_version),
        );
        push("deploy.target".into(), format!("  target {};", dep.target));
        push(
            "deploy.budget".into(),
            format!(
                "  budget steps <= {} / {} * n + {} * log2(n) + {} * n ^ 2 + {};",
                b.lin_num, b.lin_den, b.log_mul, b.quad_mul, b.const_val
            ),
        );
        push(
            "deploy.max_effects".into(),
            format!("  max_effects <= {};", dep.max_effects),
        );
        push(
            "deploy.max_mem_bytes".into(),
            format!("  max_mem_bytes <= {};", dep.max_mem_bytes),
        );
        push(
            "deploy.memory_mode".into(),
            format!("  memory_mode {};", dep.memory_mode.as_str()),
        );
        for (k, v) in &dep.extra_constraints {
            push(
                format!("deploy.constraint.{k}"),
                format!("  constraint {k} = {};", escape_canon_str(v)),
            );
        }
        push("deploy_end".into(), "}".into());
    }

    let mut out = lines.join("\n");
    out.push('\n');
    (out, smap)
}

// ============================================================================
// Public Entry Points
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn build_expanded_spec(
    authored_src: &[u8],
    bundle: CanonV4Bundle,
    defaults: &[u8],
    import_lock: Vec<ImportLockEntry>,
    import_pins: Vec<(String, Vec<u8>)>,
    instantiations: Vec<InstantiationRecord>,
    steps: Vec<ElaborationStep>,
    obligations: ObligationSummary,
    origin_span: AuthoringSpan,
    inst_stack: &[String],
) -> Result<ExpandedSpec, AuthoringError> {
    let (canonical_source, source_map) =
        print_canonical_v4_with_source_map(&bundle, origin_span, inst_stack);
    if canonical_source.len() > MAX_EXPANDED_BYTES {
        return Err(AuthoringError::RunawayExpansion {
            kind: "expanded_size_bytes",
            actual: canonical_source.len(),
            limit: MAX_EXPANDED_BYTES,
            span: origin_span,
        });
    }
    // Self-verify emitted canonical_source against the strict Canonical v4 parser!
    let reparsed =
        parse_canonical_v4(canonical_source.as_bytes()).map_err(AuthoringError::CanonicalCheck)?;
    let behavior_tlv = encode_beh_v4_tlv(&reparsed.behavior);
    let deploy_tlv = reparsed
        .deploy
        .as_ref()
        .map(encode_dep_v4_tlv)
        .unwrap_or_default();
    if behavior_tlv.len() > MAX_EXPANDED_BYTES || deploy_tlv.len() > MAX_EXPANDED_BYTES {
        return Err(AuthoringError::RunawayExpansion {
            kind: "tlv_size_bytes",
            actual: behavior_tlv.len().max(deploy_tlv.len()),
            limit: MAX_EXPANDED_BYTES,
            span: origin_span,
        });
    }
    let import_digests: Vec<Digest> = import_lock.iter().map(|e| e.semantic_digest).collect();
    let behavior_id = compute_behavior_id_v4(defaults, &behavior_tlv, &import_digests);
    let deploy_id = compute_deploy_id_v4(behavior_id, &deploy_tlv);

    let authored_sha = sha256(authored_src);
    let canon_sha = sha256(canonical_source.as_bytes());
    let beh_sha = sha256(&behavior_tlv);
    let dep_sha = sha256(&deploy_tlv);
    let witness_digest = compute_witness_digest(
        authored_sha,
        authored_src.len(),
        &import_lock,
        &instantiations,
        &steps,
        canon_sha,
        beh_sha,
        dep_sha,
    );
    let derivation = ElaborationWitness {
        schema_version: ELAB_WITNESS_SCHEMA_VERSION,
        authored_source_sha256: authored_sha,
        authored_source_bytes_len: authored_src.len(),
        import_lock: import_lock.clone(),
        instantiations,
        steps,
        canonical_source_sha256: canon_sha,
        behavior_tlv_sha256: beh_sha,
        deploy_tlv_sha256: dep_sha,
        witness_digest,
    };

    let spec = ExpandedSpec {
        name: reparsed.behavior.name().to_string(),
        kind: reparsed.behavior.kind_str(),
        spec_version: SPEC_VERSION_CANONICAL_V4,
        source_authority: CANONICAL_ONLY_AUTHORITY,
        authored_certified: false,
        checker_version: CANON_V4_CHECKER_VERSION,
        tlv_version: CANON_V4_TLV_VERSION,
        canonical_source,
        behavior_tlv,
        deploy_tlv,
        behavior_id,
        deploy_id,
        source_map,
        import_lock,
        import_pins,
        derivation,
        obligations,
    };
    spec.verify_witness_consistency()?;
    Ok(spec)
}

/// Deterministically expands a Wrela v4 authoring file (or already-canonical `canonical_v4` file)
/// into a single `ExpandedSpec`.
///
/// Guarantees exact idempotence: `expand(expand(x).canonical_source)` produces byte-for-byte
/// identical `canonical_source`, `behavior_tlv`, `deploy_tlv`, `behavior_id` (with same imports),
/// and `deploy_id`.
pub fn expand_authoring_v4(
    src: &[u8],
    opts: &ExpandOptions<'_>,
) -> Result<ExpandedSpec, AuthoringError> {
    let mut all = expand_authoring_v4_all(src, opts)?;
    if all.len() != 1 {
        return Err(AuthoringError::Semantic {
            span: AuthoringSpan::default(),
            message: format!(
                "expected exactly 1 top-level behavior/instantiation, found {}",
                all.len()
            ),
        });
    }
    Ok(all.remove(0))
}

/// Expands all top-level behaviors/instantiations in a Wrela v4 authoring file (supporting
/// multiple `instantiate` declarations in one source file).
pub fn expand_authoring_v4_all(
    src: &[u8],
    opts: &ExpandOptions<'_>,
) -> Result<Vec<ExpandedSpec>, AuthoringError> {
    if src.len() > MAX_EXPANDED_BYTES {
        return Err(AuthoringError::Oversize {
            label: "authored source",
            actual: src.len(),
            limit: MAX_EXPANDED_BYTES,
        });
    }
    let defaults = opts.defaults_bytes.unwrap_or(EMBEDDED_DEFAULTS_WRELA);

    // Canonical v4 passthrough -> guaranteed idempotence!
    if is_canonical_v4_source(src) {
        let bundle = parse_canonical_v4(src).map_err(AuthoringError::CanonicalCheck)?;
        let mut obligations = ObligationSummary::default();
        match &bundle.behavior {
            CanonV4Behavior::Pure(p) => {
                obligations
                    .accepted_domain
                    .push(format!("dom: {}", format_canon_expr(&p.dom)));
                obligations
                    .accepted_domain
                    .push(format!("accept iff {}", format_canon_expr(&p.accept)));
                obligations
                    .exposed_choices
                    .push(format!("pure tie policy: {:?}", p.tie));
                obligations.emitted_effects.push("none (pure)".into());
            }
            CanonV4Behavior::Transition(tr) => {
                for h in &tr.handlers {
                    obligations.accepted_domain.push(format!(
                        "{}.dom: {}",
                        h.name,
                        format_canon_expr(&h.dom)
                    ));
                    obligations.accepted_domain.push(format!(
                        "{}.accept iff {}",
                        h.name,
                        format_canon_expr(&h.accept)
                    ));
                    for ec in &h.emits {
                        obligations.emitted_effects.push(format!(
                            "{}: {}({} arg(s))",
                            h.name,
                            ec.name,
                            ec.args.len()
                        ));
                    }
                }
                if obligations.emitted_effects.is_empty() {
                    obligations.emitted_effects.push("none".into());
                }
            }
            CanonV4Behavior::BiRel(b) => {
                obligations
                    .accepted_domain
                    .push(format!("dom_fwd: {}", format_canon_expr(&b.dom_fwd)));
                obligations
                    .accepted_domain
                    .push(format!("dom_inv: {}", format_canon_expr(&b.dom_inv)));
                obligations.emitted_effects.push("none (birel)".into());
            }
            CanonV4Behavior::Compose(_) => {
                obligations
                    .emitted_effects
                    .push("routed composition".into());
            }
        }
        obligations.required_proofs.push("TotalityOnDomain".into());
        obligations
            .required_proofs
            .push("TwoSidedAcceptance".into());
        obligations.required_proofs.push("NonVacuous".into());
        if bundle.deploy.is_some() {
            obligations
                .required_proofs
                .push("WithinBudgetV4Rv64".into());
        }
        let step = ElaborationStep {
            step_index: 0,
            rule: "canonical_passthrough".into(),
            detail: "input is already normalized canonical_v4; zero sugar expanded".into(),
            authored_span: AuthoringSpan::new(1, 1, 0, src.len()),
            instantiation_stack: Vec::new(),
            before_fragment: "canonical_v4".into(),
            after_fragment: "canonical_v4".into(),
        };
        return Ok(vec![build_expanded_spec(
            src,
            bundle,
            defaults,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            vec![step],
            obligations,
            AuthoringSpan::new(1, 1, 0, src.len()),
            &[],
        )?]);
    }

    let toks = lex_authoring(src)?;
    let mut parser = AParser::new(toks);
    let file = parser.parse_file()?;
    let (import_lock, import_pins) = resolve_imports(&file.imports, opts)?;

    // Reject files that declare templates or generic type aliases with ZERO concrete
    // instantiations or behaviors (uninstantiated template/bound)!
    if file.behaviors.is_empty() && file.instantiations.is_empty() {
        if let Some(t) = file.templates.first() {
            return Err(AuthoringError::UninstantiatedBound {
                name: t.name.clone(),
                span: t.span,
                message: format!(
                    "template '{}' has uninstantiated type/const parameters and no `instantiate` declaration",
                    t.name
                ),
            });
        }
        if let Some(ta) = file.type_aliases.first() {
            return Err(AuthoringError::UninstantiatedBound {
                name: ta.name.clone(),
                span: ta.span,
                message: format!(
                    "type declaration '{}' has no concrete behavior/instantiation",
                    ta.name
                ),
            });
        }
        return Err(AuthoringError::Parse {
            span: AuthoringSpan::default(),
            message: "empty authoring file (no behavior or instantiation found)".into(),
        });
    }

    let mut out = Vec::new();
    let empty_types = BTreeMap::new();
    let empty_consts = BTreeMap::new();
    let empty_scope = BTreeSet::new();
    let mut file_instantiation_count = 0usize;

    for beh in &file.behaviors {
        let mut exp = Expander::new(&file);
        exp.total_instantiations = file_instantiation_count;
        for imp in &import_lock {
            exp.record_step(
                "import_resolve",
                format!(
                    "pinned import '{}' -> {}@{} (semantic={})",
                    imp.requested_name, imp.package_name, imp.version, imp.semantic_digest
                ),
                AuthoringSpan::default(),
                format!("import {}", imp.requested_name),
                format!("lock:{}", imp.package_name),
            );
        }
        let cbeh = exp.lower_behavior(beh, &empty_types, &empty_consts)?;
        file_instantiation_count = exp.total_instantiations;
        let dep = file.deploy.clone();
        exp.finalize_required_proofs(&cbeh, dep.is_some(), true);
        let origin_span = match beh {
            ABehavior::Pure(p) => p.span,
            ABehavior::Transition(t) => t.span,
            ABehavior::BiRel(b) => b.span,
            ABehavior::Compose(c) => c.span,
        };
        out.push(build_expanded_spec(
            src,
            CanonV4Bundle {
                behavior: cbeh,
                deploy: dep,
            },
            defaults,
            import_lock.clone(),
            import_pins.clone(),
            exp.instantiations,
            exp.steps,
            exp.obligations,
            origin_span,
            &[],
        )?);
    }

    for inst in &file.instantiations {
        let mut exp = Expander::new(&file);
        exp.total_instantiations = file_instantiation_count;
        for imp in &import_lock {
            exp.record_step(
                "import_resolve",
                format!(
                    "pinned import '{}' -> {}@{} (semantic={})",
                    imp.requested_name, imp.package_name, imp.version, imp.semantic_digest
                ),
                AuthoringSpan::default(),
                format!("import {}", imp.requested_name),
                format!("lock:{}", imp.package_name),
            );
        }
        let cbeh = exp.expand_instantiation(inst, &empty_types, &empty_consts, &empty_scope)?;
        file_instantiation_count = exp.total_instantiations;
        let dep = inst.deploy.clone().or_else(|| file.deploy.clone());
        exp.finalize_required_proofs(&cbeh, dep.is_some(), true);
        let stack = vec![format!("{} -> {}", inst.template_name, inst.alias_name)];
        out.push(build_expanded_spec(
            src,
            CanonV4Bundle {
                behavior: cbeh,
                deploy: dep,
            },
            defaults,
            import_lock.clone(),
            import_pins.clone(),
            exp.instantiations,
            exp.steps,
            exp.obligations,
            inst.span,
            &stack,
        )?);
    }

    if out.len() > CANON_V4_MAX_LIST_LEN {
        return Err(AuthoringError::RunawayExpansion {
            kind: "top_level_instantiations",
            actual: out.len(),
            limit: CANON_V4_MAX_LIST_LEN,
            span: AuthoringSpan::default(),
        });
    }
    Ok(out)
}
