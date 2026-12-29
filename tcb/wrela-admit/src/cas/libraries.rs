//! Typed, versioned Tier 0A manifests for split official `stdlib` (`SpecStdlibManifest`,
//! `wrela.spec_stdlib_manifest.v1`) vs open `prooflib` (`ProoflibManifest`,
//! `wrela.prooflib_manifest.v1`), canonical semantic digests, official namespace policy,
//! and crash-recoverable migration journal (`StdlibMigrationJournal`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::cas::records::{jopt, opt_digest, parse_str_vec, req_dig};
use crate::cas::{CasError, StdlibManifest, StdlibModuleEntry, validate_stdlib_module_name};
use crate::json::{JsonValue, parse_json};
use crate::kernel_id::{CoreKernelId, TargetConeId, validate_target_module_name};
use crate::sha256::{BehaviorId, Digest, Hasher, sha256};

pub const SPEC_STDLIB_MANIFEST_SCHEMA_KIND: &str = "wrela.spec_stdlib_manifest.v1";
pub const SPEC_STDLIB_MANIFEST_SCHEMA_VERSION: u64 = 1;
pub const SPEC_STDLIB_CHECKER_MODE: &str = "spec_stdlib_manifest";
pub const SPEC_STDLIB_SEMANTIC_DOMAIN: &str = "wrela.spec_stdlib_semantic.v1";
pub const SPEC_STDLIB_CLOSURE_DOMAIN: &str = "wrela.spec_stdlib_closure.v1";
pub const SPEC_STDLIB_OFFICIAL_AUTH_DOMAIN: &str = "wrela.spec_stdlib_official_auth.v1";

pub const PROOFLIB_MANIFEST_SCHEMA_KIND: &str = "wrela.prooflib_manifest.v1";
pub const PROOFLIB_MANIFEST_SCHEMA_VERSION: u64 = 1;

pub const MIGRATION_JOURNAL_DOMAIN: &str = "wrela.stdlib_migration_journal.v1";
pub const MIGRATION_JOURNAL_SCHEMA_VERSION: u64 = 1;
pub const MIGRATION_JOURNAL_FILENAME: &str = ".stdlib_migration.journal";

pub const MAX_SPEC_PACKAGE_NAME_LEN: usize = 128;

/// Returns `true` iff `package_name` lies in the Wrela-reserved official `std` / `std.*` namespace.
pub fn is_official_spec_namespace(package_name: &str) -> bool {
    package_name == "std" || package_name.starts_with("std.")
}

/// Validates a dotted Wrela spec package identifier (`[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)*`),
/// returning `Ok(is_official_namespace)`.
pub fn validate_spec_package_name(name: &str) -> Result<bool, String> {
    if name.is_empty() || name.len() > MAX_SPEC_PACKAGE_NAME_LEN {
        return Err(format!(
            "spec package name '{name}' must be 1..={MAX_SPEC_PACKAGE_NAME_LEN} ASCII bytes"
        ));
    }
    if name.starts_with('.') || name.ends_with('.') || name.contains("..") {
        return Err(format!(
            "spec package name '{name}' has invalid dot placement"
        ));
    }
    if name.contains('/') || name.contains('\\') {
        return Err(format!(
            "spec package name '{name}' must not contain path separators"
        ));
    }
    for seg in name.split('.') {
        if seg.is_empty() || seg.len() > 64 {
            return Err(format!(
                "spec package name '{name}' has invalid segment '{seg}'"
            ));
        }
        let mut chars = seg.chars();
        if !chars.next().is_some_and(|c| c.is_ascii_lowercase())
            || !chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
        {
            return Err(format!(
                "spec package segment '{seg}' in '{name}' must match [a-z][a-z0-9_]*"
            ));
        }
    }
    Ok(is_official_spec_namespace(name))
}

/// Validates a semver or revision string (e.g. `1.0.0`, `1.2.3-rc1`, `2026.12`).
pub fn validate_spec_version(version: &str) -> Result<(), String> {
    if version.is_empty() || version.len() > 64 {
        return Err(format!(
            "spec package version '{version}' must be 1..=64 ASCII bytes"
        ));
    }
    if !version
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'+' | b'_'))
    {
        return Err(format!(
            "spec package version '{version}' contains invalid characters"
        ));
    }
    if !version.as_bytes()[0].is_ascii_digit() {
        return Err(format!(
            "spec package version '{version}' must start with an ASCII digit"
        ));
    }
    Ok(())
}

/// Deterministic canonical semantic tokenizer for `.wrela` spec packages:
/// - Strips `# ...` and `// ...` line comments (matching `wrela/GRAMMAR.md`) and all whitespace.
/// - Strips purely cosmetic `label "..."` metadata clauses (identifier `label` followed by string literal)
///   so comment, whitespace, and label edits preserve `semantic_digest` while changing `raw_source_digest`.
/// - Preserves every semantic token (keywords, identifiers, types, numbers, operators, strings) verbatim.
pub fn tokenize_canonical_spec_source(source_bytes: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let text = std::str::from_utf8(source_bytes)
        .map_err(|e| format!("spec package source is not valid UTF-8: {e}"))?;
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut raw_tokens: Vec<(bool, Vec<u8>)> = Vec::new(); // (is_string_literal, bytes)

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
                // Keep `..` range operator separate from preceding integer literal.
                if bytes[i] == b'.' && i + 1 < len && bytes[i + 1] == b'.' {
                    break;
                }
                i += 1;
            }
            raw_tokens.push((false, bytes[start..i].to_vec()));
            continue;
        }
        // Three-character operators first.
        if i + 2 < len && &bytes[i..i + 3] == b"<->" {
            raw_tokens.push((false, bytes[i..i + 3].to_vec()));
            i += 3;
            continue;
        }
        // Two-character operators / punctuation.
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

    // Strip purely cosmetic `label "..."` metadata pairs.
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

/// Computes the canonical semantic digest for a spec package, binding its normalized semantic
/// tokens and pinned direct dependency semantic digests (invariant under comments, whitespace,
/// `label "..."` metadata, and unrelated packages).
pub fn compute_spec_package_semantic_digest(
    source_bytes: &[u8],
    deps: &[SpecStdlibDepPin],
) -> Result<Digest, String> {
    let tokens = tokenize_canonical_spec_source(source_bytes)?;
    let mut sorted_deps = deps.to_vec();
    sorted_deps.sort_by(|a, b| a.package_name.cmp(&b.package_name));
    let mut h = Hasher::new();
    h.update_domain(SPEC_STDLIB_SEMANTIC_DOMAIN);
    h.update(&(sorted_deps.len() as u64).to_le_bytes());
    for dep in &sorted_deps {
        h.update_len_prefixed(dep.package_name.as_bytes());
        h.update_len_prefixed(dep.semantic_digest.as_bytes());
    }
    h.update(&(tokens.len() as u64).to_le_bytes());
    for tok in &tokens {
        h.update_len_prefixed(tok);
    }
    Ok(h.finalize())
}

/// Computes the canonical transitive import-closure semantic digest over `(package_name, semantic_digest)`
/// pairs ONLY (strictly excluding raw source digests, provenance, and unrelated packages).
pub fn compute_spec_closure_semantic_digest(entries: &[(&str, Digest)]) -> Digest {
    let mut sorted: Vec<(&str, Digest)> = entries.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    sorted.dedup_by(|a, b| a.0 == b.0);
    let mut h = Hasher::new();
    h.update_domain(SPEC_STDLIB_CLOSURE_DOMAIN);
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (name, dig) in sorted {
        h.update_len_prefixed(name.as_bytes());
        h.update_len_prefixed(dig.as_bytes());
    }
    h.finalize()
}

/// Keyed SHA-256 authentication tag proving official publisher authorization for `std` / `std.*`.
/// Uses standard HMAC-SHA256 construction (`H((K ^ opad) || H((K ^ ipad) || msg))`) in zero-dep Rust.
pub fn compute_official_auth_tag(
    key_bytes: &[u8],
    publisher_id: &str,
    package_name: &str,
    version: &str,
    raw_source_digest: Digest,
    semantic_digest: Digest,
) -> Digest {
    let mut key_block = [0u8; 64];
    if key_bytes.len() > 64 {
        let kh = sha256(key_bytes);
        key_block[..32].copy_from_slice(kh.as_bytes());
    } else {
        key_block[..key_bytes.len()].copy_from_slice(key_bytes);
    }
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= key_block[i];
        opad[i] ^= key_block[i];
    }
    let mut inner = Hasher::new();
    inner.update(&ipad);
    inner.update_domain(SPEC_STDLIB_OFFICIAL_AUTH_DOMAIN);
    inner.update_len_prefixed(publisher_id.as_bytes());
    inner.update_len_prefixed(package_name.as_bytes());
    inner.update_len_prefixed(version.as_bytes());
    inner.update_len_prefixed(raw_source_digest.as_bytes());
    inner.update_len_prefixed(semantic_digest.as_bytes());
    let inner_dig = inner.finalize();

    let mut outer = Hasher::new();
    outer.update(&opad);
    outer.update(inner_dig.as_bytes());
    outer.finalize()
}

/// Trusted policy naming which official publisher key fingerprints (`sha256(key_bytes)`) are
/// authorized to publish packages under the reserved `std` / `std.*` namespace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OfficialPublisherPolicy {
    pub schema_version: u64,
    pub publisher_id: String,
    pub authorized_key_sha256s: Vec<Digest>,
}

impl OfficialPublisherPolicy {
    pub fn to_json(&self) -> JsonValue {
        let mut keys = self.authorized_key_sha256s.clone();
        keys.sort();
        keys.dedup();
        JsonValue::object(vec![
            ("record_type", JsonValue::from("official_publisher_policy")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("publisher_id", JsonValue::from(self.publisher_id.as_str())),
            (
                "authorized_key_sha256s",
                JsonValue::Array(
                    keys.into_iter()
                        .map(|d| JsonValue::Str(d.to_hex()))
                        .collect(),
                ),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "official_publisher_policy" {
            return Err("not an official_publisher_policy".into());
        }
        let schema_version = v.req_u64("schema_version")?;
        if schema_version != 1 {
            return Err(format!(
                "unsupported official_publisher_policy schema_version {schema_version}"
            ));
        }
        let publisher_id = v.req_str("publisher_id")?.trim().to_string();
        if publisher_id.is_empty() {
            return Err("official_publisher_policy publisher_id must be non-empty".into());
        }
        let mut keys = Vec::new();
        for s in parse_str_vec(v, "authorized_key_sha256s")? {
            keys.push(Digest::from_hex(&s).map_err(|e| e.to_string())?);
        }
        if keys.is_empty() {
            return Err("official_publisher_policy must authorize at least one key SHA-256".into());
        }
        keys.sort();
        keys.dedup();
        Ok(Self {
            schema_version,
            publisher_id,
            authorized_key_sha256s: keys,
        })
    }

    pub fn authorize_key(&self, key_bytes: &[u8]) -> Result<Digest, String> {
        if key_bytes.is_empty() {
            return Err("official publisher key must be non-empty".into());
        }
        let fp = sha256(key_bytes);
        if !self.authorized_key_sha256s.contains(&fp) {
            return Err(format!(
                "publisher key fingerprint {fp} is not authorized by official publisher policy '{}'",
                self.publisher_id
            ));
        }
        Ok(fp)
    }

    pub fn verify_package_entry(&self, entry: &SpecStdlibPackageEntry) -> Result<(), String> {
        if !entry.official_namespace {
            return Ok(());
        }
        let auth = entry.provenance.official_auth.as_ref().ok_or_else(|| {
            format!(
                "official package '{}' missing official_auth attestation",
                entry.package_name
            )
        })?;
        if auth.publisher_id != self.publisher_id {
            return Err(format!(
                "official package '{}' publisher_id '{}' does not match trusted policy '{}'",
                entry.package_name, auth.publisher_id, self.publisher_id
            ));
        }
        if !self.authorized_key_sha256s.contains(&auth.key_sha256) {
            return Err(format!(
                "official package '{}' key fingerprint {} is not authorized by policy '{}'",
                entry.package_name, auth.key_sha256, self.publisher_id
            ));
        }
        Ok(())
    }
}

/// Pinned dependency edge inside `SpecStdlibPackageEntry`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecStdlibDepPin {
    pub package_name: String,
    pub version: String,
    pub semantic_digest: Digest,
}

impl SpecStdlibDepPin {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("package_name", JsonValue::from(self.package_name.as_str())),
            ("version", JsonValue::from(self.version.as_str())),
            (
                "semantic_digest",
                JsonValue::Str(self.semantic_digest.to_hex()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let package_name = v.req_str("package_name")?.to_string();
        let _ = validate_spec_package_name(&package_name)?;
        let version = v.req_str("version")?.to_string();
        validate_spec_version(&version)?;
        Ok(Self {
            package_name,
            version,
            semantic_digest: req_dig(v, "semantic_digest")?,
        })
    }
}

/// Cryptographic publisher attestation for official `std` / `std.*` packages.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OfficialPublisherAuth {
    pub publisher_id: String,
    pub key_sha256: Digest,
    pub auth_tag: Digest,
}

impl OfficialPublisherAuth {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("publisher_id", JsonValue::from(self.publisher_id.as_str())),
            ("key_sha256", JsonValue::Str(self.key_sha256.to_hex())),
            ("auth_tag", JsonValue::Str(self.auth_tag.to_hex())),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let publisher_id = v.req_str("publisher_id")?.trim().to_string();
        if publisher_id.is_empty() {
            return Err("official_auth.publisher_id must be non-empty".into());
        }
        Ok(Self {
            publisher_id,
            key_sha256: req_dig(v, "key_sha256")?,
            auth_tag: req_dig(v, "auth_tag")?,
        })
    }
}

/// Provenance metadata stored separately from `semantic_digest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecStdlibProvenance {
    pub author: String,
    pub origin: String,
    pub published_unix_secs: u64,
    pub official_auth: Option<OfficialPublisherAuth>,
}

impl SpecStdlibProvenance {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("author", JsonValue::from(self.author.as_str())),
            ("origin", JsonValue::from(self.origin.as_str())),
            (
                "published_unix_secs",
                JsonValue::Uint(self.published_unix_secs),
            ),
            (
                "official_auth",
                match &self.official_auth {
                    Some(a) => a.to_json(),
                    None => JsonValue::Null,
                },
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let official_auth = match v.get("official_auth") {
            None | Some(JsonValue::Null) => None,
            Some(obj) => Some(OfficialPublisherAuth::from_json(obj)?),
        };
        Ok(Self {
            author: v.req_str("author")?.to_string(),
            origin: v.req_str("origin")?.to_string(),
            published_unix_secs: v.req_u64("published_unix_secs")?,
            official_auth,
        })
    }
}

/// One curated or user-published `.wrela` spec package inside `SpecStdlibManifest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecStdlibPackageEntry {
    pub package_name: String,
    pub version: String,
    pub official_namespace: bool,
    pub raw_source_digest: Digest,
    pub semantic_digest: Digest,
    pub deps: Vec<SpecStdlibDepPin>,
    pub provenance: SpecStdlibProvenance,
}

impl SpecStdlibPackageEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut deps = self.deps.clone();
        deps.sort_by(|a, b| a.package_name.cmp(&b.package_name));
        JsonValue::object(vec![
            ("package_name", JsonValue::from(self.package_name.as_str())),
            ("version", JsonValue::from(self.version.as_str())),
            (
                "official_namespace",
                JsonValue::Bool(self.official_namespace),
            ),
            (
                "raw_source_digest",
                JsonValue::Str(self.raw_source_digest.to_hex()),
            ),
            (
                "semantic_digest",
                JsonValue::Str(self.semantic_digest.to_hex()),
            ),
            (
                "deps",
                JsonValue::Array(deps.iter().map(SpecStdlibDepPin::to_json).collect()),
            ),
            ("provenance", self.provenance.to_json()),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let package_name = v.req_str("package_name")?.to_string();
        let is_official = validate_spec_package_name(&package_name)?;
        let version = v.req_str("version")?.to_string();
        validate_spec_version(&version)?;
        let official_namespace = v.req_bool("official_namespace")?;
        if official_namespace != is_official {
            return Err(format!(
                "namespace mismatch for '{package_name}': official_namespace={official_namespace} violates std.* reservation"
            ));
        }
        let deps = v
            .req_array("deps")?
            .iter()
            .map(SpecStdlibDepPin::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let provenance = SpecStdlibProvenance::from_json(v.req_object("provenance")?)?;
        if official_namespace && provenance.official_auth.is_none() {
            return Err(format!(
                "official std.* package '{package_name}' missing provenance.official_auth"
            ));
        }
        if !official_namespace && provenance.official_auth.is_some() {
            return Err(format!(
                "non-official package '{package_name}' must not carry official_auth"
            ));
        }
        Ok(Self {
            package_name,
            version,
            official_namespace,
            raw_source_digest: req_dig(v, "raw_source_digest")?,
            semantic_digest: req_dig(v, "semantic_digest")?,
            deps,
            provenance,
        })
    }
}

/// Curated spec package manifest (`wrela.spec_stdlib_manifest.v1`, `.cas/heads/stdlib`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecStdlibManifest {
    pub schema_version: u64,
    pub schema_kind: String,
    pub packages: Vec<SpecStdlibPackageEntry>,
}

impl SpecStdlibManifest {
    pub fn new(packages: Vec<SpecStdlibPackageEntry>) -> Result<Self, String> {
        let m = Self {
            schema_version: SPEC_STDLIB_MANIFEST_SCHEMA_VERSION,
            schema_kind: SPEC_STDLIB_MANIFEST_SCHEMA_KIND.to_string(),
            packages,
        };
        m.validate_dag()?;
        Ok(m)
    }

    pub fn validate_dag(&self) -> Result<(), String> {
        if self.schema_version != SPEC_STDLIB_MANIFEST_SCHEMA_VERSION {
            return Err(format!(
                "unsupported SpecStdlibManifest schema_version {}",
                self.schema_version
            ));
        }
        if self.schema_kind != SPEC_STDLIB_MANIFEST_SCHEMA_KIND {
            return Err(format!(
                "unexpected SpecStdlibManifest schema_kind '{}' (expected '{SPEC_STDLIB_MANIFEST_SCHEMA_KIND}')",
                self.schema_kind
            ));
        }
        if self.packages.is_empty() {
            return Err("SpecStdlibManifest must contain at least one package".into());
        }
        let mut by_name: BTreeMap<&str, &SpecStdlibPackageEntry> = BTreeMap::new();
        for pkg in &self.packages {
            let is_official = validate_spec_package_name(&pkg.package_name)?;
            validate_spec_version(&pkg.version)?;
            if pkg.official_namespace != is_official {
                return Err(format!(
                    "package '{}' official_namespace={} disagrees with std.* policy",
                    pkg.package_name, pkg.official_namespace
                ));
            }
            if pkg.official_namespace && pkg.provenance.official_auth.is_none() {
                return Err(format!(
                    "official package '{}' missing official_auth attestation",
                    pkg.package_name
                ));
            }
            if !pkg.official_namespace && pkg.provenance.official_auth.is_some() {
                return Err(format!(
                    "non-official package '{}' must not carry official_auth attestation",
                    pkg.package_name
                ));
            }
            if by_name.insert(pkg.package_name.as_str(), pkg).is_some() {
                return Err(format!("duplicate spec package '{}'", pkg.package_name));
            }
        }
        // Check all dependency edges exist, have no duplicates, and match pinned version + semantic_digest.
        for pkg in &self.packages {
            let mut dep_seen = BTreeSet::new();
            for dep in &pkg.deps {
                if dep.package_name == pkg.package_name {
                    return Err(format!(
                        "cyclic spec stdlib dependency: '{}' depends on itself",
                        pkg.package_name
                    ));
                }
                if !dep_seen.insert(dep.package_name.as_str()) {
                    return Err(format!(
                        "duplicate dependency '{}' in spec package '{}'",
                        dep.package_name, pkg.package_name
                    ));
                }
                let Some(target) = by_name.get(dep.package_name.as_str()) else {
                    return Err(format!(
                        "spec package '{}' depends on missing package '{}'",
                        pkg.package_name, dep.package_name
                    ));
                };
                if dep.version != target.version {
                    return Err(format!(
                        "spec package '{}' pins '{}' version '{}' != '{}'",
                        pkg.package_name, dep.package_name, dep.version, target.version
                    ));
                }
                if dep.semantic_digest != target.semantic_digest {
                    return Err(format!(
                        "spec package '{}' pins '{}' semantic_digest {} != {}",
                        pkg.package_name,
                        dep.package_name,
                        dep.semantic_digest,
                        target.semantic_digest
                    ));
                }
            }
        }
        // Explicit 3-color DFS cycle detection (0=unvisited, 1=visiting, 2=done).
        let mut color: BTreeMap<&str, u8> = BTreeMap::new();
        fn dfs<'a>(
            name: &'a str,
            by_name: &BTreeMap<&'a str, &'a SpecStdlibPackageEntry>,
            color: &mut BTreeMap<&'a str, u8>,
        ) -> Result<(), String> {
            color.insert(name, 1);
            if let Some(pkg) = by_name.get(name) {
                for dep in &pkg.deps {
                    match color.get(dep.package_name.as_str()).copied().unwrap_or(0) {
                        1 => {
                            return Err(format!(
                                "cyclic spec stdlib dependency detected: '{name}' -> '{}'",
                                dep.package_name
                            ));
                        }
                        0 => dfs(dep.package_name.as_str(), by_name, color)?,
                        _ => {}
                    }
                }
            }
            color.insert(name, 2);
            Ok(())
        }
        for &name in by_name.keys() {
            if color.get(name).copied().unwrap_or(0) == 0 {
                dfs(name, &by_name, &mut color)?;
            }
        }
        Ok(())
    }

    pub fn get_package(&self, name: &str) -> Option<&SpecStdlibPackageEntry> {
        self.packages.iter().find(|p| p.package_name == name)
    }

    pub fn non_export_blob_digests(&self) -> Vec<Digest> {
        self.packages.iter().map(|p| p.raw_source_digest).collect()
    }

    /// Resolves the deterministic topological transitive closure of `requested` package names
    /// (dependencies strictly before dependents, ties broken lexicographically).
    pub fn resolve_transitive_names(&self, requested: &[&str]) -> Result<Vec<String>, String> {
        self.validate_dag()?;
        let by_name: BTreeMap<&str, &SpecStdlibPackageEntry> = self
            .packages
            .iter()
            .map(|p| (p.package_name.as_str(), p))
            .collect();
        let mut req_sorted: Vec<&str> = requested.to_vec();
        req_sorted.sort_unstable();
        req_sorted.dedup();
        if req_sorted.is_empty() {
            return Err("import closure resolution requires at least one package name".into());
        }
        let mut visited: BTreeSet<&str> = BTreeSet::new();
        let mut visiting: BTreeSet<&str> = BTreeSet::new();
        let mut ordered: Vec<String> = Vec::new();

        fn visit<'a>(
            name: &'a str,
            by_name: &BTreeMap<&'a str, &'a SpecStdlibPackageEntry>,
            visited: &mut BTreeSet<&'a str>,
            visiting: &mut BTreeSet<&'a str>,
            ordered: &mut Vec<String>,
        ) -> Result<(), String> {
            if visited.contains(name) {
                return Ok(());
            }
            if !visiting.insert(name) {
                return Err(format!("cyclic spec stdlib import involving '{name}'"));
            }
            let pkg = by_name
                .get(name)
                .ok_or_else(|| format!("unverified or missing spec stdlib package '{name}'"))?;
            let mut dep_names: Vec<&str> =
                pkg.deps.iter().map(|d| d.package_name.as_str()).collect();
            dep_names.sort_unstable();
            for dep in dep_names {
                visit(dep, by_name, visited, visiting, ordered)?;
            }
            visiting.remove(name);
            visited.insert(name);
            ordered.push(name.to_string());
            Ok(())
        }

        for r in req_sorted {
            visit(r, &by_name, &mut visited, &mut visiting, &mut ordered)?;
        }
        Ok(ordered)
    }

    pub fn to_json(&self) -> JsonValue {
        let mut pkgs = self.packages.clone();
        pkgs.sort_by(|a, b| a.package_name.cmp(&b.package_name));
        JsonValue::object(vec![
            ("record_type", JsonValue::from("spec_stdlib_manifest")),
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            (
                "packages",
                JsonValue::Array(pkgs.iter().map(SpecStdlibPackageEntry::to_json).collect()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "spec_stdlib_manifest" {
            return Err("not a spec_stdlib_manifest".into());
        }
        let schema_kind = v.req_str("schema_kind")?.to_string();
        let schema_version = v.req_u64("schema_version")?;
        let packages = v
            .req_array("packages")?
            .iter()
            .map(SpecStdlibPackageEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let m = Self {
            schema_version,
            schema_kind,
            packages,
        };
        m.validate_dag()?;
        Ok(m)
    }
}

/// Provenance metadata for `ProoflibManifest` (never affects `BehaviorId`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProoflibProvenance {
    pub label: String,
    pub spec_behavior_ids: Vec<BehaviorId>,
    pub mdl_before_total: u64,
    pub mdl_after_total: u64,
    pub mdl_saved_units: u64,
    pub migrated_from_legacy_receipt: Option<Digest>,
    pub migrated_from_legacy_manifest: Option<Digest>,
    pub migrated_from_legacy_record: Option<Digest>,
}

impl ProoflibProvenance {
    pub fn validate(&self) -> Result<(), String> {
        let present = usize::from(self.migrated_from_legacy_receipt.is_some())
            + usize::from(self.migrated_from_legacy_manifest.is_some())
            + usize::from(self.migrated_from_legacy_record.is_some());
        if present != 0 && present != 3 {
            return Err(
                "ProoflibProvenance migrated_from_legacy_{receipt,manifest,record} must be either all present or all absent"
                    .into(),
            );
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut bids = self.spec_behavior_ids.clone();
        bids.sort();
        bids.dedup();
        JsonValue::object(vec![
            ("label", JsonValue::from(self.label.as_str())),
            (
                "spec_behavior_ids",
                JsonValue::Array(
                    bids.into_iter()
                        .map(|b| JsonValue::Str(b.to_hex()))
                        .collect(),
                ),
            ),
            ("mdl_before_total", JsonValue::Uint(self.mdl_before_total)),
            ("mdl_after_total", JsonValue::Uint(self.mdl_after_total)),
            ("mdl_saved_units", JsonValue::Uint(self.mdl_saved_units)),
            (
                "migrated_from_legacy_receipt",
                jopt(self.migrated_from_legacy_receipt),
            ),
            (
                "migrated_from_legacy_manifest",
                jopt(self.migrated_from_legacy_manifest),
            ),
            (
                "migrated_from_legacy_record",
                jopt(self.migrated_from_legacy_record),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let spec_behavior_ids = parse_str_vec(v, "spec_behavior_ids")?
            .into_iter()
            .map(|s| BehaviorId::from_hex(&s).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let p = Self {
            label: v.req_str("label")?.to_string(),
            spec_behavior_ids,
            mdl_before_total: v.req_u64("mdl_before_total")?,
            mdl_after_total: v.req_u64("mdl_after_total")?,
            mdl_saved_units: v.req_u64("mdl_saved_units")?,
            migrated_from_legacy_receipt: opt_digest(v, "migrated_from_legacy_receipt")?,
            migrated_from_legacy_manifest: opt_digest(v, "migrated_from_legacy_manifest")?,
            migrated_from_legacy_record: opt_digest(v, "migrated_from_legacy_record")?,
        };
        p.validate()?;
        Ok(p)
    }
}

/// One verified Lean proof library module inside `ProoflibManifest`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProoflibModuleEntry {
    pub module_name: String,
    pub source_digest: Digest,
    pub olean_digest: Digest,
    pub export_digest: Digest,
    pub const_names: Vec<String>,
    pub deps: Vec<String>,
    pub library_size: u64,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
}

impl ProoflibModuleEntry {
    pub fn from_legacy(
        legacy: &StdlibModuleEntry,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        target_modules: Vec<String>,
    ) -> Self {
        Self {
            module_name: legacy.module_name.clone(),
            source_digest: legacy.source_digest,
            olean_digest: legacy.olean_digest,
            export_digest: legacy.export_digest,
            const_names: legacy.const_names.clone(),
            deps: legacy.deps.clone(),
            library_size: legacy.library_size,
            core_kernel_id,
            target_cone_id,
            target_modules,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let (mut cs, mut ds, mut tmods) = (
            self.const_names.clone(),
            self.deps.clone(),
            self.target_modules.clone(),
        );
        cs.sort();
        cs.dedup();
        ds.sort();
        ds.dedup();
        tmods.sort();
        tmods.dedup();
        JsonValue::object(vec![
            ("module_name", JsonValue::from(self.module_name.as_str())),
            ("source_digest", JsonValue::Str(self.source_digest.to_hex())),
            ("olean_digest", JsonValue::Str(self.olean_digest.to_hex())),
            ("export_digest", JsonValue::Str(self.export_digest.to_hex())),
            (
                "const_names",
                JsonValue::Array(cs.into_iter().map(JsonValue::Str).collect()),
            ),
            (
                "deps",
                JsonValue::Array(ds.into_iter().map(JsonValue::Str).collect()),
            ),
            ("library_size", JsonValue::Uint(self.library_size)),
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
                JsonValue::Array(tmods.into_iter().map(JsonValue::Str).collect()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let mut target_modules = parse_str_vec(v, "target_modules")?;
        target_modules.sort();
        target_modules.dedup();
        let entry = Self {
            module_name: v.req_str("module_name")?.to_string(),
            source_digest: req_dig(v, "source_digest")?,
            olean_digest: req_dig(v, "olean_digest")?,
            export_digest: req_dig(v, "export_digest")?,
            const_names: parse_str_vec(v, "const_names")?,
            deps: parse_str_vec(v, "deps")?,
            library_size: v.req_u64("library_size")?,
            core_kernel_id: CoreKernelId::new(req_dig(v, "core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
            target_modules,
        };
        for tm in &entry.target_modules {
            validate_target_module_name(tm).map_err(|e| e.to_string())?;
        }
        if entry.target_modules.is_empty() != entry.target_cone_id.is_empty() {
            return Err(format!(
                "ProoflibModuleEntry '{}' inconsistent target_modules vs target_cone_id",
                entry.module_name
            ));
        }
        Ok(entry)
    }
}

/// Open verified Lean proof library manifest (`wrela.prooflib_manifest.v1`, `.cas/heads/prooflib`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProoflibManifest {
    pub schema_version: u64,
    pub schema_kind: String,
    pub modules: Vec<ProoflibModuleEntry>,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub provenance: ProoflibProvenance,
}

impl ProoflibManifest {
    pub fn from_legacy(
        legacy: &StdlibManifest,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        target_modules: Vec<String>,
        legacy_receipt_id: Digest,
        legacy_manifest_digest: Digest,
        legacy_record_digest: Digest,
    ) -> Result<Self, String> {
        let mut tmods = target_modules;
        tmods.sort();
        tmods.dedup();
        let modules = legacy
            .modules
            .iter()
            .map(|m| {
                ProoflibModuleEntry::from_legacy(m, core_kernel_id, target_cone_id, tmods.clone())
            })
            .collect();
        let manifest = Self {
            schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
            schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.to_string(),
            modules,
            core_kernel_id,
            target_cone_id,
            target_modules: tmods,
            provenance: ProoflibProvenance {
                label: "migrated_from_legacy_stdlib".to_string(),
                spec_behavior_ids: legacy.spec_behavior_ids.clone(),
                mdl_before_total: legacy.mdl_before_total,
                mdl_after_total: legacy.mdl_after_total,
                mdl_saved_units: legacy.mdl_saved_units,
                migrated_from_legacy_receipt: Some(legacy_receipt_id),
                migrated_from_legacy_manifest: Some(legacy_manifest_digest),
                migrated_from_legacy_record: Some(legacy_record_digest),
            },
        };
        manifest.validate_dag()?;
        Ok(manifest)
    }

    pub fn validate_dag(&self) -> Result<(), String> {
        if self.schema_version != PROOFLIB_MANIFEST_SCHEMA_VERSION {
            return Err(format!(
                "unsupported ProoflibManifest schema_version {}",
                self.schema_version
            ));
        }
        if self.schema_kind != PROOFLIB_MANIFEST_SCHEMA_KIND {
            return Err(format!(
                "unexpected ProoflibManifest schema_kind '{}' (expected '{PROOFLIB_MANIFEST_SCHEMA_KIND}')",
                self.schema_kind
            ));
        }
        if self.modules.is_empty() {
            return Err("ProoflibManifest must contain at least one module".into());
        }
        for tm in &self.target_modules {
            validate_target_module_name(tm).map_err(|e| e.to_string())?;
        }
        if self.target_modules.is_empty() != self.target_cone_id.is_empty() {
            return Err("ProoflibManifest inconsistent target_modules vs target_cone_id".into());
        }
        self.provenance.validate()?;
        let mut seen = BTreeSet::new();
        for m in &self.modules {
            validate_stdlib_module_name(&m.module_name)?;
            for dep in &m.deps {
                if !seen.contains(dep.as_str()) {
                    return Err(format!(
                        "ProoflibManifest DAG violation: '{}' depends on '{dep}'",
                        m.module_name
                    ));
                }
            }
            if !seen.insert(m.module_name.as_str()) {
                return Err(format!("duplicate prooflib module '{}'", m.module_name));
            }
        }
        Ok(())
    }

    pub fn all_const_names(&self) -> Vec<String> {
        self.modules
            .iter()
            .flat_map(|m| m.const_names.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    pub fn non_export_blob_digests(&self) -> Vec<Digest> {
        let mut out: Vec<Digest> = self
            .modules
            .iter()
            .flat_map(|m| [m.source_digest, m.olean_digest])
            .collect();
        for opt in [
            self.provenance.migrated_from_legacy_receipt,
            self.provenance.migrated_from_legacy_manifest,
            self.provenance.migrated_from_legacy_record,
        ]
        .into_iter()
        .flatten()
        {
            out.push(opt);
        }
        out
    }

    pub fn export_blob_digests(&self) -> Vec<Digest> {
        self.modules.iter().map(|m| m.export_digest).collect()
    }

    pub fn to_json(&self) -> JsonValue {
        let mut tmods = self.target_modules.clone();
        tmods.sort();
        tmods.dedup();
        JsonValue::object(vec![
            ("record_type", JsonValue::from("prooflib_manifest")),
            ("schema_kind", JsonValue::from(self.schema_kind.as_str())),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            (
                "modules",
                JsonValue::Array(
                    self.modules
                        .iter()
                        .map(ProoflibModuleEntry::to_json)
                        .collect(),
                ),
            ),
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
                JsonValue::Array(tmods.into_iter().map(JsonValue::Str).collect()),
            ),
            ("provenance", self.provenance.to_json()),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        if v.req_str("record_type")? != "prooflib_manifest" {
            return Err("not a prooflib_manifest".into());
        }
        let schema_kind = v.req_str("schema_kind")?.to_string();
        let schema_version = v.req_u64("schema_version")?;
        let modules = v
            .req_array("modules")?
            .iter()
            .map(ProoflibModuleEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let mut target_modules = parse_str_vec(v, "target_modules")?;
        target_modules.sort();
        target_modules.dedup();
        let provenance = ProoflibProvenance::from_json(v.req_object("provenance")?)?;
        let m = Self {
            schema_version,
            schema_kind,
            modules,
            core_kernel_id: CoreKernelId::new(req_dig(v, "core_kernel_id")?),
            target_cone_id: TargetConeId::new(req_dig(v, "target_cone_id")?),
            target_modules,
            provenance,
        };
        m.validate_dag()?;
        Ok(m)
    }
}

/// Explicit phases of the crash-recoverable `.cas/heads/stdlib` -> `.cas/heads/prooflib` migration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MigrationPhase {
    ValidatedLegacy,
    ProoflibInstalled,
    LegacyRetired,
    Completed,
}

impl MigrationPhase {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ValidatedLegacy => "ValidatedLegacy",
            Self::ProoflibInstalled => "ProoflibInstalled",
            Self::LegacyRetired => "LegacyRetired",
            Self::Completed => "Completed",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim() {
            "ValidatedLegacy" => Ok(Self::ValidatedLegacy),
            "ProoflibInstalled" => Ok(Self::ProoflibInstalled),
            "LegacyRetired" => Ok(Self::LegacyRetired),
            "Completed" => Ok(Self::Completed),
            other => Err(format!("unknown MigrationPhase '{other}'")),
        }
    }
}

/// Atomic, fsynced, checksummed migration journal stored at `.cas/heads/.stdlib_migration.journal`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibMigrationJournal {
    pub schema_version: u64,
    pub phase: MigrationPhase,
    pub legacy_head_record_digest: Digest,
    pub legacy_receipt_id: Digest,
    pub legacy_manifest_digest: Digest,
    pub target_prooflib_manifest_digest: Digest,
    pub target_prooflib_receipt_id: Digest,
    pub target_prooflib_record_digest: Digest,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub started_unix_secs: u64,
    pub updated_unix_secs: u64,
    pub journal_sha256: Digest,
}

impl StdlibMigrationJournal {
    #[allow(clippy::too_many_arguments)]
    pub fn compute_checksum(
        schema_version: u64,
        phase: MigrationPhase,
        legacy_head_record_digest: Digest,
        legacy_receipt_id: Digest,
        legacy_manifest_digest: Digest,
        target_prooflib_manifest_digest: Digest,
        target_prooflib_receipt_id: Digest,
        target_prooflib_record_digest: Digest,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        started_unix_secs: u64,
        updated_unix_secs: u64,
    ) -> Digest {
        let mut h = Hasher::new();
        h.update_domain(MIGRATION_JOURNAL_DOMAIN);
        h.update(&schema_version.to_le_bytes());
        h.update_len_prefixed(phase.as_str().as_bytes());
        h.update(legacy_head_record_digest.as_bytes());
        h.update(legacy_receipt_id.as_bytes());
        h.update(legacy_manifest_digest.as_bytes());
        h.update(target_prooflib_manifest_digest.as_bytes());
        h.update(target_prooflib_receipt_id.as_bytes());
        h.update(target_prooflib_record_digest.as_bytes());
        h.update(core_kernel_id.0.as_bytes());
        h.update(target_cone_id.0.as_bytes());
        h.update(&started_unix_secs.to_le_bytes());
        h.update(&updated_unix_secs.to_le_bytes());
        h.finalize()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new(
        phase: MigrationPhase,
        legacy_head_record_digest: Digest,
        legacy_receipt_id: Digest,
        legacy_manifest_digest: Digest,
        target_prooflib_manifest_digest: Digest,
        target_prooflib_receipt_id: Digest,
        target_prooflib_record_digest: Digest,
        core_kernel_id: CoreKernelId,
        target_cone_id: TargetConeId,
        started_unix_secs: u64,
        updated_unix_secs: u64,
    ) -> Self {
        let schema_version = MIGRATION_JOURNAL_SCHEMA_VERSION;
        let journal_sha256 = Self::compute_checksum(
            schema_version,
            phase,
            legacy_head_record_digest,
            legacy_receipt_id,
            legacy_manifest_digest,
            target_prooflib_manifest_digest,
            target_prooflib_receipt_id,
            target_prooflib_record_digest,
            core_kernel_id,
            target_cone_id,
            started_unix_secs,
            updated_unix_secs,
        );
        Self {
            schema_version,
            phase,
            legacy_head_record_digest,
            legacy_receipt_id,
            legacy_manifest_digest,
            target_prooflib_manifest_digest,
            target_prooflib_receipt_id,
            target_prooflib_record_digest,
            core_kernel_id,
            target_cone_id,
            started_unix_secs,
            updated_unix_secs,
            journal_sha256,
        }
    }

    pub fn with_phase(&self, phase: MigrationPhase) -> Self {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(self.updated_unix_secs);
        Self::new(
            phase,
            self.legacy_head_record_digest,
            self.legacy_receipt_id,
            self.legacy_manifest_digest,
            self.target_prooflib_manifest_digest,
            self.target_prooflib_receipt_id,
            self.target_prooflib_record_digest,
            self.core_kernel_id,
            self.target_cone_id,
            self.started_unix_secs,
            now,
        )
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("record_type", JsonValue::from("stdlib_migration_journal")),
            ("schema_version", JsonValue::Uint(self.schema_version)),
            ("phase", JsonValue::from(self.phase.as_str())),
            (
                "legacy_head_record_digest",
                JsonValue::Str(self.legacy_head_record_digest.to_hex()),
            ),
            (
                "legacy_receipt_id",
                JsonValue::Str(self.legacy_receipt_id.to_hex()),
            ),
            (
                "legacy_manifest_digest",
                JsonValue::Str(self.legacy_manifest_digest.to_hex()),
            ),
            (
                "target_prooflib_manifest_digest",
                JsonValue::Str(self.target_prooflib_manifest_digest.to_hex()),
            ),
            (
                "target_prooflib_receipt_id",
                JsonValue::Str(self.target_prooflib_receipt_id.to_hex()),
            ),
            (
                "target_prooflib_record_digest",
                JsonValue::Str(self.target_prooflib_record_digest.to_hex()),
            ),
            (
                "core_kernel_id",
                JsonValue::Str(self.core_kernel_id.to_hex()),
            ),
            (
                "target_cone_id",
                JsonValue::Str(self.target_cone_id.to_hex()),
            ),
            ("started_unix_secs", JsonValue::Uint(self.started_unix_secs)),
            ("updated_unix_secs", JsonValue::Uint(self.updated_unix_secs)),
            (
                "journal_sha256",
                JsonValue::Str(self.journal_sha256.to_hex()),
            ),
        ])
    }

    pub fn parse_and_verify(bytes: &[u8], path: &Path) -> Result<Self, CasError> {
        let mk = |reason: String| CasError::CorruptHead {
            path: path.to_path_buf(),
            reason: format!("corrupt/tampered migration journal: {reason}"),
        };
        let text = std::str::from_utf8(bytes).map_err(|e| mk(e.to_string()))?;
        let v = parse_json(text).map_err(|e| mk(e.to_string()))?;
        if v.req_str("record_type").map_err(mk)? != "stdlib_migration_journal" {
            return Err(mk("record_type != stdlib_migration_journal".into()));
        }
        let schema_version = v.req_u64("schema_version").map_err(mk)?;
        if schema_version != MIGRATION_JOURNAL_SCHEMA_VERSION {
            return Err(mk(format!(
                "unsupported journal schema_version {schema_version}"
            )));
        }
        let phase = MigrationPhase::parse(v.req_str("phase").map_err(mk)?).map_err(mk)?;
        let legacy_head_record_digest = req_dig(&v, "legacy_head_record_digest").map_err(mk)?;
        let legacy_receipt_id = req_dig(&v, "legacy_receipt_id").map_err(mk)?;
        let legacy_manifest_digest = req_dig(&v, "legacy_manifest_digest").map_err(mk)?;
        let target_prooflib_manifest_digest =
            req_dig(&v, "target_prooflib_manifest_digest").map_err(mk)?;
        let target_prooflib_receipt_id = req_dig(&v, "target_prooflib_receipt_id").map_err(mk)?;
        let target_prooflib_record_digest =
            req_dig(&v, "target_prooflib_record_digest").map_err(mk)?;
        let core_kernel_id = CoreKernelId::new(req_dig(&v, "core_kernel_id").map_err(mk)?);
        let target_cone_id = TargetConeId::new(req_dig(&v, "target_cone_id").map_err(mk)?);
        let started_unix_secs = v.req_u64("started_unix_secs").map_err(mk)?;
        let updated_unix_secs = v.req_u64("updated_unix_secs").map_err(mk)?;
        let claimed = req_dig(&v, "journal_sha256").map_err(mk)?;
        let actual = Self::compute_checksum(
            schema_version,
            phase,
            legacy_head_record_digest,
            legacy_receipt_id,
            legacy_manifest_digest,
            target_prooflib_manifest_digest,
            target_prooflib_receipt_id,
            target_prooflib_record_digest,
            core_kernel_id,
            target_cone_id,
            started_unix_secs,
            updated_unix_secs,
        );
        if claimed != actual {
            return Err(mk(format!(
                "journal_sha256 mismatch (claimed {claimed}, actual {actual})"
            )));
        }
        Ok(Self {
            schema_version,
            phase,
            legacy_head_record_digest,
            legacy_receipt_id,
            legacy_manifest_digest,
            target_prooflib_manifest_digest,
            target_prooflib_receipt_id,
            target_prooflib_record_digest,
            core_kernel_id,
            target_cone_id,
            started_unix_secs,
            updated_unix_secs,
            journal_sha256: claimed,
        })
    }
}

/// Verified curated spec package resolved from `.cas/objects/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSpecStdlibPackage {
    pub entry: SpecStdlibPackageEntry,
    pub raw_source_bytes: Vec<u8>,
}

/// Resolved curated spec stdlib record from `.cas/heads/stdlib`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSpecStdlibRecord {
    pub record_digest: Digest,
    pub receipt_id: Digest,
    pub manifest_digest: Digest,
    pub lineage_len: usize,
    pub core_kernel_id: CoreKernelId,
    pub manifest: SpecStdlibManifest,
    pub packages: Vec<VerifiedSpecStdlibPackage>,
}

/// Result of deterministic transitive import-closure resolution over `.cas/heads/stdlib`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedSpecImportClosure {
    pub head_record_digest: Digest,
    pub manifest_digest: Digest,
    pub packages: Vec<VerifiedSpecStdlibPackage>,
    pub closure_semantic_digest: Digest,
    pub elapsed_us: u64,
}

/// One resolved, SHA-256 verified prooflib module from `.cas/objects/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedProoflibModule {
    pub entry: ProoflibModuleEntry,
    pub source_bytes: Vec<u8>,
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
}

/// Resolved verified prooflib DAG record from `.cas/heads/prooflib`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedProoflibRecord {
    pub record_digest: Digest,
    pub receipt_id: Digest,
    pub manifest_digest: Digest,
    pub lineage_len: usize,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub manifest: ProoflibManifest,
    pub modules: Vec<VerifiedProoflibModule>,
}

/// One resolved legacy stdlib module (explicit legacy verification / migration ONLY).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedLegacyStdlibModule {
    pub entry: StdlibModuleEntry,
    pub source_bytes: Vec<u8>,
    pub olean_bytes: Vec<u8>,
    pub export_bytes: Vec<u8>,
}

/// Resolved legacy proof-library record at `.cas/heads/stdlib` (explicit legacy inspection/migration only).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedLegacyStdlibRecord {
    pub record_digest: Digest,
    pub receipt_id: Digest,
    pub manifest_digest: Digest,
    pub lineage_len: usize,
    pub core_kernel_id: CoreKernelId,
    pub target_cone_id: TargetConeId,
    pub target_modules: Vec<String>,
    pub manifest: StdlibManifest,
    pub modules: Vec<VerifiedLegacyStdlibModule>,
}

/// Explicit classification of `.cas/heads/stdlib` & `.cas/heads/prooflib` state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StdlibHeadStatus {
    /// No `heads/stdlib` file present and no pending migration journal.
    Absent,
    /// Healthy curated spec stdlib head (`InstallKind::SpecStdlib`).
    CuratedSpecStdlib { record_digest: Digest },
    /// Unmigrated legacy proof library head (`InstallKind::Stdlib`) at `.cas/heads/stdlib`.
    LegacyProofHead {
        record_digest: Digest,
        receipt_id: Digest,
    },
    /// Interrupted migration journal present at `.cas/heads/.stdlib_migration.journal`.
    MigrationInProgress {
        phase: MigrationPhase,
        legacy_record_digest: Digest,
    },
}

#[cfg(test)]
mod px10_libraries_unit_tests {
    use super::*;

    #[test]
    fn canonical_tokenizer_strips_slash_slash_comments_including_quotes() {
        let bare = b"vocab Math { def add(x : U64, y : U64) -> U64 = x + y }";
        let with_comments = b"// line comment with \"unterminated quote and # hash\nvocab Math {\n  // another comment \"still fine\n  # hash comment\n  def add(x : U64, y : U64) -> U64 = x + y // trailing \"quote\n}\n";
        let d_bare = compute_spec_package_semantic_digest(bare, &[]).unwrap();
        let d_comm = compute_spec_package_semantic_digest(with_comments, &[]).unwrap();
        assert_eq!(
            d_bare, d_comm,
            "// comments must not affect semantic_digest"
        );

        // `//` inside a string literal is semantic content and MUST be preserved.
        let with_url = b"vocab U { def endpoint() -> Str = \"https://example.com\" }";
        let without_url = b"vocab U { def endpoint() -> Str = \"https:\" }";
        assert_ne!(
            compute_spec_package_semantic_digest(with_url, &[]).unwrap(),
            compute_spec_package_semantic_digest(without_url, &[]).unwrap()
        );
    }

    #[test]
    fn canonical_tokenizer_rejects_unterminated_escaped_quote_string_literal() {
        // `"abc\"` ends in `"` only because the quote was escaped!
        let bad_escaped = br#"vocab Bad { def s() -> Str = "abc\" }"#;
        let err = compute_spec_package_semantic_digest(bad_escaped, &[])
            .expect_err("unterminated escaped-quote string must be rejected");
        assert!(err.contains("unterminated string literal"), "got: {err}");

        // Exact EOF case: `"abc\"`
        let bad_eof = br#"vocab Bad { def s = "abc\""#;
        assert!(compute_spec_package_semantic_digest(bad_eof, &[]).is_err());

        // Trailing single backslash at EOF: `"abc\`
        let bad_backslash_eof = br#"vocab Bad { def s = "abc\"#.to_vec();
        assert!(compute_spec_package_semantic_digest(&bad_backslash_eof, &[]).is_err());

        // Valid escaped backslash followed by closing quote: `"abc\\"`
        let ok_escaped_bs = br#"vocab Good { def s = "abc\\" }"#;
        assert!(compute_spec_package_semantic_digest(ok_escaped_bs, &[]).is_ok());
    }

    #[test]
    fn canonical_tokenizer_distinguishes_iff_and_shift_operators() {
        let iff = b"vocab Ops { axiom a : p <-> q }";
        let split_iff = b"vocab Ops { axiom a : p < - > q }";
        let d_iff = compute_spec_package_semantic_digest(iff, &[]).unwrap();
        let d_split_iff = compute_spec_package_semantic_digest(split_iff, &[]).unwrap();
        assert_ne!(d_iff, d_split_iff, "<-> must be distinct from < - >");

        let shl = b"vocab Ops { def f(a : U64, b : U64) -> U64 = a << b }";
        let split_shl = b"vocab Ops { def f(a : U64, b : U64) -> U64 = a < < b }";
        assert_ne!(
            compute_spec_package_semantic_digest(shl, &[]).unwrap(),
            compute_spec_package_semantic_digest(split_shl, &[]).unwrap(),
            "<< must be distinct from < <"
        );

        let shr = b"vocab Ops { def f(a : U64, b : U64) -> U64 = a >> b }";
        let split_shr = b"vocab Ops { def f(a : U64, b : U64) -> U64 = a > > b }";
        assert_ne!(
            compute_spec_package_semantic_digest(shr, &[]).unwrap(),
            compute_spec_package_semantic_digest(split_shr, &[]).unwrap(),
            ">> must be distinct from > >"
        );
    }

    #[test]
    fn prooflib_provenance_enforces_all_or_none_legacy_migration_fields() {
        let d = sha256(b"legacy_dig");
        let kid = CoreKernelId::new(sha256(b"kid"));
        let make_prov =
            |r: Option<Digest>, m: Option<Digest>, rec: Option<Digest>| ProoflibProvenance {
                label: "p".into(),
                spec_behavior_ids: Vec::new(),
                mdl_before_total: 10,
                mdl_after_total: 5,
                mdl_saved_units: 5,
                migrated_from_legacy_receipt: r,
                migrated_from_legacy_manifest: m,
                migrated_from_legacy_record: rec,
            };
        let make_manifest = |prov: ProoflibProvenance| ProoflibManifest {
            schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
            schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.into(),
            modules: vec![ProoflibModuleEntry {
                module_name: "M".into(),
                source_digest: sha256(b"s"),
                olean_digest: sha256(b"o"),
                export_digest: sha256(b"e"),
                const_names: vec!["M.a".into()],
                deps: Vec::new(),
                library_size: 1,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
            }],
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            provenance: prov,
        };

        // All None and all Some are valid.
        let p_none = make_prov(None, None, None);
        assert!(ProoflibProvenance::from_json(&p_none.to_json()).is_ok());
        assert!(make_manifest(p_none).validate_dag().is_ok());

        let p_all = make_prov(Some(d), Some(d), Some(d));
        assert!(ProoflibProvenance::from_json(&p_all.to_json()).is_ok());
        assert!(make_manifest(p_all).validate_dag().is_ok());

        // All 6 partial combinations MUST be rejected by BOTH from_json and validate_dag!
        for (r, m, rec) in [
            (Some(d), None, None),
            (None, Some(d), None),
            (None, None, Some(d)),
            (Some(d), Some(d), None),
            (Some(d), None, Some(d)),
            (None, Some(d), Some(d)),
        ] {
            let p = make_prov(r, m, rec);
            assert!(
                ProoflibProvenance::from_json(&p.to_json()).is_err(),
                "partial provenance ({r:?}, {m:?}, {rec:?}) must fail from_json"
            );
            assert!(
                make_manifest(p).validate_dag().is_err(),
                "partial provenance ({r:?}, {m:?}, {rec:?}) must fail validate_dag"
            );
        }
    }
}
