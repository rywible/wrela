//! Core #3 `secret` field detection and scrubbing (`SecretScrubber`).
//!
//! Ensures that any state word or handler argument declared `secret` in `.wrela`
//! source OR explicitly named via `--secret-fields <idx_csv>` is redacted to
//! `"[REDACTED_SECRET]"` BEFORE any telemetry byte touches disk (`runs/`,
//! `metrics.zst`, `shadow_diffs.zst`, `replays/<sha256>`) or remote sink exports.

use std::collections::{BTreeMap, BTreeSet};

use wrela_gate::json::JsonValue;
use wrela_spec::{CheckedSpec, HandlerMeta, LoweredSpec, StateFieldMeta, TopItem};

/// Canonical redaction marker substituted for every scrubbed Core #3 `secret` value.
pub const REDACTED_SECRET_MARKER: &str = "[REDACTED_SECRET]";

/// Parses a `--secret-fields <idx_csv>` argument (e.g. `"1,3,4"`) into sorted unique
/// flattened state word indices.
pub fn parse_secret_fields_csv(raw: &str) -> Result<Vec<usize>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("--secret-fields value must not be empty".to_string());
    }
    let mut set = BTreeSet::new();
    for part in trimmed.split(',') {
        let tok = part.trim();
        if tok.is_empty() {
            return Err(format!("empty index in --secret-fields '{raw}'"));
        }
        let idx = tok.parse::<usize>().map_err(|e| {
            format!("invalid state word index '{tok}' in --secret-fields '{raw}': {e}")
        })?;
        set.insert(idx);
    }
    Ok(set.into_iter().collect())
}

/// Automatic and explicit Core #3 `secret` redactor applied before telemetry serialization.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SecretScrubber {
    word_indices: BTreeSet<usize>,
    field_names: BTreeSet<String>,
    field_names_lower: BTreeSet<String>,
    handler_args: BTreeSet<(u64, usize)>,
    handler_name_args: BTreeSet<(String, usize)>,
}

impl SecretScrubber {
    pub fn new() -> Self {
        Self::default()
    }

    /// Constructs a scrubber from explicit flattened state word indices.
    pub fn from_indices(indices: impl IntoIterator<Item = usize>) -> Self {
        let mut s = Self::new();
        s.add_word_indices(indices);
        s
    }

    /// Constructs a scrubber by parsing `--secret-fields <idx_csv>`.
    pub fn from_indices_csv(csv: &str) -> Result<Self, String> {
        let indices = parse_secret_fields_csv(csv)?;
        Ok(Self::from_indices(indices))
    }

    /// Automatically detects `secret`-declared state fields (`state ... secret`) and
    /// `secret`-declared handler arguments (`on h(..., x : T secret)` / `expose on ...`)
    /// from raw `.wrela` source text, mapping them onto the lowered `StateFieldMeta` word
    /// spans and `HandlerMeta` command IDs + handler names.
    pub fn from_wrela_source(
        source: &str,
        fields: &[StateFieldMeta],
        handlers: &[HandlerMeta],
    ) -> Self {
        let mut s = Self::new();
        s.add_from_wrela_source(source, fields, handlers);
        s
    }

    /// Automatically populates a scrubber from a checked specification (`v3_meta`, parsed AST,
    /// built-in secret state field names, `LoweredComposeSpec::exposed_handlers` `arg_map`
    /// propagation, and optional raw `.wrela` source text).
    pub fn from_checked_spec(checked: &CheckedSpec, source: Option<&str>) -> Self {
        let mut s = Self::new();
        s.add_from_checked_spec(checked, source);
        s
    }

    /// Marks one flattened state word index as secret.
    pub fn add_word_index(&mut self, idx: usize) {
        self.word_indices.insert(idx);
    }

    /// Marks multiple flattened state word indices as secret.
    pub fn add_word_indices(&mut self, indices: impl IntoIterator<Item = usize>) {
        self.word_indices.extend(indices);
    }

    /// Marks a field name as secret for structured JSON key redaction.
    pub fn add_field_name(&mut self, name: impl Into<String>) {
        let owned = name.into();
        if owned.is_empty() {
            return;
        }
        let lower = owned.to_ascii_lowercase();
        let stripped = strip_brackets_from_path(&lower);
        if !stripped.is_empty() {
            self.field_names_lower.insert(stripped);
        }
        self.field_names_lower.insert(lower);
        self.field_names.insert(owned);
    }

    /// Marks all word indices spanned by `field` (`offset..offset + word_count`) AND its name.
    pub fn add_field_meta(&mut self, field: &StateFieldMeta) {
        for idx in field.offset..field.offset.saturating_add(field.word_count) {
            self.word_indices.insert(idx);
        }
        self.add_field_name(field.name.clone());
    }

    /// Marks one handler argument `(cmd_id, arg_index)` as secret.
    pub fn add_handler_arg(&mut self, cmd_id: u64, arg_idx: usize) {
        self.handler_args.insert((cmd_id, arg_idx));
    }

    /// Marks one handler argument `(handler_name, arg_index)` as secret so shadow specs with
    /// distinct `cmd_id`s for the same handler name still scrub arguments reliably.
    pub fn add_handler_name_arg(&mut self, handler_name: impl Into<String>, arg_idx: usize) {
        let owned = handler_name.into();
        if owned.is_empty() {
            return;
        }
        self.handler_name_args.insert((owned, arg_idx));
    }

    /// Populates secret state word indices, field names, and handler arguments from a
    /// `CheckedSpec` (`v3_meta`, `ast`, built-in secret field names, `LoweredComposeSpec`
    /// `exposed_handlers` `arg_map` propagation, and optional raw `.wrela` source).
    pub fn add_from_checked_spec(&mut self, checked: &CheckedSpec, source: Option<&str>) {
        let fields = checked.state_fields();
        let handlers = checked.handlers();

        // 1. Apply verified `v3_meta` secret metadata directly.
        self.add_word_indices(checked.v3_meta.secret_word_indices.iter().copied());
        for fname in &checked.v3_meta.secret_fields {
            self.add_field_name(fname.clone());
        }

        // 2. Collect secret state fields and handler parameters directly from `checked.ast`.
        let mut child_handler_secrets: Vec<(Option<String>, String, usize)> = Vec::new();
        let mut ast_aliases: BTreeMap<String, String> = BTreeMap::new();
        let mut ast_state_fields: Vec<(Option<String>, String)> = Vec::new();
        let mut ast_exposed_args: Vec<(String, usize)> = Vec::new();

        for item in &checked.ast.items {
            match item {
                TopItem::Machine(m) => {
                    for st in &m.states {
                        if st.ty.node.is_secret() {
                            ast_state_fields.push((Some(m.name.node.clone()), st.name.node.clone()));
                        }
                    }
                    for h in &m.handlers {
                        for (arg_idx, p) in h.params.iter().enumerate() {
                            if p.ty.node.is_secret() {
                                child_handler_secrets.push((
                                    Some(m.name.node.clone()),
                                    h.name.node.clone(),
                                    arg_idx,
                                ));
                            }
                        }
                    }
                }
                TopItem::Compose(c) => {
                    for u in &c.uses {
                        ast_aliases.insert(u.alias.node.clone(), u.machine.node.clone());
                    }
                    for eh in &c.exposed_handlers {
                        for (arg_idx, p) in eh.params.iter().enumerate() {
                            if p.ty.node.is_secret() {
                                ast_exposed_args.push((eh.name.node.clone(), arg_idx));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        self.apply_detected_state_fields(&ast_state_fields, &ast_aliases, fields);

        // Apply AST handler secrets for standalone machines and direct `expose on` params.
        if ast_aliases.is_empty() {
            for (_, hname, arg_idx) in &child_handler_secrets {
                self.mark_matching_handlers(handlers, None, hname, *arg_idx, &ast_aliases);
            }
        }
        for (hname, arg_idx) in &ast_exposed_args {
            self.mark_matching_handlers(handlers, None, hname, *arg_idx, &ast_aliases);
        }

        // 3. Scan optional raw `.wrela` source (e.g. v3-annotated source or CAS `spec_digest`).
        if let Some(src) = source {
            let detected = detect_secrets_in_wrela_source(src);
            self.apply_detected(&detected, fields, handlers);
            child_handler_secrets.extend(detected.handler_args);
        }

        // 4. Propagate child machine secret parameters through `LoweredComposeSpec::exposed_handlers` `arg_map`.
        if let LoweredSpec::Compose(ref comp) = checked.lowered {
            for eh in &comp.exposed_handlers {
                let Some(child_machine) = comp.children.get(eh.dst_child) else {
                    continue;
                };
                let Some(child_handler) = child_machine
                    .handler_metas
                    .iter()
                    .find(|h| h.cmd_id == eh.dst_cmd_id)
                else {
                    continue;
                };
                for (child_arg_idx, &ext_arg_idx) in eh.arg_map.iter().enumerate() {
                    let is_child_secret = child_handler_secrets.iter().any(|(m_opt, hname, aidx)| {
                        *hname == child_handler.name
                            && *aidx == child_arg_idx
                            && m_opt.as_deref().is_none_or(|m| m == child_machine.name)
                    });
                    if is_child_secret {
                        self.add_handler_arg(eh.cmd_id, ext_arg_idx);
                        self.add_handler_name_arg(&eh.name, ext_arg_idx);
                    }
                }
            }
        }

        // 5. Mark any `StateFieldMeta` whose name matches `is_builtin_secret_key` (or any
        //    already-registered secret field name, including `v3_meta.secret_fields`).
        for f in fields {
            if self.is_secret_field_name(&f.name) {
                self.add_field_meta(f);
            }
        }
    }

    /// Scans raw `.wrela` source for `state ... secret` declarations and `on` / `expose on`
    /// secret parameters (including multi-line declarations and `async compose`), adding every
    /// matching state word span, field name, and handler argument.
    pub fn add_from_wrela_source(
        &mut self,
        source: &str,
        fields: &[StateFieldMeta],
        handlers: &[HandlerMeta],
    ) {
        let detected = detect_secrets_in_wrela_source(source);
        self.apply_detected(&detected, fields, handlers);
    }

    fn apply_detected(
        &mut self,
        detected: &DetectedWrelaSecrets,
        fields: &[StateFieldMeta],
        handlers: &[HandlerMeta],
    ) {
        self.apply_detected_state_fields(&detected.state_fields, &detected.compose_aliases, fields);

        let has_compose = !detected.compose_aliases.is_empty() || !detected.expose_forwardings.is_empty();
        for (machine_opt, handler_name, arg_idx) in &detected.handler_args {
            if has_compose && machine_opt.is_some() {
                // Inside a compose file, child machine handler secrets are propagated onto
                // exposed handlers via `expose_forwardings` / `arg_map`, or match dotted
                // `<alias>.<handler>` names if exposed directly.
                self.mark_matching_handlers(
                    handlers,
                    machine_opt.as_deref(),
                    handler_name,
                    *arg_idx,
                    &detected.compose_aliases,
                );
            } else {
                self.mark_matching_handlers(
                    handlers,
                    None,
                    handler_name,
                    *arg_idx,
                    &detected.compose_aliases,
                );
            }
        }
    }

    fn apply_detected_state_fields(
        &mut self,
        state_fields: &[(Option<String>, String)],
        compose_aliases: &BTreeMap<String, String>,
        fields: &[StateFieldMeta],
    ) {
        for (machine_opt, field_name) in state_fields {
            self.add_field_name(field_name.clone());
            // Match exact field name or compose-flattened `<alias>.<field_name>`.
            for f in fields {
                if f.name == *field_name {
                    self.add_field_meta(f);
                    continue;
                }
                if let Some((alias, leaf)) = f.name.rsplit_once('.')
                    && leaf == field_name
                {
                    let alias_matches = match machine_opt {
                        Some(mname) => compose_aliases
                            .get(alias)
                            .is_none_or(|mapped| mapped == mname),
                        None => true,
                    };
                    if alias_matches {
                        self.add_field_meta(f);
                    }
                }
            }
        }
    }

    fn mark_matching_handlers(
        &mut self,
        handlers: &[HandlerMeta],
        machine_opt: Option<&str>,
        handler_name: &str,
        arg_idx: usize,
        compose_aliases: &BTreeMap<String, String>,
    ) {
        for h in handlers {
            let matched = match machine_opt {
                None => {
                    h.name == handler_name
                        || h.name
                            .rsplit_once('.')
                            .is_some_and(|(_, leaf)| leaf == handler_name)
                }
                Some(mname) => {
                    if let Some((alias, leaf)) = h.name.rsplit_once('.') {
                        leaf == handler_name
                            && compose_aliases
                                .get(alias)
                                .is_none_or(|mapped| mapped == mname)
                    } else {
                        false
                    }
                }
            };
            if matched {
                self.add_handler_arg(h.cmd_id, arg_idx);
                self.add_handler_name_arg(&h.name, arg_idx);
            }
        }
    }

    /// Returns the union of two scrubbers so diffing primary and shadow never leaks a word
    /// or handler argument marked secret in either spec.
    pub fn merge(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.word_indices.extend(other.word_indices.iter().copied());
        out.field_names.extend(other.field_names.iter().cloned());
        out.field_names_lower
            .extend(other.field_names_lower.iter().cloned());
        out.handler_args.extend(other.handler_args.iter().copied());
        out.handler_name_args
            .extend(other.handler_name_args.iter().cloned());
        out
    }

    pub fn is_empty(&self) -> bool {
        self.word_indices.is_empty()
            && self.field_names.is_empty()
            && self.handler_args.is_empty()
            && self.handler_name_args.is_empty()
    }

    pub fn is_secret_word(&self, idx: usize) -> bool {
        self.word_indices.contains(&idx)
    }

    pub fn is_secret_handler_arg(&self, cmd_id: u64, arg_idx: usize) -> bool {
        self.handler_args.contains(&(cmd_id, arg_idx))
    }

    pub fn is_secret_handler_name_arg(&self, handler_name: &str, arg_idx: usize) -> bool {
        if self
            .handler_name_args
            .iter()
            .any(|(name, idx)| *idx == arg_idx && name == handler_name)
        {
            return true;
        }
        if let Some((_, leaf)) = handler_name.rsplit_once('.')
            && self
                .handler_name_args
                .iter()
                .any(|(name, idx)| *idx == arg_idx && name == leaf)
        {
            return true;
        }
        false
    }

    /// Checks whether argument `arg_idx` is secret for either numeric `cmd_id` OR `handler_name`.
    pub fn is_secret_handler_arg_for(
        &self,
        cmd_id: u64,
        handler_name: &str,
        arg_idx: usize,
    ) -> bool {
        self.is_secret_handler_arg(cmd_id, arg_idx)
            || self.is_secret_handler_name_arg(handler_name, arg_idx)
    }

    pub fn is_secret_field_name(&self, name: &str) -> bool {
        let lower = name.to_ascii_lowercase();
        let stripped = strip_brackets_from_path(&lower);
        if is_builtin_secret_key(&lower)
            || is_builtin_secret_key(&stripped)
            || self.field_names_lower.contains(&lower)
            || self.field_names_lower.contains(&stripped)
        {
            return true;
        }
        if let Some((_, leaf)) = stripped.rsplit_once('.')
            && (is_builtin_secret_key(leaf) || self.field_names_lower.contains(leaf))
        {
            return true;
        }
        false
    }

    pub fn secret_word_indices(&self) -> Vec<usize> {
        self.word_indices.iter().copied().collect()
    }

    pub fn secret_field_names(&self) -> Vec<String> {
        self.field_names.iter().cloned().collect()
    }

    pub fn secret_handler_args(&self) -> Vec<(u64, usize)> {
        self.handler_args.iter().copied().collect()
    }

    pub fn secret_handler_name_args(&self) -> Vec<(String, usize)> {
        self.handler_name_args.iter().cloned().collect()
    }

    /// Serializes a state word slice to a JSON array, substituting `"[REDACTED_SECRET]"`
    /// at every secret word index BEFORE any byte is emitted.
    pub fn scrub_state_slice(&self, state: &[u64]) -> JsonValue {
        JsonValue::Array(
            state
                .iter()
                .enumerate()
                .map(|(idx, &w)| {
                    if self.is_secret_word(idx) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(w)
                    }
                })
                .collect(),
        )
    }

    /// Serializes event arguments `[a0, a1, a2]` (truncated to `arity.min(3)`) with any
    /// secret handler argument replaced by `"[REDACTED_SECRET]"`.
    pub fn scrub_event_args(&self, cmd_id: u64, args: &[u64; 3], arity: usize) -> JsonValue {
        let count = arity.min(3);
        JsonValue::Array(
            args[..count]
                .iter()
                .enumerate()
                .map(|(idx, &v)| {
                    if self.is_secret_handler_arg(cmd_id, idx) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(v)
                    }
                })
                .collect(),
        )
    }

    /// Serializes event arguments `[a0, a1, a2]` (truncated to `arity.min(3)`) scrubbing any
    /// argument marked secret by either `cmd_id` OR `handler_name`.
    pub fn scrub_event_args_for_handler(
        &self,
        cmd_id: u64,
        handler_name: &str,
        args: &[u64; 3],
        arity: usize,
    ) -> JsonValue {
        let count = arity.min(3);
        JsonValue::Array(
            args[..count]
                .iter()
                .enumerate()
                .map(|(idx, &v)| {
                    if self.is_secret_handler_arg_for(cmd_id, handler_name, idx) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(v)
                    }
                })
                .collect(),
        )
    }

    /// Returns sorted argument indices in `0..arity.min(3)` that are scrubbed for `(cmd_id, handler_name)`.
    pub fn redacted_arg_indices_for_handler(
        &self,
        cmd_id: u64,
        handler_name: &str,
        arity: usize,
    ) -> Vec<usize> {
        let count = arity.min(3);
        (0..count)
            .filter(|&idx| self.is_secret_handler_arg_for(cmd_id, handler_name, idx))
            .collect()
    }

    /// Recursively scrubs any JSON object key matching built-in credential/secret patterns
    /// OR registered Core #3 secret field names to `"[REDACTED_SECRET]"`.
    pub fn scrub_json(&self, val: &JsonValue) -> JsonValue {
        match val {
            JsonValue::Array(items) => {
                JsonValue::Array(items.iter().map(|it| self.scrub_json(it)).collect())
            }
            JsonValue::Object(entries) => JsonValue::Object(
                entries
                    .iter()
                    .map(|(k, v)| {
                        if self.is_secret_field_name(k) {
                            (k.clone(), JsonValue::from(REDACTED_SECRET_MARKER))
                        } else {
                            (k.clone(), self.scrub_json(v))
                        }
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
}

/// Strips `[...]` array index suffixes from every segment of a field path (e.g. `"keys[0]"` ->
/// `"keys"`, `"auth.secret_key[1]"` -> `"auth.secret_key"`).
fn strip_brackets_from_path(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_bracket = false;
    for ch in s.chars() {
        match ch {
            '[' => in_bracket = true,
            ']' => in_bracket = false,
            _ if !in_bracket => out.push(ch),
            _ => {}
        }
    }
    out
}

pub(crate) fn is_builtin_secret_key(lower: &str) -> bool {
    lower == "secret"
        || lower.starts_with("secret_")
        || lower.ends_with("_secret")
        || lower == "password"
        || lower.ends_with("_password")
        || lower == "token"
        || lower.ends_with("_token")
        || lower.starts_with("auth_")
}

#[derive(Debug, Clone)]
struct ExposeForwarding {
    ext_name: String,
    ext_param_names: Vec<Option<String>>,
    dst_alias: String,
    dst_handler: String,
    dst_args: Vec<String>,
}

#[derive(Debug, Default)]
struct DetectedWrelaSecrets {
    /// `(enclosing_machine_name, state_field_name)` pairs for every `state ... secret` declaration.
    state_fields: Vec<(Option<String>, String)>,
    /// `(enclosing_machine_name, handler_name, arg_index)` pairs for `on` / `expose on` secret params.
    handler_args: Vec<(Option<String>, String, usize)>,
    /// `alias -> machine_name` mappings extracted from `compose` `use alias : Machine` declarations.
    compose_aliases: BTreeMap<String, String>,
    /// `expose on <ext>(...) -> <alias>.<handler>(...)` forwarding clauses in `compose`.
    expose_forwardings: Vec<ExposeForwarding>,
}

/// Strips `//`, `#`, `/* ... */` comments and string literal interiors from `.wrela` source
/// while preserving line breaks and NEVER slicing inside a multi-byte UTF-8 character.
fn strip_wrela_comments_and_strings(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            out.push(' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    if bytes[i + 1] == b'\n' {
                        out.push('\n');
                        i += 2;
                    } else if bytes[i + 1].is_ascii() {
                        i += 2;
                    } else if let Some(ch) = source[i + 1..].chars().next() {
                        i += 1 + ch.len_utf8();
                    } else {
                        i += 1;
                    }
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            out.push(' ');
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'#' {
            out.push(' ');
            i += 1;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            out.push(' ');
            i += 2;
            while i < bytes.len() {
                if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    break;
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if let Some(ch) = source[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ScanToken {
    Ident(String),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    Colon,
    Comma,
    Dot,
    Arrow,
    Eq,
    Semicolon,
    Other,
}

fn tokenize_for_secret_scan(cleaned: &str) -> Vec<ScanToken> {
    let bytes = cleaned.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(ScanToken::Ident(cleaned[start..i].to_string()));
            continue;
        }
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'>' {
            out.push(ScanToken::Arrow);
            i += 2;
            continue;
        }
        let tok = match b {
            b'{' => {
                i += 1;
                ScanToken::LBrace
            }
            b'}' => {
                i += 1;
                ScanToken::RBrace
            }
            b'(' => {
                i += 1;
                ScanToken::LParen
            }
            b')' => {
                i += 1;
                ScanToken::RParen
            }
            b'[' => {
                i += 1;
                ScanToken::LBracket
            }
            b']' => {
                i += 1;
                ScanToken::RBracket
            }
            b'<' => {
                i += 1;
                ScanToken::LAngle
            }
            b'>' => {
                i += 1;
                ScanToken::RAngle
            }
            b':' => {
                i += 1;
                ScanToken::Colon
            }
            b',' => {
                i += 1;
                ScanToken::Comma
            }
            b'.' => {
                i += 1;
                ScanToken::Dot
            }
            b'=' => {
                i += 1;
                ScanToken::Eq
            }
            b';' => {
                i += 1;
                ScanToken::Semicolon
            }
            _ => {
                if let Some(ch) = cleaned[i..].chars().next() {
                    i += ch.len_utf8();
                } else {
                    break;
                }
                ScanToken::Other
            }
        };
        out.push(tok);
    }
    out
}

fn is_decl_boundary_keyword(kw: &str) -> bool {
    matches!(
        kw,
        "state"
            | "effect"
            | "invariant"
            | "on"
            | "budget"
            | "expose"
            | "use"
            | "route"
            | "machine"
            | "compose"
            | "async"
            | "deploy"
            | "extern"
            | "stream"
            | "spec"
            | "relate"
            | "protocol"
            | "crn"
            | "vocab"
            | "struct"
            | "enum"
            | "def"
            | "inductive"
            | "param"
            | "import"
            | "principal"
            | "stratified"
            | "hyperproperty"
            | "critic"
            | "channel"
            | "spawn"
            | "require"
            | "ensure"
    )
}

/// Parses a parenthesized parameter list starting at `open_paren_idx` (which MUST point to
/// `ScanToken::LParen`). Returns `(next_idx_after_rparen, param_token_slices)`.
fn parse_paren_param_slices(
    tokens: &[ScanToken],
    open_paren_idx: usize,
) -> Option<(usize, Vec<&[ScanToken]>)> {
    if tokens.get(open_paren_idx) != Some(&ScanToken::LParen) {
        return None;
    }
    let mut depth_paren = 1usize;
    let mut depth_bracket = 0usize;
    let mut depth_angle = 0usize;
    let mut cur_start = open_paren_idx + 1;
    let mut slices = Vec::new();
    let mut i = open_paren_idx + 1;

    while i < tokens.len() {
        match &tokens[i] {
            ScanToken::LParen => depth_paren += 1,
            ScanToken::RParen => {
                depth_paren -= 1;
                if depth_paren == 0 {
                    if cur_start < i {
                        slices.push(&tokens[cur_start..i]);
                    }
                    return Some((i + 1, slices));
                }
            }
            ScanToken::LBracket => depth_bracket += 1,
            ScanToken::RBracket => depth_bracket = depth_bracket.saturating_sub(1),
            ScanToken::LAngle => depth_angle += 1,
            ScanToken::RAngle => depth_angle = depth_angle.saturating_sub(1),
            ScanToken::Comma
                if depth_paren == 1 && depth_bracket == 0 && depth_angle == 0 =>
            {
                slices.push(&tokens[cur_start..i]);
                cur_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn param_slice_name(slice: &[ScanToken]) -> Option<String> {
    for tok in slice {
        match tok {
            ScanToken::Colon => break,
            ScanToken::Ident(name) => return Some(name.clone()),
            _ => {}
        }
    }
    None
}

fn param_slice_is_secret(slice: &[ScanToken]) -> bool {
    slice
        .iter()
        .any(|t| matches!(t, ScanToken::Ident(kw) if kw == "secret"))
}

fn detect_secrets_in_wrela_source(source: &str) -> DetectedWrelaSecrets {
    let cleaned = strip_wrela_comments_and_strings(source);
    let tokens = tokenize_for_secret_scan(&cleaned);
    let mut detected = DetectedWrelaSecrets::default();
    let mut current_machine: Option<String> = None;
    let mut in_compose = false;
    let mut brace_depth: usize = 0;

    let mut i = 0usize;
    while i < tokens.len() {
        match &tokens[i] {
            ScanToken::LBrace => {
                brace_depth += 1;
                i += 1;
            }
            ScanToken::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                if brace_depth == 0 {
                    current_machine = None;
                    in_compose = false;
                }
                i += 1;
            }
            ScanToken::Ident(kw) if brace_depth == 0 && kw == "machine" => {
                if let Some(ScanToken::Ident(mname)) = tokens.get(i + 1) {
                    current_machine = Some(mname.clone());
                    in_compose = false;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            // Matches both `compose Foo { ... }` and `async compose Foo { ... }` at `brace_depth == 0`.
            ScanToken::Ident(kw) if brace_depth == 0 && kw == "compose" => {
                current_machine = None;
                in_compose = true;
                i += 1;
            }
            // Compose `use alias : MachineName` (possibly spanning multiple lines).
            ScanToken::Ident(kw) if in_compose && brace_depth == 1 && kw == "use" => {
                if let (
                    Some(ScanToken::Ident(alias)),
                    Some(ScanToken::Colon),
                    Some(ScanToken::Ident(mname)),
                ) = (tokens.get(i + 1), tokens.get(i + 2), tokens.get(i + 3))
                {
                    detected
                        .compose_aliases
                        .insert(alias.clone(), mname.clone());
                    i += 4;
                } else {
                    i += 1;
                }
            }
            // Compose `expose on <ext_name>(<params...>) -> <dst_alias>.<dst_handler>(<dst_args...>)`
            ScanToken::Ident(kw) if in_compose && brace_depth == 1 && kw == "expose" => {
                if let (
                    Some(ScanToken::Ident(on_kw)),
                    Some(ScanToken::Ident(ext_name)),
                    Some(ScanToken::LParen),
                ) = (tokens.get(i + 1), tokens.get(i + 2), tokens.get(i + 3))
                    && on_kw == "on"
                    && let Some((after_params, param_slices)) =
                        parse_paren_param_slices(&tokens, i + 3)
                {
                    let mut ext_param_names = Vec::with_capacity(param_slices.len());
                    for (arg_idx, pslice) in param_slices.iter().enumerate() {
                        ext_param_names.push(param_slice_name(pslice));
                        if param_slice_is_secret(pslice) {
                            detected
                                .handler_args
                                .push((None, ext_name.clone(), arg_idx));
                        }
                    }

                    let mut next_i = after_params;
                    if let (
                        Some(ScanToken::Arrow),
                        Some(ScanToken::Ident(dst_alias)),
                        Some(ScanToken::Dot),
                        Some(ScanToken::Ident(dst_handler)),
                        Some(ScanToken::LParen),
                    ) = (
                        tokens.get(after_params),
                        tokens.get(after_params + 1),
                        tokens.get(after_params + 2),
                        tokens.get(after_params + 3),
                        tokens.get(after_params + 4),
                    ) && let Some((after_fwd, fwd_slices)) =
                        parse_paren_param_slices(&tokens, after_params + 4)
                    {
                        let dst_args: Vec<String> = fwd_slices
                            .iter()
                            .filter_map(|s| param_slice_name(s))
                            .collect();
                        detected.expose_forwardings.push(ExposeForwarding {
                            ext_name: ext_name.clone(),
                            ext_param_names,
                            dst_alias: dst_alias.clone(),
                            dst_handler: dst_handler.clone(),
                            dst_args,
                        });
                        next_i = after_fwd;
                    }

                    i = next_i;
                    continue;
                }
                i += 1;
            }
            // State declarations (single- or multi-line):
            // `state [durable|ephemeral] [secret|public] <name> : [linear] <Type> [secret] [= <init>]`
            ScanToken::Ident(kw) if !in_compose && brace_depth <= 1 && kw == "state" => {
                let start = i + 1;
                let mut end = start;
                let mut d_paren = 0usize;
                let mut d_bracket = 0usize;
                let mut d_angle = 0usize;
                while end < tokens.len() {
                    match &tokens[end] {
                        ScanToken::LParen => d_paren += 1,
                        ScanToken::RParen => d_paren = d_paren.saturating_sub(1),
                        ScanToken::LBracket => d_bracket += 1,
                        ScanToken::RBracket => d_bracket = d_bracket.saturating_sub(1),
                        ScanToken::LAngle => d_angle += 1,
                        ScanToken::RAngle => d_angle = d_angle.saturating_sub(1),
                        ScanToken::LBrace | ScanToken::RBrace | ScanToken::Semicolon
                            if d_paren == 0 && d_bracket == 0 && d_angle == 0 =>
                        {
                            break;
                        }
                        ScanToken::Ident(next_kw)
                            if d_paren == 0
                                && d_bracket == 0
                                && d_angle == 0
                                && is_decl_boundary_keyword(next_kw) =>
                        {
                            break;
                        }
                        _ => {}
                    }
                    end += 1;
                }

                let decl_slice = &tokens[start..end];
                let eq_pos = decl_slice
                    .iter()
                    .position(|t| *t == ScanToken::Eq)
                    .unwrap_or(decl_slice.len());
                let header_slice = &decl_slice[..eq_pos];
                let has_secret = header_slice
                    .iter()
                    .any(|t| matches!(t, ScanToken::Ident(s) if s == "secret"));
                if has_secret {
                    let colon_pos = header_slice
                        .iter()
                        .position(|t| *t == ScanToken::Colon)
                        .unwrap_or(header_slice.len());
                    let field_name = header_slice[..colon_pos].iter().find_map(|t| match t {
                        ScanToken::Ident(name)
                            if !matches!(
                                name.as_str(),
                                "state"
                                    | "durable"
                                    | "ephemeral"
                                    | "secret"
                                    | "public"
                                    | "linear"
                            ) =>
                        {
                            Some(name.clone())
                        }
                        _ => None,
                    });
                    if let Some(fname) = field_name {
                        detected
                            .state_fields
                            .push((current_machine.clone(), fname));
                    }
                }
                i = end;
            }
            // Handler declarations (single- or multi-line): `on <name>(p0: U64, p1: U64 secret)`
            ScanToken::Ident(kw) if !in_compose && brace_depth <= 1 && kw == "on" => {
                if let (Some(ScanToken::Ident(hname)), Some(ScanToken::LParen)) =
                    (tokens.get(i + 1), tokens.get(i + 2))
                    && let Some((after_params, param_slices)) =
                        parse_paren_param_slices(&tokens, i + 2)
                {
                    for (arg_idx, pslice) in param_slices.iter().enumerate() {
                        if param_slice_is_secret(pslice) {
                            detected.handler_args.push((
                                current_machine.clone(),
                                hname.clone(),
                                arg_idx,
                            ));
                        }
                    }
                    i = after_params;
                    continue;
                }
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }

    // Propagate child machine secret parameters onto compose `expose on` handlers.
    let mut propagated = Vec::new();
    for fwd in &detected.expose_forwardings {
        let target_machine = detected.compose_aliases.get(&fwd.dst_alias);
        for (child_arg_idx, dst_arg_name) in fwd.dst_args.iter().enumerate() {
            let child_param_is_secret =
                detected
                    .handler_args
                    .iter()
                    .any(|(m_opt, hname, aidx)| {
                        *hname == fwd.dst_handler
                            && *aidx == child_arg_idx
                            && match (m_opt, target_machine) {
                                (Some(m), Some(tm)) => m == tm,
                                (None, _) | (_, None) => true,
                            }
                    });
            if child_param_is_secret {
                for (ext_idx, ext_name_opt) in fwd.ext_param_names.iter().enumerate() {
                    if ext_name_opt.as_deref() == Some(dst_arg_name.as_str()) {
                        propagated.push((None, fwd.ext_name.clone(), ext_idx));
                    }
                }
            }
        }
    }
    detected.handler_args.extend(propagated);

    detected
}
