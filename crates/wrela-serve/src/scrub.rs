//! Core #3 `secret` field detection and scrubbing (`SecretScrubber`).
//!
//! Ensures that any state word or handler argument declared `secret` in `.wrela`
//! source OR explicitly named via `--secret-fields <idx_csv>` is redacted to
//! `"[REDACTED_SECRET]"` BEFORE any telemetry byte touches disk (`runs/`,
//! `metrics.zst`, `shadow_diffs.zst`, `replays/<sha256>`) or remote sink exports.

use std::collections::{BTreeMap, BTreeSet};

use wrela_gate::json::JsonValue;
use wrela_spec::{HandlerMeta, StateFieldMeta};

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
    /// `secret`-declared handler arguments (`on h(..., x : T secret)`) from raw `.wrela`
    /// source text, mapping them onto the lowered `StateFieldMeta` word spans and `HandlerMeta`
    /// command IDs.
    pub fn from_wrela_source(
        source: &str,
        fields: &[StateFieldMeta],
        handlers: &[HandlerMeta],
    ) -> Self {
        let mut s = Self::new();
        s.add_from_wrela_source(source, fields, handlers);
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
        self.field_names_lower.insert(owned.to_ascii_lowercase());
        self.field_names.insert(owned);
    }

    /// Marks all word indices spanned by `field` (`offset..offset + word_count`) AND its name.
    pub fn add_field_meta(&mut self, field: &StateFieldMeta) {
        for idx in field.offset..field.offset + field.word_count {
            self.word_indices.insert(idx);
        }
        self.add_field_name(field.name.clone());
    }

    /// Marks one handler argument `(cmd_id, arg_index)` as secret.
    pub fn add_handler_arg(&mut self, cmd_id: u64, arg_idx: usize) {
        self.handler_args.insert((cmd_id, arg_idx));
    }

    /// Scans raw `.wrela` source for `state ... secret` declarations and `on ... (... secret)`
    /// parameters, adding every matching state word span, field name, and handler argument.
    pub fn add_from_wrela_source(
        &mut self,
        source: &str,
        fields: &[StateFieldMeta],
        handlers: &[HandlerMeta],
    ) {
        let detected = detect_secrets_in_wrela_source(source);

        for (machine_opt, field_name) in &detected.state_fields {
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
                        Some(mname) => detected
                            .compose_aliases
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

        for (handler_name, arg_idx) in &detected.handler_args {
            for h in handlers {
                if h.name == *handler_name
                    || h.name
                        .rsplit_once('.')
                        .is_some_and(|(_, leaf)| leaf == handler_name)
                {
                    self.add_handler_arg(h.cmd_id, *arg_idx);
                }
            }
        }
    }

    /// Returns the union of two scrubbers so diffing primary and shadow never leaks a word
    /// marked secret in either spec.
    pub fn merge(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.word_indices.extend(other.word_indices.iter().copied());
        out.field_names.extend(other.field_names.iter().cloned());
        out.field_names_lower
            .extend(other.field_names_lower.iter().cloned());
        out.handler_args.extend(other.handler_args.iter().copied());
        out
    }

    pub fn is_empty(&self) -> bool {
        self.word_indices.is_empty()
            && self.field_names.is_empty()
            && self.handler_args.is_empty()
    }

    pub fn is_secret_word(&self, idx: usize) -> bool {
        self.word_indices.contains(&idx)
    }

    pub fn is_secret_handler_arg(&self, cmd_id: u64, arg_idx: usize) -> bool {
        self.handler_args.contains(&(cmd_id, arg_idx))
    }

    pub fn is_secret_field_name(&self, name: &str) -> bool {
        let lower = name.to_ascii_lowercase();
        if is_builtin_secret_key(&lower) || self.field_names_lower.contains(&lower) {
            return true;
        }
        if let Some((_, leaf)) = lower.rsplit_once('.')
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

fn is_builtin_secret_key(lower: &str) -> bool {
    lower == "secret"
        || lower.starts_with("secret_")
        || lower.ends_with("_secret")
        || lower == "password"
        || lower.ends_with("_password")
        || lower == "token"
        || lower.ends_with("_token")
        || lower.starts_with("auth_")
}

#[derive(Debug, Default)]
struct DetectedWrelaSecrets {
    /// `(enclosing_machine_name, state_field_name)` pairs for every `state ... secret` line.
    state_fields: Vec<(Option<String>, String)>,
    /// `(handler_name, arg_index)` pairs for every `on h(..., p: T secret)` parameter.
    handler_args: Vec<(String, usize)>,
    /// `alias -> machine_name` mappings extracted from `compose` `use alias : Machine` lines.
    compose_aliases: BTreeMap<String, String>,
}

/// Strips `//`, `#`, `/* ... */` comments and string literal interiors from `.wrela` source
/// while preserving line breaks so statement scanning never triggers on comments or strings.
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
                    i += 2;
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
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'#' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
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

fn ident_tokens(segment: &str) -> Vec<&str> {
    let mut toks = Vec::new();
    let bytes = segment.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            toks.push(&segment[start..i]);
        } else {
            i += 1;
        }
    }
    toks
}

fn split_params_top_level(params_str: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth_angle = 0usize;
    let mut depth_bracket = 0usize;
    let mut depth_paren = 0usize;
    let mut start = 0usize;
    for (idx, ch) in params_str.char_indices() {
        match ch {
            '<' => depth_angle += 1,
            '>' => depth_angle = depth_angle.saturating_sub(1),
            '[' => depth_bracket += 1,
            ']' => depth_bracket = depth_bracket.saturating_sub(1),
            '(' => depth_paren += 1,
            ')' => depth_paren = depth_paren.saturating_sub(1),
            ',' if depth_angle == 0 && depth_bracket == 0 && depth_paren == 0 => {
                out.push(params_str[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = params_str[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn detect_secrets_in_wrela_source(source: &str) -> DetectedWrelaSecrets {
    let cleaned = strip_wrela_comments_and_strings(source);
    let mut detected = DetectedWrelaSecrets::default();
    let mut current_machine: Option<String> = None;
    let mut in_compose = false;
    let mut brace_depth: usize = 0;

    for raw_line in cleaned.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }

        let toks = ident_tokens(line);
        if brace_depth == 0 {
            if toks.first() == Some(&"machine") && toks.len() >= 2 {
                current_machine = Some(toks[1].to_string());
                in_compose = false;
            } else if toks.first() == Some(&"compose") {
                current_machine = None;
                in_compose = true;
            }
        }

        // Compose `use alias : MachineName`
        if in_compose && toks.first() == Some(&"use") && toks.len() >= 3 {
            detected
                .compose_aliases
                .insert(toks[1].to_string(), toks[2].to_string());
        }

        // State declarations: `state [durable|ephemeral] [secret|public] <name> : <Type> [secret] [= <init>]`
        if toks.first() == Some(&"state") && toks.contains(&"secret") {
            let prefix_before_colon = line.split(':').next().unwrap_or(line);
            let pre_toks = ident_tokens(prefix_before_colon);
            let field_name = pre_toks.into_iter().find(|t| {
                !matches!(
                    *t,
                    "state" | "durable" | "ephemeral" | "secret" | "public" | "linear"
                )
            });
            if let Some(fname) = field_name {
                detected
                    .state_fields
                    .push((current_machine.clone(), fname.to_string()));
            }
        }

        // Handler declarations: `on <name>(p0: U64, p1: U64 secret)`
        if toks.first() == Some(&"on")
            && toks.len() >= 2
            && let Some(open_p) = line.find('(')
            && let Some(rel_close) = line[open_p + 1..].find(')')
        {
            let handler_name = toks[1];
            let params_slice = &line[open_p + 1..open_p + 1 + rel_close];
            for (arg_idx, param) in split_params_top_level(params_slice).iter().enumerate() {
                if ident_tokens(param).contains(&"secret") {
                    detected
                        .handler_args
                        .push((handler_name.to_string(), arg_idx));
                }
            }
        }

        for ch in line.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => {
                    brace_depth = brace_depth.saturating_sub(1);
                    if brace_depth == 0 {
                        current_machine = None;
                        in_compose = false;
                    }
                }
                _ => {}
            }
        }
    }

    detected
}
