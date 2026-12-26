//! Core #3 `secret` field detection and scrubbing (`SecretScrubber`).
//!
//! Ensures that any state word or handler argument declared `secret` in `.wrela`
//! source OR explicitly named via `--secret-fields <idx_csv>` is redacted to
//! `"[REDACTED_SECRET]"` BEFORE any telemetry byte touches disk (`runs/`,
//! `metrics.zst`, `shadow_diffs.zst`, `replays/<sha256>`) or remote sink exports.

use std::collections::{BTreeMap, BTreeSet};

use wrela_admit::json::JsonValue;
use wrela_spec::{
    CheckedSpec, Expr, HandlerMeta, HandlerStmt, LoweredMachineSpec, LoweredSpec, ReplyKind,
    StateFieldMeta, TopItem, WExpr, WPred,
};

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
    secret_reply_cmds: BTreeSet<u64>,
    secret_reply_handlers: BTreeSet<String>,
    secret_effect_args: BTreeSet<(String, usize)>,
    secret_effect_ports: BTreeSet<String>,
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

    /// Marks the reply of handler `cmd_id` as secret so telemetry/diffs redact it.
    pub fn add_secret_reply_cmd(&mut self, cmd_id: u64) {
        self.secret_reply_cmds.insert(cmd_id);
    }

    /// Marks the reply of `handler_name` as secret so telemetry/diffs redact it.
    pub fn add_secret_reply_handler(&mut self, handler_name: impl Into<String>) {
        let owned = handler_name.into();
        if !owned.is_empty() {
            self.secret_reply_handlers.insert(owned);
        }
    }

    /// Marks argument `arg_idx` of outbound effect port `port` as secret/tainted.
    pub fn add_secret_effect_arg(&mut self, port: impl Into<String>, arg_idx: usize) {
        let owned = port.into();
        if !owned.is_empty() {
            self.secret_effect_args.insert((owned, arg_idx));
        }
    }

    /// Marks ALL arguments of outbound effect port `port` as secret/tainted.
    pub fn add_secret_effect_port(&mut self, port: impl Into<String>) {
        let owned = port.into();
        if !owned.is_empty() {
            self.secret_effect_ports.insert(owned);
        }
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

        // 6. Propagate secret taint to handler replies and outbound `emit` effect arguments
        //    from AST declarations (`effect ... secret`, `on ... -> Result<... secret, ...>`,
        //    `emit`/`reply` statements respecting `declassify`) AND from lowered `WExpr` IR
        //    (covering `--secret-fields <idx>` even on v2 specs!).
        self.propagate_reply_and_effect_taint(checked);
    }

    fn propagate_reply_and_effect_taint(&mut self, checked: &CheckedSpec) {
        // 6a. Declared effect port names & parameter names/types.
        for eff_meta in checked.effect_decls() {
            if self.is_secret_field_name(&eff_meta.name) {
                self.add_secret_effect_port(eff_meta.name.clone());
            }
            for (idx, pname) in eff_meta.param_names.iter().enumerate() {
                if self.is_secret_field_name(pname) {
                    self.add_secret_effect_arg(eff_meta.name.clone(), idx);
                }
            }
        }
        for h in checked.handlers() {
            if self.is_secret_field_name(&h.name) {
                self.add_secret_reply_cmd(h.cmd_id);
                self.add_secret_reply_handler(h.name.clone());
            }
            for (idx, pname) in h.arg_names.iter().enumerate() {
                if self.is_secret_field_name(pname) {
                    self.add_handler_arg(h.cmd_id, idx);
                    self.add_handler_name_arg(h.name.clone(), idx);
                }
            }
        }

        // 6b. AST-level taint propagation on `TopItem::Machine` (honors `declassify`).
        let fields = checked.state_fields();
        let handlers = checked.handlers();
        for item in &checked.ast.items {
            if let TopItem::Machine(m) = item {
                for eff in &m.effects {
                    for (idx, p) in eff.params.iter().enumerate() {
                        if p.ty.node.is_secret() || self.is_secret_field_name(&p.name.node) {
                            self.add_secret_effect_arg(eff.name.node.clone(), idx);
                        }
                    }
                }
                let mut machine_secret_vars: BTreeSet<String> = BTreeSet::new();
                for st in &m.states {
                    let spans_secret_word = fields.iter().any(|f| {
                        (f.name == st.name.node
                            || f.name
                                .rsplit_once('.')
                                .is_some_and(|(_, leaf)| leaf == st.name.node))
                            && (f.offset..f.offset.saturating_add(f.word_count))
                                .any(|idx| self.is_secret_word(idx))
                    });
                    if st.ty.node.is_secret()
                        || self.is_secret_field_name(&st.name.node)
                        || spans_secret_word
                    {
                        machine_secret_vars.insert(st.name.node.clone());
                    }
                }
                for h in &m.handlers {
                    let matching_cmd = handlers
                        .iter()
                        .find(|hm| {
                            hm.name == h.name.node
                                || hm
                                    .name
                                    .rsplit_once('.')
                                    .is_some_and(|(_, leaf)| leaf == h.name.node)
                        })
                        .map(|hm| hm.cmd_id);
                    if h.ok_type.node.is_secret() {
                        self.add_secret_reply_handler(h.name.node.clone());
                        if let Some(cid) = matching_cmd {
                            self.add_secret_reply_cmd(cid);
                        }
                    }
                    let mut local_secrets = machine_secret_vars.clone();
                    for (arg_idx, p) in h.params.iter().enumerate() {
                        let param_secret = p.ty.node.is_secret()
                            || self.is_secret_field_name(&p.name.node)
                            || self.is_secret_handler_name_arg(&h.name.node, arg_idx)
                            || matching_cmd.is_some_and(|cid| self.is_secret_handler_arg(cid, arg_idx));
                        if param_secret {
                            local_secrets.insert(p.name.node.clone());
                        }
                    }
                    let mut declassified_vars: BTreeSet<String> = BTreeSet::new();
                    let mut active_guards: Vec<Expr> = Vec::new();
                    self.scan_handler_stmts_taint(
                        &h.body,
                        &mut local_secrets,
                        &mut declassified_vars,
                        &mut active_guards,
                        &h.name.node,
                        matching_cmd,
                    );
                }
            }
        }

        // 6c. Lowered `WExpr` IR taint propagation (catches `--secret-fields <idx>` flows into
        //     `reply` and `emit` args even when v2 `.wrela` AST has no `secret` keyword).
        match &checked.lowered {
            LoweredSpec::Machine(m) => self.propagate_lowered_machine_taint(m, 0, None),
            LoweredSpec::Compose(c) => {
                let mut offset = 0usize;
                for (child_idx, child) in c.children.iter().enumerate() {
                    let alias = c
                        .child_aliases
                        .get(child_idx)
                        .map(String::as_str)
                        .unwrap_or(&child.name);
                    self.propagate_lowered_machine_taint(child, offset, Some(alias));
                    offset = offset.saturating_add(child.state_word_count);
                }
                for eh in &c.exposed_handlers {
                    if let Some(child) = c.children.get(eh.dst_child)
                        && let Some(ch) = child.handlers.iter().find(|h| h.cmd_id == eh.dst_cmd_id)
                        && self.is_secret_reply(ch.cmd_id, &ch.name)
                    {
                        self.add_secret_reply_cmd(eh.cmd_id);
                        self.add_secret_reply_handler(eh.name.clone());
                    }
                }
            }
            LoweredSpec::Pure(_) => {}
        }
    }

    fn scan_handler_stmts_taint(
        &mut self,
        stmts: &[HandlerStmt],
        local_secrets: &mut BTreeSet<String>,
        declassified: &mut BTreeSet<String>,
        active_guards: &mut Vec<Expr>,
        handler_name: &str,
        cmd_id: Option<u64>,
    ) {
        for stmt in stmts {
            match stmt {
                HandlerStmt::Require(e) => {
                    push_scrub_guard_conjuncts(&e.node, active_guards);
                }
                HandlerStmt::Let { name, value, .. } => {
                    active_guards.retain(|g| !expr_mentions_ident(g, &name.node));
                    if expr_uses_secret(&value.node, local_secrets, declassified) {
                        local_secrets.insert(name.node.clone());
                    }
                }
                HandlerStmt::Next { target, .. } => {
                    let tname = &target.base_ident().node;
                    active_guards.retain(|g| !expr_mentions_ident(g, tname));
                }
                HandlerStmt::Declassify {
                    expr,
                    to_principal,
                    when_cond,
                    ..
                } => {
                    // Mirror H-4 Bypass B: ONLY treat a variable as publicly declassified for
                    // scrubbing when `to_principal` is `None` AND any `when_cond` is guarded by
                    // a dominating `require` or `if` condition!
                    let guard_ok = match when_cond {
                        None => true,
                        Some(w) => scrub_guard_entails(&w.node, active_guards),
                    };
                    if to_principal.is_none()
                        && guard_ok
                        && let Expr::Var(v) = &expr.node
                    {
                        declassified.insert(v.clone());
                    }
                }
                HandlerStmt::Emit { port, args, .. } => {
                    for (idx, arg) in args.iter().enumerate() {
                        if expr_uses_secret(&arg.node, local_secrets, declassified) {
                            self.add_secret_effect_arg(port.node.clone(), idx);
                        }
                    }
                }
                HandlerStmt::Reply {
                    kind: ReplyKind::Ok(expr),
                    ..
                } => {
                    if expr_uses_secret(&expr.node, local_secrets, declassified) {
                        self.add_secret_reply_handler(handler_name.to_string());
                        if let Some(cid) = cmd_id {
                            self.add_secret_reply_cmd(cid);
                        }
                    }
                }
                HandlerStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let mut then_sec = local_secrets.clone();
                    let mut then_dec = declassified.clone();
                    let mut then_guards = active_guards.clone();
                    push_scrub_guard_conjuncts(&cond.node, &mut then_guards);
                    self.scan_handler_stmts_taint(
                        then_body,
                        &mut then_sec,
                        &mut then_dec,
                        &mut then_guards,
                        handler_name,
                        cmd_id,
                    );
                    if let Some(eb) = else_body {
                        let mut else_sec = local_secrets.clone();
                        let mut else_dec = declassified.clone();
                        let mut else_guards = active_guards.clone();
                        else_guards.push(Expr::Not(Box::new(cond.clone())));
                        self.scan_handler_stmts_taint(
                            eb,
                            &mut else_sec,
                            &mut else_dec,
                            &mut else_guards,
                            handler_name,
                            cmd_id,
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn propagate_lowered_machine_taint(
        &mut self,
        m: &LoweredMachineSpec,
        word_offset: usize,
        alias: Option<&str>,
    ) {
        let mut secret_field_indices: BTreeSet<usize> = BTreeSet::new();
        for (fidx, f) in m.fields.iter().enumerate() {
            let abs_start = word_offset.saturating_add(f.offset);
            let abs_end = abs_start.saturating_add(f.word_count);
            let spans_secret = (abs_start..abs_end).any(|w| self.is_secret_word(w));
            let qualified_name = match alias {
                Some(a) => format!("{a}.{}", f.name),
                None => f.name.clone(),
            };
            if spans_secret
                || self.is_secret_field_name(&f.name)
                || self.is_secret_field_name(&qualified_name)
            {
                secret_field_indices.insert(fidx);
            }
        }

        for h in &m.handlers {
            let mut secret_scalars: BTreeSet<usize> = BTreeSet::new();
            for aidx in 0..h.arg_count {
                if self.is_secret_handler_arg_for(h.cmd_id, &h.name, aidx) {
                    secret_scalars.insert(aidx);
                }
            }
            if wexpr_uses_secret(&h.reply, &secret_field_indices, &secret_scalars, &[]) {
                self.add_secret_reply_cmd(h.cmd_id);
                self.add_secret_reply_handler(h.name.clone());
            }
            for em in &h.emits {
                let port_name = m
                    .effects
                    .iter()
                    .find(|e| e.tag == em.tag)
                    .map(|e| e.name.as_str());
                if let Some(pname) = port_name {
                    for (arg_idx, aexpr) in em.args.iter().enumerate() {
                        if wexpr_uses_secret(aexpr, &secret_field_indices, &secret_scalars, &[]) {
                            self.add_secret_effect_arg(pname.to_string(), arg_idx);
                        }
                    }
                }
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
        for (port_name, arg_idx) in &detected.effect_args {
            self.add_secret_effect_arg(port_name.clone(), *arg_idx);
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

    /// Returns the union of two scrubbers so diffing primary and shadow never leaks a word,
    /// handler argument, reply, or effect argument marked secret in either spec.
    pub fn merge(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.word_indices.extend(other.word_indices.iter().copied());
        out.field_names.extend(other.field_names.iter().cloned());
        out.field_names_lower
            .extend(other.field_names_lower.iter().cloned());
        out.handler_args.extend(other.handler_args.iter().copied());
        out.handler_name_args
            .extend(other.handler_name_args.iter().cloned());
        out.secret_reply_cmds
            .extend(other.secret_reply_cmds.iter().copied());
        out.secret_reply_handlers
            .extend(other.secret_reply_handlers.iter().cloned());
        out.secret_effect_args
            .extend(other.secret_effect_args.iter().cloned());
        out.secret_effect_ports
            .extend(other.secret_effect_ports.iter().cloned());
        out
    }

    pub fn is_empty(&self) -> bool {
        self.word_indices.is_empty()
            && self.field_names.is_empty()
            && self.handler_args.is_empty()
            && self.handler_name_args.is_empty()
            && self.secret_reply_cmds.is_empty()
            && self.secret_reply_handlers.is_empty()
            && self.secret_effect_args.is_empty()
            && self.secret_effect_ports.is_empty()
    }

    pub fn is_secret_reply(&self, cmd_id: u64, handler_name: &str) -> bool {
        if self.secret_reply_cmds.contains(&cmd_id)
            || self.secret_reply_handlers.contains(handler_name)
            || self.is_secret_field_name(handler_name)
        {
            return true;
        }
        if let Some((_, leaf)) = handler_name.rsplit_once('.')
            && (self.secret_reply_handlers.contains(leaf) || self.is_secret_field_name(leaf))
        {
            return true;
        }
        false
    }

    pub fn is_secret_effect_arg(&self, port: &str, arg_idx: usize) -> bool {
        if self.secret_effect_ports.contains(port)
            || self.is_secret_field_name(port)
            || self
                .secret_effect_args
                .iter()
                .any(|(p, idx)| *idx == arg_idx && p == port)
        {
            return true;
        }
        if let Some((_, leaf)) = port.rsplit_once('.')
            && (self.secret_effect_ports.contains(leaf)
                || self.is_secret_field_name(leaf)
                || self
                    .secret_effect_args
                    .iter()
                    .any(|(p, idx)| *idx == arg_idx && p == leaf))
        {
            return true;
        }
        false
    }

    /// Serializes a handler reply, substituting `"[REDACTED_SECRET]"` if the reply is secret-tainted.
    pub fn scrub_reply(&self, cmd_id: u64, handler_name: &str, reply: u64) -> JsonValue {
        if self.is_secret_reply(cmd_id, handler_name) {
            JsonValue::from(REDACTED_SECRET_MARKER)
        } else {
            JsonValue::Uint(reply)
        }
    }

    /// Serializes outbound effect arguments, substituting `"[REDACTED_SECRET]"` for any secret arg.
    pub fn scrub_effect_args(&self, port: &str, args: &[u64]) -> JsonValue {
        JsonValue::Array(
            args.iter()
                .enumerate()
                .map(|(idx, &v)| {
                    if self.is_secret_effect_arg(port, idx) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(v)
                    }
                })
                .collect(),
        )
    }

    /// Formats outbound effect arguments into scrubbed human-readable strings (for `EffectSequenceDiff.reason`).
    pub fn scrub_effect_args_strings(&self, port: &str, args: &[u64]) -> Vec<String> {
        args.iter()
            .enumerate()
            .map(|(idx, &v)| {
                if self.is_secret_effect_arg(port, idx) {
                    REDACTED_SECRET_MARKER.to_string()
                } else {
                    v.to_string()
                }
            })
            .collect()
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
    /// OR registered Core #3 secret field names to `"[REDACTED_SECRET]"`, while preserving
    /// non-secret `topology` placement/replica service-name maps.
    pub fn scrub_json(&self, val: &JsonValue) -> JsonValue {
        self.scrub_json_inner(val, false)
    }

    fn scrub_json_inner(&self, val: &JsonValue, in_topology_service_map: bool) -> JsonValue {
        match val {
            JsonValue::Array(items) => JsonValue::Array(
                items
                    .iter()
                    .map(|it| self.scrub_json_inner(it, in_topology_service_map))
                    .collect(),
            ),
            JsonValue::Object(entries) => JsonValue::Object(
                entries
                    .iter()
                    .map(|(k, v)| {
                        if in_topology_service_map {
                            (k.clone(), self.scrub_json_inner(v, true))
                        } else if k == "topology" {
                            (k.clone(), self.scrub_topology_json(v))
                        } else if self.is_secret_field_name(k) {
                            (k.clone(), JsonValue::from(REDACTED_SECRET_MARKER))
                        } else {
                            (k.clone(), self.scrub_json_inner(v, false))
                        }
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    fn scrub_topology_json(&self, val: &JsonValue) -> JsonValue {
        match val {
            JsonValue::Object(entries) => JsonValue::Object(
                entries
                    .iter()
                    .map(|(k, v)| {
                        if k == "replicas" {
                            // Topology `replicas` maps non-secret service names -> replica counts.
                            (k.clone(), self.scrub_json_inner(v, true))
                        } else if self.is_secret_field_name(k) {
                            (k.clone(), JsonValue::from(REDACTED_SECRET_MARKER))
                        } else {
                            (k.clone(), self.scrub_json_inner(v, false))
                        }
                    })
                    .collect(),
            ),
            other => self.scrub_json_inner(other, false),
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
    matches!(
        lower,
        "secret"
            | "secrets"
            | "password"
            | "passwd"
            | "api_key"
            | "apikey"
            | "private_key"
            | "signing_key"
            | "session_key"
            | "access_key"
            | "client_secret"
            | "access_token"
            | "refresh_token"
            | "auth_token"
            | "bearer_token"
            | "session_token"
            | "api_token"
            | "secret_token"
            | "auth_secret"
            | "auth_key"
            | "auth_pin"
            | "auth_bearer"
            | "auth_header"
            | "auth_cookie"
            | "authorization"
            | "credential"
            | "credentials"
            | "cookie"
    ) || lower.starts_with("secret_")
        || lower.ends_with("_secret")
        || lower.ends_with("_password")
        || lower.ends_with("_passwd")
        || lower.ends_with("_api_key")
        || lower.ends_with("_apikey")
        || lower.ends_with("_private_key")
        || lower.ends_with("_signing_key")
        || lower.ends_with("_token")
        || lower.ends_with("_credential")
        || lower.ends_with("_credentials")
        || lower.starts_with("private_")
        || lower.starts_with("bearer_")
}

fn expr_uses_secret(
    expr: &Expr,
    secrets: &BTreeSet<String>,
    declassified: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Var(v) => secrets.contains(v) && !declassified.contains(v),
        Expr::OldVar(v) | Expr::Sum(v) | Expr::Len(v) => {
            secrets.contains(&v.node) && !declassified.contains(&v.node)
        }
        Expr::FieldAccess { alias, field }
        | Expr::OldField { alias, field }
        | Expr::SumField { alias, field } => {
            let q = format!("{}.{}", alias.node, field.node);
            (secrets.contains(&field.node) || secrets.contains(&q))
                && !declassified.contains(&field.node)
                && !declassified.contains(&q)
        }
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            (secrets.contains(&array.node) && !declassified.contains(&array.node))
                || expr_uses_secret(&index.node, secrets, declassified)
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        }
        | Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            let q = format!("{}.{}", alias.node, field.node);
            ((secrets.contains(&field.node) || secrets.contains(&q))
                && !declassified.contains(&field.node)
                && !declassified.contains(&q))
                || expr_uses_secret(&index.node, secrets, declassified)
        }
        Expr::Bit { target, index }
        | Expr::SetBit { target, index }
        | Expr::ClearBit { target, index } => {
            expr_uses_secret(&target.node, secrets, declassified)
                || expr_uses_secret(&index.node, secrets, declassified)
        }
        Expr::Popcount(e)
        | Expr::Not(e)
        | Expr::Neg(e)
        | Expr::BitNot(e)
        | Expr::Log2(e)
        | Expr::LenExpr(e)
        | Expr::OldExpr(e)
        | Expr::SumExpr(e)
        | Expr::Prob(e)
        | Expr::Expected(e)
        | Expr::Always(e)
        | Expr::Eventually(e)
        | Expr::Fair(e)
        | Expr::CommonKnowledge(e)
        | Expr::FrameOwns(e) => expr_uses_secret(&e.node, secrets, declassified),
        Expr::Min { lhs, rhs }
        | Expr::Max { lhs, rhs }
        | Expr::Binary { lhs, rhs, .. }
        | Expr::Until { lhs, rhs }
        | Expr::FrameDisjoint { lhs, rhs } => {
            expr_uses_secret(&lhs.node, secrets, declassified)
                || expr_uses_secret(&rhs.node, secrets, declassified)
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_secret(&cond.node, secrets, declassified)
                || expr_uses_secret(&then_branch.node, secrets, declassified)
                || expr_uses_secret(&else_branch.node, secrets, declassified)
        }
        Expr::Let { var, value, body } => {
            let val_sec = expr_uses_secret(&value.node, secrets, declassified);
            let mut inner = secrets.clone();
            let mut inner_dec = declassified.clone();
            if val_sec {
                inner.insert(var.node.clone());
                inner_dec.remove(&var.node);
            } else {
                inner.remove(&var.node);
            }
            expr_uses_secret(&body.node, &inner, &inner_dec)
        }
        Expr::SumRange { lo, hi, body, .. }
        | Expr::Count { lo, hi, body, .. }
        | Expr::Forall { lo, hi, body, .. }
        | Expr::Exists { lo, hi, body, .. } => {
            expr_uses_secret(&lo.node, secrets, declassified)
                || expr_uses_secret(&hi.node, secrets, declassified)
                || expr_uses_secret(&body.node, secrets, declassified)
        }
        Expr::ArrayLit(items) => items
            .iter()
            .any(|it| expr_uses_secret(&it.node, secrets, declassified)),
        Expr::StructLit { fields, .. } => fields
            .iter()
            .any(|(_, v)| expr_uses_secret(&v.node, secrets, declassified)),
        Expr::EnumVariant { args, .. } | Expr::Call { args, .. } => args
            .iter()
            .any(|a| expr_uses_secret(&a.node, secrets, declassified)),
        Expr::PostfixField { base, .. } => expr_uses_secret(&base.node, secrets, declassified),
        Expr::PostfixIndex { base, index } => {
            expr_uses_secret(&base.node, secrets, declassified)
                || expr_uses_secret(&index.node, secrets, declassified)
        }
        Expr::ForallTyped { body, .. } | Expr::ExistsTyped { body, .. } => {
            expr_uses_secret(&body.node, secrets, declassified)
        }
        Expr::DistOver { target, over } => {
            expr_uses_secret(&target.node, secrets, declassified)
                || over
                    .iter()
                    .any(|o| expr_uses_secret(&o.node, secrets, declassified))
        }
        Expr::DoIntervene { value, .. } => expr_uses_secret(&value.node, secrets, declassified),
        Expr::HappensBefore { first, second } => {
            expr_uses_secret(&first.node, secrets, declassified)
                || expr_uses_secret(&second.node, secrets, declassified)
        }
        Expr::Knows { pred, .. } => expr_uses_secret(&pred.node, secrets, declassified),
        Expr::FrameRegion { base, len } => {
            expr_uses_secret(&base.node, secrets, declassified)
                || expr_uses_secret(&len.node, secrets, declassified)
        }
        Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::NewChan(_) | Expr::FrameEmp => false,
    }
}

fn wexpr_uses_secret(
    expr: &WExpr,
    secret_fields: &BTreeSet<usize>,
    secret_scalars: &BTreeSet<usize>,
    bvar_secrets: &[bool],
) -> bool {
    match expr {
        WExpr::Lit(_) | WExpr::ArrLen(_) | WExpr::OutWord(_) => false,
        WExpr::Scalar(idx) => secret_scalars.contains(idx),
        WExpr::State { field_idx, idx } | WExpr::OldState { field_idx, idx } => {
            secret_fields.contains(field_idx)
                || wexpr_uses_secret(idx, secret_fields, secret_scalars, bvar_secrets)
        }
        WExpr::ArrElem { idx, .. } => {
            wexpr_uses_secret(idx, secret_fields, secret_scalars, bvar_secrets)
        }
        WExpr::BVar(depth) => {
            let len = bvar_secrets.len();
            *depth < len && bvar_secrets[len - 1 - *depth]
        }
        WExpr::BinOp { lhs, rhs, .. } => {
            wexpr_uses_secret(lhs, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(rhs, secret_fields, secret_scalars, bvar_secrets)
        }
        WExpr::Bit { word, bit_idx }
        | WExpr::SetBit { word, bit_idx }
        | WExpr::ClearBit { word, bit_idx } => {
            wexpr_uses_secret(word, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(bit_idx, secret_fields, secret_scalars, bvar_secrets)
        }
        WExpr::Popcount(w) => wexpr_uses_secret(w, secret_fields, secret_scalars, bvar_secrets),
        WExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            wpred_uses_secret(cond, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(then_expr, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(else_expr, secret_fields, secret_scalars, bvar_secrets)
        }
        WExpr::LetIn { val, body } => {
            let vsec = wexpr_uses_secret(val, secret_fields, secret_scalars, bvar_secrets);
            let mut next_bvars = bvar_secrets.to_vec();
            next_bvars.push(vsec);
            wexpr_uses_secret(body, secret_fields, secret_scalars, &next_bvars)
        }
        WExpr::SumRange { lo, hi, body } => {
            let bound_sec = wexpr_uses_secret(lo, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(hi, secret_fields, secret_scalars, bvar_secrets);
            let mut next_bvars = bvar_secrets.to_vec();
            next_bvars.push(bound_sec);
            bound_sec || wexpr_uses_secret(body, secret_fields, secret_scalars, &next_bvars)
        }
        WExpr::CountRange { lo, hi, body } => {
            let bound_sec = wexpr_uses_secret(lo, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(hi, secret_fields, secret_scalars, bvar_secrets);
            let mut next_bvars = bvar_secrets.to_vec();
            next_bvars.push(bound_sec);
            bound_sec || wpred_uses_secret(body, secret_fields, secret_scalars, &next_bvars)
        }
    }
}

fn wpred_uses_secret(
    pred: &WPred,
    secret_fields: &BTreeSet<usize>,
    secret_scalars: &BTreeSet<usize>,
    bvar_secrets: &[bool],
) -> bool {
    match pred {
        WPred::Tt | WPred::Ff => false,
        WPred::Cmp { lhs, rhs, .. } => {
            wexpr_uses_secret(lhs, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(rhs, secret_fields, secret_scalars, bvar_secrets)
        }
        WPred::Not(p) => wpred_uses_secret(p, secret_fields, secret_scalars, bvar_secrets),
        WPred::And(p, q) | WPred::Or(p, q) | WPred::Imp(p, q) | WPred::Iff(p, q) => {
            wpred_uses_secret(p, secret_fields, secret_scalars, bvar_secrets)
                || wpred_uses_secret(q, secret_fields, secret_scalars, bvar_secrets)
        }
        WPred::ForallR { lo, hi, body } | WPred::ExistsR { lo, hi, body } => {
            let bound_sec = wexpr_uses_secret(lo, secret_fields, secret_scalars, bvar_secrets)
                || wexpr_uses_secret(hi, secret_fields, secret_scalars, bvar_secrets);
            let mut next_bvars = bvar_secrets.to_vec();
            next_bvars.push(bound_sec);
            bound_sec || wpred_uses_secret(body, secret_fields, secret_scalars, &next_bvars)
        }
        WPred::LetIn { val, body } => {
            let vsec = wexpr_uses_secret(val, secret_fields, secret_scalars, bvar_secrets);
            let mut next_bvars = bvar_secrets.to_vec();
            next_bvars.push(vsec);
            wpred_uses_secret(body, secret_fields, secret_scalars, &next_bvars)
        }
    }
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
    /// `(effect_port_name, arg_index)` pairs for `effect <port>(..., x: T secret)` params.
    effect_args: Vec<(String, usize)>,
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
            // Effect declarations: `effect <port>(p0: U64, p1: U64 secret)`
            ScanToken::Ident(kw) if !in_compose && brace_depth <= 1 && kw == "effect" => {
                if let (Some(ScanToken::Ident(ename)), Some(ScanToken::LParen)) =
                    (tokens.get(i + 1), tokens.get(i + 2))
                    && let Some((after_params, param_slices)) =
                        parse_paren_param_slices(&tokens, i + 2)
                {
                    for (arg_idx, pslice) in param_slices.iter().enumerate() {
                        if param_slice_is_secret(pslice) {
                            detected.effect_args.push((ename.clone(), arg_idx));
                        }
                    }
                    i = after_params;
                    continue;
                }
                i += 1;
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

fn push_scrub_guard_conjuncts(expr: &Expr, out: &mut Vec<Expr>) {
    out.push(expr.clone());
    if let Expr::Binary {
        op: wrela_spec::BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        push_scrub_guard_conjuncts(&lhs.node, out);
        push_scrub_guard_conjuncts(&rhs.node, out);
    }
}

fn scrub_expr_eq_span_free(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Unit, Expr::Unit) => true,
        (Expr::Var(x), Expr::Var(y)) => x == y,
        (Expr::Not(x), Expr::Not(y))
        | (Expr::Neg(x), Expr::Neg(y))
        | (Expr::BitNot(x), Expr::BitNot(y)) => scrub_expr_eq_span_free(&x.node, &y.node),
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            o1 == o2
                && scrub_expr_eq_span_free(&l1.node, &l2.node)
                && scrub_expr_eq_span_free(&r1.node, &r2.node)
        }
        (
            Expr::FieldAccess {
                alias: a1,
                field: f1,
            },
            Expr::FieldAccess {
                alias: a2,
                field: f2,
            },
        ) => a1.node == a2.node && f1.node == f2.node,
        (
            Expr::Index {
                array: a1,
                index: i1,
            },
            Expr::Index {
                array: a2,
                index: i2,
            },
        ) => a1.node == a2.node && scrub_expr_eq_span_free(&i1.node, &i2.node),
        (
            Expr::Call { name: n1, args: a1 },
            Expr::Call { name: n2, args: a2 },
        ) => {
            n1.node == n2.node
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| scrub_expr_eq_span_free(&x.node, &y.node))
        }
        _ => false,
    }
}

fn scrub_guard_entails(cond: &Expr, active_guards: &[Expr]) -> bool {
    if matches!(cond, Expr::Bool(true)) {
        return true;
    }
    if let Expr::Binary {
        op: wrela_spec::BinOp::And,
        lhs,
        rhs,
    } = cond
    {
        return scrub_guard_entails(&lhs.node, active_guards)
            && scrub_guard_entails(&rhs.node, active_guards);
    }
    active_guards
        .iter()
        .any(|g| scrub_expr_eq_span_free(g, cond))
}

fn expr_mentions_ident(expr: &Expr, ident: &str) -> bool {
    match expr {
        Expr::Var(v) => v == ident,
        Expr::FieldAccess { alias, .. }
        | Expr::OldField { alias, .. }
        | Expr::SumField { alias, .. } => alias.node == ident,
        Expr::Len(a) | Expr::OldVar(a) | Expr::Sum(a) => a.node == ident,
        Expr::Index { array, index } | Expr::OldIndex { array, index } => {
            array.node == ident || expr_mentions_ident(&index.node, ident)
        }
        Expr::FieldIndex { alias, index, .. } | Expr::OldFieldIndex { alias, index, .. } => {
            alias.node == ident || expr_mentions_ident(&index.node, ident)
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Min { lhs, rhs }
        | Expr::Max { lhs, rhs }
        | Expr::Bit {
            target: lhs,
            index: rhs,
        }
        | Expr::SetBit {
            target: lhs,
            index: rhs,
        }
        | Expr::ClearBit {
            target: lhs,
            index: rhs,
        } => expr_mentions_ident(&lhs.node, ident) || expr_mentions_ident(&rhs.node, ident),
        Expr::Not(e) | Expr::Neg(e) | Expr::BitNot(e) | Expr::Popcount(e) | Expr::Log2(e) => {
            expr_mentions_ident(&e.node, ident)
        }
        Expr::PostfixField { base, .. } => expr_mentions_ident(&base.node, ident),
        Expr::PostfixIndex { base, index } => {
            expr_mentions_ident(&base.node, ident) || expr_mentions_ident(&index.node, ident)
        }
        Expr::Call { args, .. } | Expr::EnumVariant { args, .. } => {
            args.iter().any(|a| expr_mentions_ident(&a.node, ident))
        }
        Expr::ArrayLit(elems) => elems.iter().any(|e| expr_mentions_ident(&e.node, ident)),
        Expr::StructLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_mentions_ident(&v.node, ident))
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_ident(&cond.node, ident)
                || expr_mentions_ident(&then_branch.node, ident)
                || expr_mentions_ident(&else_branch.node, ident)
        }
        Expr::Let { var, value, body } => {
            expr_mentions_ident(&value.node, ident)
                || (var.node != ident && expr_mentions_ident(&body.node, ident))
        }
        _ => false,
    }
}
