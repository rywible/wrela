//! Tier 2A spec-aware helpers bridging `wrela-spec` (`CheckedSpec`/`LoweredSpec`) to
//! Tier 1 `wrela-serve-core` (`MachineRuntimeMeta`, `SecretMask`, `SidecarFrame`),
//! plus `SecretScrubber`, `validate_state_domain`, `ShadowStateFile`, and `SidecarFrame` stream decoding.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::net::UnixListener;
use std::path::{Component, Path, PathBuf};

use wrela_admit::cas::{
    CostBound, CostVec, canonicalize_with_existing_ancestor, reject_path_overlapping_cas,
};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::{
    BehaviorId as AdmitBehaviorId, DeployId as AdmitDeployId, Digest as AdmitDigest,
};
use wrela_serve_core::{
    CheckpointFieldDurability, CheckpointFieldSchema, DispatchedEffect, EffectDesc, HandlerDesc,
    MAX_SIDECAR_FRAME_BYTES, MachineRuntimeMeta, REDACTED_SECRET_MARKER,
    SIDECAR_FRAME_SCHEMA_VERSION, SecretMask, SidecarEventFrame, SidecarFrame, SidecarRunMeta,
    atomic_write_private, parse_loopback_addr, parse_secret_fields_csv,
    reject_symlink_or_non_regular,
};
use wrela_spec::{
    ArithOp, BehaviorId, CheckedSpec, CmpOp, Digest, Durability, LoweredMachineSpec, LoweredSpec,
    MAX_ARRAY_LEN, MAX_EFFECTS, MAX_HOPS_LIMIT, StateFieldMeta, TopItem, Type, TypeExpr, VocabItem,
    WExpr, WPred,
};

const MAX_DOMAIN_EVAL_DEPTH: usize = 128;
const MAX_DOMAIN_EVAL_STEPS: usize = 1_000_000;

pub(crate) const fn admit_to_spec_digest(d: AdmitDigest) -> Digest {
    Digest::from_bytes(*d.as_bytes())
}

pub(crate) const fn spec_to_admit_digest(d: Digest) -> AdmitDigest {
    AdmitDigest::from_bytes(*d.as_bytes())
}

pub(crate) const fn spec_to_admit_behavior_id(b: BehaviorId) -> AdmitBehaviorId {
    AdmitBehaviorId::new(AdmitDigest::from_bytes(*b.digest().as_bytes()))
}

pub(crate) const fn spec_to_admit_deploy_id(d: wrela_spec::DeployId) -> AdmitDeployId {
    AdmitDeployId::new(AdmitDigest::from_bytes(*d.digest().as_bytes()))
}

pub(crate) const fn admit_to_spec_cost_vec(c: CostVec) -> wrela_spec::CostVec {
    wrela_spec::CostVec {
        alu: c.alu,
        mem: c.mem,
        branch: c.branch,
        mul_div: c.mul_div,
    }
}

pub(crate) const fn admit_to_spec_cost_bound(c: CostBound) -> wrela_spec::CostBound {
    const fn ax(a: wrela_admit::cas::AxisBound) -> wrela_spec::AxisBound {
        wrela_spec::AxisBound {
            lin_num: a.lin_num,
            lin_den: a.lin_den,
            log_mul: a.log_mul,
            quad_mul: a.quad_mul,
            const_val: a.const_val,
        }
    }
    wrela_spec::CostBound {
        alu: ax(c.alu),
        mem: ax(c.mem),
        branch: ax(c.branch),
        mul_div: ax(c.mul_div),
    }
}

// ---------------------------------------------------------------------------
// Tier 2A SecretScrubber (extends Tier 1 SecretMask with CheckedSpec extraction)
// ---------------------------------------------------------------------------

fn ty_is_secret(ty: &TypeExpr, adts: &BTreeMap<&str, Vec<&TypeExpr>>, depth: usize) -> bool {
    if depth == 0 || ty.is_secret() {
        return true;
    }
    match ty {
        TypeExpr::Graded { inner, .. } | TypeExpr::Option { inner } | TypeExpr::Dist { inner } => {
            ty_is_secret(&inner.node, adts, depth - 1)
        }
        TypeExpr::Array { elem, .. } | TypeExpr::Set { elem, .. } | TypeExpr::Chan { elem } => {
            ty_is_secret(&elem.node, adts, depth - 1)
        }
        TypeExpr::Map { key, val, .. } => {
            ty_is_secret(&key.node, adts, depth - 1) || ty_is_secret(&val.node, adts, depth - 1)
        }
        TypeExpr::Result { ok, err } => {
            ty_is_secret(&ok.node, adts, depth - 1)
                || err
                    .as_ref()
                    .is_some_and(|e| ty_is_secret(&e.node, adts, depth - 1))
        }
        TypeExpr::Named(n) => adts
            .get(n.as_str())
            .is_some_and(|ts| ts.iter().any(|t| ty_is_secret(t, adts, depth - 1))),
        _ => false,
    }
}

/// Declarative ABI secrecy guard derived solely from typed `CheckedSpec` + `--secret-fields`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SecretScrubber {
    mask: SecretMask,
}

impl SecretScrubber {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn from_mask(mask: SecretMask) -> Self {
        Self { mask }
    }
    pub fn as_mask(&self) -> &SecretMask {
        &self.mask
    }
    pub fn into_mask(self) -> SecretMask {
        self.mask
    }
    pub fn from_indices(indices: impl IntoIterator<Item = usize>) -> Self {
        let mut s = Self::new();
        s.add_word_indices(indices);
        s
    }
    pub fn from_indices_csv(csv: &str) -> Result<Self, String> {
        Ok(Self::from_indices(parse_secret_fields_csv(csv)?))
    }
    pub fn from_checked_spec(checked: &CheckedSpec, _source: Option<&str>) -> Self {
        let mut s = Self::new();
        s.add_from_checked_spec(checked, None);
        s
    }
    pub fn add_word_index(&mut self, idx: usize) {
        self.mask.word_indices.insert(idx);
    }
    pub fn add_word_indices(&mut self, indices: impl IntoIterator<Item = usize>) {
        self.mask.word_indices.extend(indices);
    }
    pub fn add_handler_arg(&mut self, cmd_id: u64, arg_idx: usize) {
        self.mask.handler_args.insert((cmd_id, arg_idx));
    }
    pub fn add_secret_reply_cmd(&mut self, cmd_id: u64) {
        self.mask.secret_reply_cmds.insert(cmd_id);
    }
    pub fn add_secret_effect_arg(&mut self, port: impl Into<String>, arg_idx: usize) {
        self.mask.secret_effect_args.insert((port.into(), arg_idx));
    }

    pub fn add_from_checked_spec(&mut self, checked: &CheckedSpec, _source: Option<&str>) {
        self.add_word_indices(checked.secret_word_indices().iter().copied());
        let mut adts: BTreeMap<&str, Vec<&TypeExpr>> = BTreeMap::new();
        for item in &checked.ast.items {
            match item {
                TopItem::Struct(s) => {
                    adts.insert(&s.name.node, s.fields.iter().map(|f| &f.ty.node).collect());
                }
                TopItem::Enum(e) => {
                    adts.insert(
                        &e.name.node,
                        e.variants
                            .iter()
                            .flat_map(|v| v.payload_types.iter().map(|p| &p.node))
                            .collect(),
                    );
                }
                TopItem::Vocab(v) => {
                    for vi in &v.items {
                        if let VocabItem::Struct(s) = vi {
                            adts.insert(
                                &s.name.node,
                                s.fields.iter().map(|f| &f.ty.node).collect(),
                            );
                        } else if let VocabItem::Enum(e) = vi {
                            adts.insert(
                                &e.name.node,
                                e.variants
                                    .iter()
                                    .flat_map(|va| va.payload_types.iter().map(|p| &p.node))
                                    .collect(),
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        let (sec, hs, mut csec, mut crep) = (
            |ty: &TypeExpr| ty_is_secret(ty, &adts, 32),
            checked.handlers(),
            Vec::<(String, String, usize)>::new(),
            Vec::<(String, String)>::new(),
        );
        for item in &checked.ast.items {
            if let TopItem::Machine(m) = item {
                for e in &m.effects {
                    for (i, p) in e.params.iter().enumerate() {
                        if sec(&p.ty.node) {
                            self.add_secret_effect_arg(&e.name.node, i);
                        }
                    }
                }
                for h in &m.handlers {
                    let cmd = hs
                        .iter()
                        .find(|hm| hm.name == h.name.node)
                        .map(|hm| hm.cmd_id);
                    for (i, p) in h.params.iter().enumerate() {
                        if sec(&p.ty.node) {
                            csec.push((m.name.node.clone(), h.name.node.clone(), i));
                            self.mask.handler_name_args.insert((h.name.node.clone(), i));
                            if let Some(c) = cmd {
                                self.add_handler_arg(c, i);
                            }
                        }
                    }
                    if sec(&h.ok_type.node) {
                        crep.push((m.name.node.clone(), h.name.node.clone()));
                        self.mask.secret_reply_handlers.insert(h.name.node.clone());
                        if let Some(c) = cmd {
                            self.add_secret_reply_cmd(c);
                        }
                    }
                }
            }
        }
        for item in &checked.ast.items {
            if let TopItem::Compose(c) = item {
                for eh in &c.exposed_handlers {
                    let cmd = hs
                        .iter()
                        .find(|hm| hm.name == eh.name.node)
                        .map(|hm| hm.cmd_id);
                    for (i, p) in eh.params.iter().enumerate() {
                        if sec(&p.ty.node) {
                            self.mask
                                .handler_name_args
                                .insert((eh.name.node.clone(), i));
                            if let Some(cid) = cmd {
                                self.add_handler_arg(cid, i);
                            }
                        }
                    }
                    if let Some(mn) = c
                        .uses
                        .iter()
                        .find(|u| u.alias.node == eh.dst_alias.node)
                        .map(|u| &u.machine.node)
                        .or_else(|| {
                            c.spawns
                                .iter()
                                .find(|s| s.alias.node == eh.dst_alias.node)
                                .map(|s| &s.machine.node)
                        })
                    {
                        for (ci, da) in eh.dst_args.iter().enumerate() {
                            if csec
                                .iter()
                                .any(|(m, h, a)| m == mn && h == &eh.dst_handler.node && *a == ci)
                                && let Some(ei) =
                                    eh.params.iter().position(|p| p.name.node == da.node)
                            {
                                self.mask
                                    .handler_name_args
                                    .insert((eh.name.node.clone(), ei));
                                if let Some(cid) = cmd {
                                    self.add_handler_arg(cid, ei);
                                }
                            }
                        }
                        if crep
                            .iter()
                            .any(|(m, h)| m == mn && h == &eh.dst_handler.node)
                        {
                            self.mask.secret_reply_handlers.insert(eh.name.node.clone());
                            if let Some(cid) = cmd {
                                self.add_secret_reply_cmd(cid);
                            }
                        }
                    }
                }
            }
        }
    }

    pub fn merge(&self, o: &Self) -> Self {
        Self {
            mask: SecretMask {
                word_indices: self
                    .mask
                    .word_indices
                    .union(&o.mask.word_indices)
                    .copied()
                    .collect(),
                handler_args: self
                    .mask
                    .handler_args
                    .union(&o.mask.handler_args)
                    .copied()
                    .collect(),
                handler_name_args: self
                    .mask
                    .handler_name_args
                    .union(&o.mask.handler_name_args)
                    .cloned()
                    .collect(),
                secret_reply_cmds: self
                    .mask
                    .secret_reply_cmds
                    .union(&o.mask.secret_reply_cmds)
                    .copied()
                    .collect(),
                secret_reply_handlers: self
                    .mask
                    .secret_reply_handlers
                    .union(&o.mask.secret_reply_handlers)
                    .cloned()
                    .collect(),
                secret_effect_args: self
                    .mask
                    .secret_effect_args
                    .union(&o.mask.secret_effect_args)
                    .cloned()
                    .collect(),
            },
        }
    }
    pub fn is_empty(&self) -> bool {
        self.mask.is_empty()
    }
    pub fn is_secret_word(&self, idx: usize) -> bool {
        self.mask.is_secret_word(idx)
    }
    pub fn is_secret_handler_arg(&self, cmd_id: u64, arg_idx: usize) -> bool {
        self.mask.handler_args.contains(&(cmd_id, arg_idx))
    }
    pub fn is_secret_handler_arg_for(&self, cmd_id: u64, hname: &str, arg_idx: usize) -> bool {
        self.mask.is_secret_handler_arg_for(cmd_id, hname, arg_idx)
    }
    pub fn is_secret_reply(&self, cmd_id: u64, hname: &str) -> bool {
        self.mask.is_secret_reply(cmd_id, hname)
    }
    pub fn is_secret_effect_arg(&self, port: &str, arg_idx: usize) -> bool {
        self.mask.is_secret_effect_arg(port, arg_idx)
    }
    pub fn effect_secret_arg_mask(&self, port: &str, arity: usize) -> u8 {
        self.mask.effect_secret_arg_mask(port, arity)
    }
    pub fn secret_word_indices(&self) -> Vec<usize> {
        self.mask.secret_word_indices()
    }
    pub fn scrub_state_slice(&self, state: &[u64]) -> JsonValue {
        self.mask.scrub_state_slice(state)
    }
    pub fn scrub_reply(&self, cmd_id: u64, hname: &str, reply: u64) -> JsonValue {
        if self.is_secret_reply(cmd_id, hname) {
            JsonValue::from(REDACTED_SECRET_MARKER)
        } else {
            JsonValue::Uint(reply)
        }
    }
    pub fn scrub_effect_args(&self, port: &str, args: &[u64]) -> JsonValue {
        JsonValue::Array(
            args.iter()
                .enumerate()
                .map(|(i, &a)| {
                    if self.is_secret_effect_arg(port, i) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(a)
                    }
                })
                .collect(),
        )
    }
    pub fn scrub_effect_args_strings(&self, port: &str, args: &[u64]) -> Vec<String> {
        args.iter()
            .enumerate()
            .map(|(i, &a)| {
                if self.is_secret_effect_arg(port, i) {
                    REDACTED_SECRET_MARKER.to_string()
                } else {
                    a.to_string()
                }
            })
            .collect()
    }
    pub fn scrub_event_args_for_handler(
        &self,
        cmd_id: u64,
        hname: &str,
        args: &[u64; 3],
        arity: usize,
    ) -> JsonValue {
        JsonValue::Array(
            (0..arity.min(3))
                .map(|i| {
                    if self.is_secret_handler_arg_for(cmd_id, hname, i) {
                        JsonValue::from(REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(args[i])
                    }
                })
                .collect(),
        )
    }
    pub fn redacted_arg_indices_for_handler(
        &self,
        cmd_id: u64,
        hname: &str,
        arity: usize,
    ) -> Vec<usize> {
        (0..arity.min(3))
            .filter(|&i| self.is_secret_handler_arg_for(cmd_id, hname, i))
            .collect()
    }
}

pub fn secret_mask_to_json(m: &SecretMask) -> JsonValue {
    JsonValue::object(vec![
        (
            "word_indices",
            JsonValue::Array(
                m.word_indices
                    .iter()
                    .copied()
                    .map(JsonValue::from)
                    .collect(),
            ),
        ),
        (
            "handler_args",
            JsonValue::Array(
                m.handler_args
                    .iter()
                    .map(|&(c, i)| JsonValue::Array(vec![JsonValue::Uint(c), JsonValue::from(i)]))
                    .collect(),
            ),
        ),
        (
            "handler_name_args",
            JsonValue::Array(
                m.handler_name_args
                    .iter()
                    .map(|(h, i)| {
                        JsonValue::Array(vec![JsonValue::from(h.as_str()), JsonValue::from(*i)])
                    })
                    .collect(),
            ),
        ),
        (
            "secret_reply_cmds",
            JsonValue::Array(
                m.secret_reply_cmds
                    .iter()
                    .copied()
                    .map(JsonValue::Uint)
                    .collect(),
            ),
        ),
        (
            "secret_reply_handlers",
            JsonValue::Array(
                m.secret_reply_handlers
                    .iter()
                    .map(|h| JsonValue::from(h.as_str()))
                    .collect(),
            ),
        ),
        (
            "secret_effect_args",
            JsonValue::Array(
                m.secret_effect_args
                    .iter()
                    .map(|(p, i)| {
                        JsonValue::Array(vec![JsonValue::from(p.as_str()), JsonValue::from(*i)])
                    })
                    .collect(),
            ),
        ),
    ])
}

/// Converts a checked `.wrela` `machine`/`compose` spec into Tier 1 plain-data `MachineRuntimeMeta`.
pub fn machine_meta_from_checked(
    checked: &CheckedSpec,
    scrubber: &SecretScrubber,
) -> MachineRuntimeMeta {
    let fields = checked.state_fields();
    let mut durable_word_indices = Vec::new();
    let mut schema_fields = Vec::with_capacity(fields.len());
    for f in fields {
        let is_secret = checked.spec_meta.secret_fields.iter().any(|s| s == &f.name)
            || (f.offset..f.offset + f.word_count)
                .any(|idx| scrubber.as_mask().is_secret_word(idx));
        let durability = if is_secret {
            CheckpointFieldDurability::Secret
        } else if f.durability == Durability::Durable {
            CheckpointFieldDurability::Durable
        } else {
            CheckpointFieldDurability::Ephemeral
        };
        if f.durability == Durability::Durable {
            for off in 0..f.word_count {
                durable_word_indices.push(f.offset + off);
            }
        }
        schema_fields.push(CheckpointFieldSchema {
            name: f.name.clone(),
            ty: format!("{:?}", f.ty),
            word_count: f.word_count,
            durability,
        });
    }
    let allow_zkr = checked.spec_meta.has_extended_behavior
        && checked
            .spec_meta
            .target_isa
            .as_deref()
            .is_some_and(|isa| isa.to_ascii_lowercase().contains("zkr"));
    MachineRuntimeMeta {
        spec_name: checked.name().to_string(),
        behavior_id: spec_to_admit_behavior_id(checked.behavior_id),
        deploy_id: spec_to_admit_deploy_id(checked.deploy_id),
        state_word_count: checked.lowered.state_word_count(),
        durable_word_indices,
        default_init_words: default_init_state(fields),
        abi_secret_indices: checked.secret_word_indices().to_vec(),
        secret_mask: scrubber.as_mask().clone(),
        handlers: checked
            .handlers()
            .iter()
            .map(|h| HandlerDesc {
                cmd_id: h.cmd_id,
                name: h.name.clone(),
                arg_count: h.arg_count,
            })
            .collect(),
        effects: checked
            .effect_decls()
            .iter()
            .map(|e| EffectDesc {
                tag: e.tag,
                name: e.name.clone(),
                arity: e.arity,
            })
            .collect(),
        max_effects: checked.max_effects() as usize,
        allow_zkr,
        canonical_handler_abi: false,
        schema_fields: Some(schema_fields),
    }
}

/// Serializes `MachineRuntimeMeta` to JSON for passing `--meta <file>` to standalone `wrela-serve-core`.
pub fn machine_meta_to_json(m: &MachineRuntimeMeta) -> JsonValue {
    let mut entries = vec![
        ("schema_version", JsonValue::Uint(1)),
        ("spec_name", JsonValue::from(m.spec_name.as_str())),
        ("behavior_id", JsonValue::Str(m.behavior_id.to_hex())),
        ("deploy_id", JsonValue::Str(m.deploy_id.to_hex())),
        ("state_word_count", JsonValue::from(m.state_word_count)),
        (
            "durable_word_indices",
            JsonValue::Array(
                m.durable_word_indices
                    .iter()
                    .copied()
                    .map(JsonValue::from)
                    .collect(),
            ),
        ),
        (
            "default_init_words",
            JsonValue::Array(
                m.default_init_words
                    .iter()
                    .copied()
                    .map(JsonValue::Uint)
                    .collect(),
            ),
        ),
        (
            "abi_secret_indices",
            JsonValue::Array(
                m.abi_secret_indices
                    .iter()
                    .copied()
                    .map(JsonValue::from)
                    .collect(),
            ),
        ),
        ("secret_mask", secret_mask_to_json(&m.secret_mask)),
        (
            "handlers",
            JsonValue::Array(
                m.handlers
                    .iter()
                    .map(|h| {
                        JsonValue::object(vec![
                            ("cmd_id", JsonValue::Uint(h.cmd_id)),
                            ("name", JsonValue::from(h.name.as_str())),
                            ("arg_count", JsonValue::from(h.arg_count)),
                        ])
                    })
                    .collect(),
            ),
        ),
        (
            "effects",
            JsonValue::Array(
                m.effects
                    .iter()
                    .map(|e| {
                        JsonValue::object(vec![
                            ("tag", JsonValue::Uint(e.tag)),
                            ("name", JsonValue::from(e.name.as_str())),
                            ("arity", JsonValue::from(e.arity)),
                        ])
                    })
                    .collect(),
            ),
        ),
        ("max_effects", JsonValue::from(m.max_effects)),
        ("allow_zkr", JsonValue::Bool(m.allow_zkr)),
        (
            "canonical_handler_abi",
            JsonValue::Bool(m.canonical_handler_abi),
        ),
    ];
    if let Some(ref sf) = m.schema_fields {
        entries.push((
            "schema_fields",
            JsonValue::Array(sf.iter().map(CheckpointFieldSchema::to_json).collect()),
        ));
    }
    JsonValue::object(entries)
}

// ---------------------------------------------------------------------------
// State domain validation & durable/ephemeral reconstruction
// ---------------------------------------------------------------------------

pub fn default_init_state(fields: &[StateFieldMeta]) -> Vec<u64> {
    let total_words: usize = fields.iter().map(|f| f.word_count).sum();
    let mut state = vec![0u64; total_words];
    for f in fields {
        if f.init_words.len() == f.word_count {
            state[f.offset..f.offset + f.word_count].copy_from_slice(&f.init_words);
        }
    }
    state
}

pub fn extract_durable_words(state: &[u64], fields: &[StateFieldMeta]) -> Vec<u64> {
    let mut out = Vec::new();
    for f in fields {
        if f.durability == Durability::Durable {
            let Some(end) = f.offset.checked_add(f.word_count) else {
                continue;
            };
            if let Some(slice) = state.get(f.offset..end) {
                out.extend_from_slice(slice);
            } else if let Some(partial) = state.get(f.offset..) {
                out.extend_from_slice(partial);
            }
        }
    }
    out
}

pub fn reconstruct_state_from_durable(
    durable_words: &[u64],
    fields: &[StateFieldMeta],
) -> Result<Vec<u64>, String> {
    let expected: usize = fields
        .iter()
        .filter(|f| f.durability == Durability::Durable)
        .map(|f| f.word_count)
        .sum();
    if durable_words.len() != expected {
        return Err(format!(
            "state file durable_words length ({}) does not match spec durable word count ({expected})",
            durable_words.len()
        ));
    }
    let mut state = default_init_state(fields);
    let mut cursor = 0usize;
    for f in fields {
        if f.durability == Durability::Durable {
            state[f.offset..f.offset + f.word_count]
                .copy_from_slice(&durable_words[cursor..cursor + f.word_count]);
            cursor += f.word_count;
        }
    }
    Ok(state)
}

fn eval_arith_u64(op: ArithOp, a: u64, b: u64) -> u64 {
    match op {
        ArithOp::Add => a.wrapping_add(b),
        ArithOp::Sub => a.wrapping_sub(b),
        ArithOp::Mul => a.wrapping_mul(b),
        ArithOp::Div => a.checked_div(b).unwrap_or(0),
        ArithOp::Mod => a.checked_rem(b).unwrap_or(a),
        ArithOp::BitAnd => a & b,
        ArithOp::BitOr => a | b,
        ArithOp::BitXor => a ^ b,
        ArithOp::Shl => a.wrapping_shl((b % 64) as u32),
        ArithOp::Shr => a.wrapping_shr((b % 64) as u32),
        ArithOp::Min => a.min(b),
        ArithOp::Max => a.max(b),
    }
}
const fn eval_cmp_u64(op: CmpOp, a: u64, b: u64) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

struct StateEvalCtx<'a> {
    fields: &'a [StateFieldMeta],
    state: &'a [u64],
    bvars: Vec<u64>,
    steps_remaining: usize,
}
impl<'a> StateEvalCtx<'a> {
    fn new(fields: &'a [StateFieldMeta], state: &'a [u64]) -> Self {
        Self {
            fields,
            state,
            bvars: Vec::new(),
            steps_remaining: MAX_DOMAIN_EVAL_STEPS,
        }
    }
    fn tick(&mut self) -> Result<(), String> {
        if self.steps_remaining == 0 {
            return Err(format!(
                "state invariant evaluation exceeded step limit ({MAX_DOMAIN_EVAL_STEPS})"
            ));
        }
        self.steps_remaining -= 1;
        Ok(())
    }
    fn read_state_field(&self, field_idx: usize, elem_idx: u64) -> u64 {
        let Some(f) = self.fields.get(field_idx) else {
            return 0;
        };
        let Ok(idx) = usize::try_from(elem_idx) else {
            return 0;
        };
        if idx < f.word_count {
            self.state.get(f.offset + idx).copied().unwrap_or(0)
        } else {
            0
        }
    }
    fn eval_expr(&mut self, expr: &WExpr, depth: usize) -> Result<u64, String> {
        if depth > MAX_DOMAIN_EVAL_DEPTH {
            return Err(format!(
                "state invariant expression exceeded recursion depth limit ({MAX_DOMAIN_EVAL_DEPTH})"
            ));
        }
        self.tick()?;
        match expr {
            WExpr::Lit(v) => Ok(*v),
            WExpr::Scalar(_) | WExpr::ArrLen(_) | WExpr::OutWord(_) => Ok(0),
            WExpr::ArrElem { idx, .. } => {
                let _ = self.eval_expr(idx, depth + 1)?;
                Ok(0)
            }
            WExpr::State { field_idx, idx } | WExpr::OldState { field_idx, idx } => {
                let e = self.eval_expr(idx, depth + 1)?;
                Ok(self.read_state_field(*field_idx, e))
            }
            WExpr::BVar(d) => Ok(if *d < self.bvars.len() {
                self.bvars[self.bvars.len() - 1 - *d]
            } else {
                0
            }),
            WExpr::BinOp { op, lhs, rhs } => {
                let (a, b) = (
                    self.eval_expr(lhs, depth + 1)?,
                    self.eval_expr(rhs, depth + 1)?,
                );
                Ok(eval_arith_u64(*op, a, b))
            }
            WExpr::Bit { word, bit_idx } => {
                let (w, b) = (
                    self.eval_expr(word, depth + 1)?,
                    self.eval_expr(bit_idx, depth + 1)?,
                );
                Ok(u64::from(b < 64 && ((w >> b) & 1) != 0))
            }
            WExpr::SetBit { word, bit_idx } => {
                let (w, b) = (
                    self.eval_expr(word, depth + 1)?,
                    self.eval_expr(bit_idx, depth + 1)?,
                );
                Ok(if b < 64 { w | (1u64 << b) } else { w })
            }
            WExpr::ClearBit { word, bit_idx } => {
                let (w, b) = (
                    self.eval_expr(word, depth + 1)?,
                    self.eval_expr(bit_idx, depth + 1)?,
                );
                Ok(if b < 64 { w & !(1u64 << b) } else { w })
            }
            WExpr::Popcount(w) => Ok(u64::from(self.eval_expr(w, depth + 1)?.count_ones())),
            WExpr::Ite {
                cond,
                then_expr,
                else_expr,
            } => {
                if self.eval_pred(cond, depth + 1)? {
                    self.eval_expr(then_expr, depth + 1)
                } else {
                    self.eval_expr(else_expr, depth + 1)
                }
            }
            WExpr::LetIn { val, body } => {
                let v = self.eval_expr(val, depth + 1)?;
                self.bvars.push(v);
                let r = self.eval_expr(body, depth + 1);
                self.bvars.pop();
                r
            }
            WExpr::SumRange { lo, hi, body } => {
                let (l, h) = (
                    self.eval_expr(lo, depth + 1)?,
                    self.eval_expr(hi, depth + 1)?,
                );
                let mut acc = 0u64;
                if l < h {
                    let count = h - l;
                    if count > self.steps_remaining as u64 {
                        return Err(format!(
                            "state invariant sumRange iteration count ({count}) exceeds remaining step limit ({})",
                            self.steps_remaining
                        ));
                    }
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let val = self.eval_expr(body, depth + 1);
                        self.bvars.pop();
                        acc = acc.wrapping_add(val?);
                    }
                }
                Ok(acc)
            }
            WExpr::CountRange { lo, hi, body } => {
                let (l, h) = (
                    self.eval_expr(lo, depth + 1)?,
                    self.eval_expr(hi, depth + 1)?,
                );
                let mut acc = 0u64;
                if l < h {
                    let count = h - l;
                    if count > self.steps_remaining as u64 {
                        return Err(format!(
                            "state invariant countRange iteration count ({count}) exceeds remaining step limit ({})",
                            self.steps_remaining
                        ));
                    }
                    for step in 0..count {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let matched = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if matched? {
                            acc = acc.wrapping_add(1);
                        }
                    }
                }
                Ok(acc)
            }
        }
    }
    fn eval_pred(&mut self, pred: &WPred, depth: usize) -> Result<bool, String> {
        if depth > MAX_DOMAIN_EVAL_DEPTH {
            return Err(format!(
                "state invariant predicate exceeded recursion depth limit ({MAX_DOMAIN_EVAL_DEPTH})"
            ));
        }
        self.tick()?;
        match pred {
            WPred::Tt => Ok(true),
            WPred::Ff => Ok(false),
            WPred::Cmp { op, lhs, rhs } => {
                let (a, b) = (
                    self.eval_expr(lhs, depth + 1)?,
                    self.eval_expr(rhs, depth + 1)?,
                );
                Ok(eval_cmp_u64(*op, a, b))
            }
            WPred::Not(p) => Ok(!self.eval_pred(p, depth + 1)?),
            WPred::And(p, q) => Ok(self.eval_pred(p, depth + 1)? && self.eval_pred(q, depth + 1)?),
            WPred::Or(p, q) => Ok(self.eval_pred(p, depth + 1)? || self.eval_pred(q, depth + 1)?),
            WPred::Imp(p, q) => Ok(!self.eval_pred(p, depth + 1)? || self.eval_pred(q, depth + 1)?),
            WPred::Iff(p, q) => Ok(self.eval_pred(p, depth + 1)? == self.eval_pred(q, depth + 1)?),
            WPred::ForallR { lo, hi, body } => {
                let (l, h) = (
                    self.eval_expr(lo, depth + 1)?,
                    self.eval_expr(hi, depth + 1)?,
                );
                if l < h {
                    for step in 0..(h - l) {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if !ok? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            WPred::ExistsR { lo, hi, body } => {
                let (l, h) = (
                    self.eval_expr(lo, depth + 1)?,
                    self.eval_expr(hi, depth + 1)?,
                );
                if l < h {
                    for step in 0..(h - l) {
                        self.tick()?;
                        self.bvars.push(l.wrapping_add(step));
                        let ok = self.eval_pred(body, depth + 1);
                        self.bvars.pop();
                        if ok? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            WPred::LetIn { val, body } => {
                let v = self.eval_expr(val, depth + 1)?;
                self.bvars.push(v);
                let r = self.eval_pred(body, depth + 1);
                self.bvars.pop();
                r
            }
        }
    }
}

fn validate_field_type_bounds(
    fields: &[StateFieldMeta],
    state: &[u64],
    label: &str,
    scrubber: &SecretScrubber,
    word_offset: usize,
) -> Result<(), String> {
    for field in fields {
        let Some(&w) = state.get(field.offset) else {
            continue;
        };
        let is_sec = scrubber.is_secret_word(word_offset.saturating_add(field.offset));
        match field.ty {
            Type::Bitset { width } if width < 64 && (w >> width) != 0 => {
                let v = if is_sec {
                    REDACTED_SECRET_MARKER.to_string()
                } else {
                    format!("0x{w:x}")
                };
                return Err(format!(
                    "input {v} for field '{}' violates {label}: bit >= width ({width}) is set",
                    field.name
                ));
            }
            Type::Bool if w > 1 => {
                let v = if is_sec {
                    REDACTED_SECRET_MARKER.to_string()
                } else {
                    w.to_string()
                };
                return Err(format!(
                    "input {v} for Bool field '{}' violates {label}: expected 0 or 1",
                    field.name
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

fn validate_machine_domain(
    m: &LoweredMachineSpec,
    state: &[u64],
    label: &str,
    scope: &str,
    scrubber: &SecretScrubber,
    offset: usize,
) -> Result<(), String> {
    if state.len() != m.state_word_count {
        return Err(format!(
            "input violates {label}: expected exactly {} state word(s) for '{scope}', got {}",
            m.state_word_count,
            state.len()
        ));
    }
    if m.state_word_count > MAX_ARRAY_LEN as usize {
        return Err(format!(
            "{label} violation: state_word_count ({}) exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
            m.state_word_count
        ));
    }
    if m.max_effects > MAX_EFFECTS {
        return Err(format!(
            "{label} violation: max_effects ({}) exceeds MAX_EFFECTS ({MAX_EFFECTS})",
            m.max_effects
        ));
    }
    validate_field_type_bounds(&m.fields, state, label, scrubber, offset)?;
    for (idx, inv) in m.invariants.iter().enumerate() {
        let mut ctx = StateEvalCtx::new(&m.fields, state);
        if !ctx.eval_pred(inv, 0)? {
            return Err(format!(
                "state violates {label} invariant #{idx} of '{scope}'"
            ));
        }
    }
    Ok(())
}

pub fn validate_state_domain(lowered: &LoweredSpec, state: &[u64]) -> Result<(), String> {
    validate_state_domain_with_scrubber(lowered, state, &SecretScrubber::new())
}

pub fn validate_state_domain_with_scrubber(
    lowered: &LoweredSpec,
    state: &[u64],
    scrubber: &SecretScrubber,
) -> Result<(), String> {
    match lowered {
        LoweredSpec::Pure(p) => Err(format!(
            "state domain validation requires a `machine` or `compose` specification; '{}' is a pure `spec`",
            p.name
        )),
        LoweredSpec::Machine(m) => {
            validate_machine_domain(m, state, "machineDomain", &m.name, scrubber, 0)
        }
        LoweredSpec::Compose(c) => {
            if state.len() != c.state_word_count {
                return Err(format!(
                    "input violates composeDomain: expected exactly {} state word(s) for '{}', got {}",
                    c.state_word_count,
                    c.name,
                    state.len()
                ));
            }
            if c.state_word_count > MAX_ARRAY_LEN as usize {
                return Err(format!(
                    "composeDomain violation: state_word_count ({}) exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
                    c.state_word_count
                ));
            }
            if c.max_hops > MAX_HOPS_LIMIT {
                return Err(format!(
                    "composeDomain violation: max_hops ({}) exceeds MAX_HOPS_LIMIT ({MAX_HOPS_LIMIT})",
                    c.max_hops
                ));
            }
            if c.max_effects > MAX_EFFECTS {
                return Err(format!(
                    "composeDomain violation: max_effects ({}) exceeds MAX_EFFECTS ({MAX_EFFECTS})",
                    c.max_effects
                ));
            }
            validate_field_type_bounds(&c.flattened_fields, state, "composeDomain", scrubber, 0)?;
            let mut offset = 0usize;
            for (ci, child) in c.children.iter().enumerate() {
                let end = offset
                    .checked_add(child.state_word_count)
                    .ok_or("composeDomain violation: child slice offset overflow")?;
                if end > state.len() {
                    return Err(format!(
                        "composeDomain violation: child #{ci} slice [{offset}..{end}) exceeds state length {}",
                        state.len()
                    ));
                }
                let alias = c
                    .child_aliases
                    .get(ci)
                    .map(String::as_str)
                    .unwrap_or(&child.name);
                validate_machine_domain(
                    child,
                    &state[offset..end],
                    "composeDomain",
                    &format!("{}.{alias}", c.name),
                    scrubber,
                    offset,
                )?;
                offset = end;
            }
            for (idx, inv) in c.invariants.iter().enumerate() {
                let mut ctx = StateEvalCtx::new(&c.flattened_fields, state);
                if !ctx.eval_pred(inv, 0)? {
                    return Err(format!(
                        "state violates composeDomain invariant #{idx} of '{}'",
                        c.name
                    ));
                }
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Shadow restart state sidecar (`<state_file>.shadows.json`, Tier 2A only)
// ---------------------------------------------------------------------------

pub fn shadow_state_path(state_file: &Path) -> PathBuf {
    let mut os: OsString = state_file.as_os_str().to_os_string();
    os.push(".shadows.json");
    PathBuf::from(os)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedShadowState {
    pub behavior_id: BehaviorId,
    pub seq: u64,
    pub durable_words: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ShadowStateFile {
    pub shadows: BTreeMap<String, PersistedShadowState>,
}

impl ShadowStateFile {
    pub fn load_or_empty(path: &Path) -> Result<Self, String> {
        if !reject_symlink_or_non_regular(path, "shadow state file")? {
            return Ok(Self::default());
        }
        let val =
            parse_json(&fs::read_to_string(path).map_err(|e| {
                format!("failed to read shadow state file {}: {e}", path.display())
            })?)
            .map_err(|e| format!("malformed shadow state file {}: {e}", path.display()))?;
        if val.req_u64("schema_version")? != 1 {
            return Err("unsupported shadow state file schema_version".into());
        }
        let mut shadows = BTreeMap::new();
        for (sid, sv) in val.req_object("shadows")?.as_object().unwrap_or(&[]) {
            let behavior_id = BehaviorId::from_hex(sv.req_str("behavior_id")?)
                .map_err(|e| format!("invalid shadow '{sid}' behavior_id: {e}"))?;
            let seq = sv.req_u64("seq")?;
            let durable_words = sv
                .req_array("durable_words")?
                .iter()
                .map(|w| {
                    w.as_u64()
                        .ok_or_else(|| format!("shadow '{sid}' durable_words must be u64"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            shadows.insert(
                sid.clone(),
                PersistedShadowState {
                    behavior_id,
                    seq,
                    durable_words,
                },
            );
        }
        Ok(Self { shadows })
    }
    pub fn save_atomic(&self, path: &Path) -> Result<(), String> {
        let entries = self
            .shadows
            .iter()
            .map(|(sid, st)| {
                (
                    sid.clone(),
                    JsonValue::object(vec![
                        ("behavior_id", JsonValue::Str(st.behavior_id.to_hex())),
                        ("seq", JsonValue::Uint(st.seq)),
                        (
                            "durable_words",
                            JsonValue::Array(
                                st.durable_words
                                    .iter()
                                    .copied()
                                    .map(JsonValue::Uint)
                                    .collect(),
                            ),
                        ),
                    ]),
                )
            })
            .collect();
        let doc = JsonValue::object(vec![
            ("schema_version", JsonValue::Uint(1)),
            ("shadows", JsonValue::Object(entries)),
        ]);
        atomic_write_private(path, doc.to_pretty_string().as_bytes())
            .map_err(|e| format!("atomic shadow state persistence failed: {e}"))
    }
}

// ---------------------------------------------------------------------------
// SidecarFrame wire parser & unidirectional stream server for Tier 2A daemons
// ---------------------------------------------------------------------------

fn parse_u64_vec(v: &JsonValue, k: &str) -> Result<Vec<u64>, String> {
    v.req_array(k)?
        .iter()
        .map(|x| {
            x.as_u64()
                .ok_or_else(|| format!("{k} elements must be u64"))
        })
        .collect()
}
fn parse_usize_vec(v: &JsonValue, k: &str) -> Result<Vec<usize>, String> {
    v.req_array(k)?
        .iter()
        .map(|x| {
            usize::try_from(
                x.as_u64()
                    .ok_or_else(|| format!("{k} elements must be u64"))?,
            )
            .map_err(|_| format!("{k} overflow"))
        })
        .collect()
}

pub fn parse_sidecar_frame(v: &JsonValue) -> Result<SidecarFrame, String> {
    let ver = v.req_u64("schema_version")?;
    if ver != SIDECAR_FRAME_SCHEMA_VERSION {
        return Err(format!("unsupported SidecarFrame schema_version {ver}"));
    }
    match v.req_str("kind")? {
        "run_start" => {
            let rc = parse_u64_vec(v, "representative_cost")?;
            if rc.len() != 4 {
                return Err("representative_cost must have 4 elements".into());
            }
            Ok(SidecarFrame::RunStart(Box::new(SidecarRunMeta {
                spec_name: v.req_str("spec_name")?.to_string(),
                behavior_id: AdmitBehaviorId::from_hex(v.req_str("behavior_id")?)
                    .map_err(|e| e.to_string())?,
                deploy_id: AdmitDeployId::from_hex(v.req_str("deploy_id")?)
                    .map_err(|e| e.to_string())?,
                receipt_id: AdmitDigest::from_hex(v.req_str("receipt_id")?)
                    .map_err(|e| e.to_string())?,
                bin_digest: AdmitDigest::from_hex(v.req_str("bin_digest")?)
                    .map_err(|e| e.to_string())?,
                kernel_id: CoreKernelId::from_hex(v.req_str("kernel_id")?)
                    .map_err(|e| e.to_string())?,
                state_word_count: usize::try_from(v.req_u64("state_word_count")?)
                    .map_err(|_| "state_word_count overflow")?,
                representative_cost: CostVec {
                    alu: rc[0],
                    mem: rc[1],
                    branch: rc[2],
                    mul_div: rc[3],
                },
                cost_bound: CostBound::parse(v.req_str("cost_bound_csv")?)?,
            })))
        }
        "event" => {
            let pa = parse_u64_vec(v, "public_args")?;
            if pa.len() != 3 {
                return Err("public_args must have 3 elements".into());
            }
            Ok(SidecarFrame::Event(Box::new(SidecarEventFrame {
                spec_name: v.req_str("spec_name")?.to_string(),
                behavior_id: AdmitBehaviorId::from_hex(v.req_str("behavior_id")?)
                    .map_err(|e| e.to_string())?,
                deploy_id: AdmitDeployId::from_hex(v.req_str("deploy_id")?)
                    .map_err(|e| e.to_string())?,
                receipt_id: AdmitDigest::from_hex(v.req_str("receipt_id")?)
                    .map_err(|e| e.to_string())?,
                kernel_id: CoreKernelId::from_hex(v.req_str("kernel_id")?)
                    .map_err(|e| e.to_string())?,
                event_seq: v.req_u64("event_seq")?,
                cmd: v.req_u64("cmd")?,
                handler_name: v.req_str("handler_name")?.to_string(),
                handler_by_name: v
                    .get("handler_by_name")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned),
                handler_arity: usize::try_from(v.req_u64("handler_arity")?)
                    .map_err(|_| "handler_arity overflow")?,
                public_args: [pa[0], pa[1], pa[2]],
                redacted_arg_indices: parse_usize_vec(v, "redacted_arg_indices")?,
                explicit_entropy_seed: v.get("explicit_entropy_seed").and_then(JsonValue::as_u64),
                decision: v.req_str("decision")?.to_string(),
                status: v.req_u64("status")?,
                reply: v.req_u64("reply")?,
                reply_redacted: v
                    .get("reply_redacted")
                    .and_then(JsonValue::as_bool)
                    .unwrap_or(false),
                durable_seq: v.req_u64("durable_seq")?,
                public_pre_state: parse_u64_vec(v, "public_pre_state")?,
                public_post_state: parse_u64_vec(v, "public_post_state")?,
                redacted_word_indices: parse_usize_vec(v, "redacted_word_indices")?,
                effects: v
                    .req_array("effects")?
                    .iter()
                    .map(DispatchedEffect::from_json)
                    .collect::<Result<Vec<_>, _>>()?,
                primary_exec_us: v.req_u64("primary_exec_us")?,
                total_latency_us: v.req_u64("total_latency_us")?,
                fsync_us: v.req_u64("fsync_us")?,
            })))
        }
        "run_end" => Ok(SidecarFrame::RunEnd {
            spec_name: v.req_str("spec_name")?.to_string(),
            total_events: v.req_u64("total_events")?,
            accepted_events: v.req_u64("accepted_events")?,
            rejected_events: v.req_u64("rejected_events")?,
            capability_denials: v.req_u64("capability_denials")?,
            effects_dispatched: v.req_u64("effects_dispatched")?,
            durable_seq: v.req_u64("durable_seq")?,
        }),
        other => Err(format!("unknown SidecarFrame kind '{other}'")),
    }
}

/// Transport source for standalone Tier 2A sidecar daemons (`wrela-telemetryd`, `wrela-shadowd`, `wrela-adapterd`).
#[derive(Debug, Clone)]
pub enum SidecarInputSource {
    ListenTcp(String),
    #[cfg(unix)]
    ListenUnix(PathBuf),
    Pipe(PathBuf),
    Stdin,
}

/// Streams newline-delimited `SidecarFrame`s from a unidirectional reader into `on_frame`.
pub fn consume_sidecar_reader<R: Read, F: FnMut(SidecarFrame) -> Result<(), String>>(
    reader: R,
    mut on_frame: F,
) -> Result<u64, String> {
    let mut br = BufReader::new(reader);
    let mut buf = Vec::new();
    let mut count = 0u64;
    loop {
        buf.clear();
        let n = br
            .by_ref()
            .take((MAX_SIDECAR_FRAME_BYTES as u64) + 1)
            .read_until(b'\n', &mut buf)
            .map_err(|e| format!("sidecar stream read error: {e}"))?;
        if n == 0 {
            break;
        }
        if buf.len() > MAX_SIDECAR_FRAME_BYTES {
            return Err(format!(
                "sidecar frame exceeds MAX_SIDECAR_FRAME_BYTES ({MAX_SIDECAR_FRAME_BYTES})"
            ));
        }
        let line = std::str::from_utf8(&buf)
            .map_err(|e| format!("invalid UTF-8 sidecar frame: {e}"))?
            .trim();
        if line.is_empty() {
            continue;
        }
        let frame = parse_sidecar_frame(
            &parse_json(line).map_err(|e| format!("malformed SidecarFrame JSON: {e}"))?,
        )?;
        on_frame(frame)?;
        count += 1;
    }
    Ok(count)
}

fn path_has_cas_component(path: &Path) -> bool {
    path.components()
        .any(|c| matches!(c, Component::Normal(s) if s == ".cas"))
}

/// Validates that a sidecar daemon input transport path (`--listen-unix` or `--pipe`)
/// never overlaps `--cas` or any `.cas` directory component.
pub fn validate_sidecar_input_source(
    source: &SidecarInputSource,
    cas_root: Option<&Path>,
) -> Result<(), String> {
    let (path, label) = match source {
        #[cfg(unix)]
        SidecarInputSource::ListenUnix(p) => (p.as_path(), "--listen-unix"),
        SidecarInputSource::Pipe(p) => (p.as_path(), "--pipe"),
        SidecarInputSource::ListenTcp(_) | SidecarInputSource::Stdin => return Ok(()),
    };
    if path.as_os_str().is_empty() {
        return Err(format!("invalid empty {label} path"));
    }
    if path_has_cas_component(path) {
        return Err(format!(
            "refusing {label} '{}' overlapping pure-verified '.cas' directory",
            path.display()
        ));
    }
    let canon = canonicalize_with_existing_ancestor(path)?;
    if path_has_cas_component(&canon) {
        return Err(format!(
            "refusing {label} '{}' overlapping pure-verified '.cas' directory",
            path.display()
        ));
    }
    if let Some(cas) = cas_root {
        let _ = reject_path_overlapping_cas(path, label, cas, false)?;
    }
    Ok(())
}

/// Accepts one unidirectional sidecar connection (or opens a pipe/stdin), announces `LISTENING <addr>`
/// when bound to TCP/Unix, and streams all `SidecarFrame`s until EOF.
pub fn run_sidecar_input_loop<F: FnMut(SidecarFrame) -> Result<(), String>>(
    source: &SidecarInputSource,
    on_frame: F,
) -> Result<u64, String> {
    validate_sidecar_input_source(source, None)?;
    match source {
        SidecarInputSource::ListenTcp(raw) => {
            let addr = parse_loopback_addr(raw)?;
            let listener = TcpListener::bind(addr)
                .map_err(|e| format!("failed to bind sidecar TCP {addr}: {e}"))?;
            let local = listener
                .local_addr()
                .map_err(|e| format!("sidecar local_addr failed: {e}"))?;
            println!("LISTENING {local}");
            io::stdout()
                .flush()
                .map_err(|e| format!("stdout flush failed: {e}"))?;
            let (stream, _) = listener
                .accept()
                .map_err(|e| format!("sidecar TCP accept failed: {e}"))?;
            consume_sidecar_reader(stream, on_frame)
        }
        #[cfg(unix)]
        SidecarInputSource::ListenUnix(path) => {
            use std::os::unix::fs::FileTypeExt;
            match fs::symlink_metadata(path) {
                Ok(meta) => {
                    if !meta.file_type().is_socket() {
                        return Err(format!(
                            "refusing --listen-unix '{}': existing path is not a Unix socket",
                            path.display()
                        ));
                    }
                    fs::remove_file(path).map_err(|e| {
                        format!(
                            "failed to remove stale sidecar unix socket {}: {e}",
                            path.display()
                        )
                    })?;
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(format!(
                        "failed to inspect sidecar unix path {}: {e}",
                        path.display()
                    ));
                }
            }
            let listener = UnixListener::bind(path)
                .map_err(|e| format!("failed to bind sidecar unix {}: {e}", path.display()))?;
            println!("LISTENING {}", path.display());
            io::stdout()
                .flush()
                .map_err(|e| format!("stdout flush failed: {e}"))?;
            let (stream, _) = listener
                .accept()
                .map_err(|e| format!("sidecar unix accept failed: {e}"))?;
            let res = consume_sidecar_reader(stream, on_frame);
            if fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_socket()) {
                let _ = fs::remove_file(path);
            }
            res
        }
        SidecarInputSource::Pipe(path) => {
            let f = File::open(path)
                .map_err(|e| format!("failed to open sidecar pipe {}: {e}", path.display()))?;
            consume_sidecar_reader(f, on_frame)
        }
        SidecarInputSource::Stdin => consume_sidecar_reader(io::stdin(), on_frame),
    }
}

/// Helper to derive a deterministic fallback replay seed from `(behavior_id, cmd, scrubbed_args)`.
pub fn derive_deterministic_seed(
    behavior_id: BehaviorId,
    cmd: u64,
    scrubbed_args: [u64; 3],
) -> u64 {
    let mut h = wrela_spec::Hasher::new();
    h.update_domain("wrela.serve.replay_seed");
    h.update_len_prefixed(behavior_id.as_bytes());
    h.update_len_prefixed(&cmd.to_le_bytes());
    for a in scrubbed_args {
        h.update_len_prefixed(&a.to_le_bytes());
    }
    let dig = h.finalize();
    let b = dig.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}
