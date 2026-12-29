//! Non-TCB challenge/refutation/lift Lean source emitters, Stage-2 checker payload wire
//! encoder, stdlib source collector, process timeout helper, and export constant scanner.
//!
//! All mathematical soundness checking happens strictly inside the standalone Tier 0A
//! `wrela-admit` binary.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Output;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::cas::{CasStore, validate_stdlib_module_name};
use wrela_admit::elf::MAX_INPUT_WORDS;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::Digest;
use wrela_spec::{
    CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound, LoweredSpec, MAX_PROGRAM_WORDS,
    emit_wrela_spec_lean, encode_cost_bound_wire, encode_spec_wire,
};

pub const MAX_CAPTURE_BYTES: usize = 32 * 1024 * 1024;
pub const BWRAP_TMPFS_SIZE_BYTES: &str = "67108864";

pub fn app_challenge_names() -> (&'static [&'static str], &'static [&'static str]) {
    (CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StdlibMount {
    pub module_name: String,
    pub olean_path: Option<PathBuf>,
    pub source_bytes: Option<Vec<u8>>,
}

impl StdlibMount {
    pub fn from_olean_with_source(
        module_name: impl Into<String>,
        olean_path: PathBuf,
        source_bytes: Vec<u8>,
    ) -> Self {
        Self {
            module_name: module_name.into(),
            olean_path: Some(olean_path),
            source_bytes: Some(source_bytes),
        }
    }
    pub fn from_source(module_name: impl Into<String>, source_bytes: Vec<u8>) -> Self {
        Self {
            module_name: module_name.into(),
            olean_path: None,
            source_bytes: Some(source_bytes),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckerMode {
    Root,
    VerifiedK1(Digest),
}

impl CheckerMode {
    pub fn parse(raw: &str) -> Result<Self, String> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("root") {
            return Ok(Self::Root);
        }
        Digest::from_hex(s)
            .map(Self::VerifiedK1)
            .map_err(|e| format!("invalid --checker '{s}': {e}"))
    }
}

pub fn verify_checker_mode(
    mode: &CheckerMode,
    cas: &CasStore,
    expected_core_kernel_id: CoreKernelId,
) -> Result<(), String> {
    match mode {
        CheckerMode::Root => Ok(()),
        CheckerMode::VerifiedK1(bin_digest) => cas
            .verify_checker_head(*bin_digest, expected_core_kernel_id)
            .map(|_| ())
            .map_err(|e| e.to_string()),
    }
}

pub fn encode_checker_payload(
    spec: &LoweredSpec,
    cand_words: &[u32],
    cand_bound: &CostBound,
    proof_payload: &[u64],
) -> Result<Vec<u64>, String> {
    if cand_words.is_empty() || cand_words.len() > MAX_PROGRAM_WORDS {
        return Err(format!(
            "candidate word count {} outside valid ABI range 1..={MAX_PROGRAM_WORDS}",
            cand_words.len()
        ));
    }
    let cost_wire = encode_cost_bound_wire(cand_bound).map_err(|e| e.to_string())?;
    let spec_wire = encode_spec_wire(spec);
    let mut wire = Vec::with_capacity(
        spec_wire.len() + cost_wire.len() + 1 + cand_words.len().div_ceil(2) + proof_payload.len(),
    );
    wire.extend_from_slice(&spec_wire);
    wire.extend_from_slice(&cost_wire);
    wire.push(cand_words.len() as u64);
    for chunk in cand_words.chunks(2) {
        let lo = chunk[0] as u64;
        let hi = chunk.get(1).copied().unwrap_or(0) as u64;
        wire.push(lo | (hi << 32));
    }
    wire.extend_from_slice(proof_payload);
    if wire.len() > MAX_INPUT_WORDS {
        return Err(format!(
            "encoded checker input wire ({} words) exceeds MAX_INPUT_WORDS ({MAX_INPUT_WORDS})",
            wire.len()
        ));
    }
    Ok(wire)
}

pub fn emit_refute_challenge_lean(spec: &LoweredSpec) -> Result<String, String> {
    let spec_term = emit_wrela_spec_lean(spec);
    let trimmed = spec_term.trim();
    if trimmed.is_empty() {
        return Err("refutation spec term must be non-empty".to_string());
    }
    Ok(format!(
        "import WrelaCore.Constitution.Lift\n\n\
theorem spec_impossible :\n\
    WrelaCore.Constitution.Lift.SpecImpossible ({trimmed}) := sorry\n"
    ))
}

pub fn emit_lift_challenge_lean(
    spec: &LoweredSpec,
    words: &[u32],
    cost: &CostBound,
) -> Result<String, String> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(format!(
            "lifted binary length ({} words) outside 1..={MAX_PROGRAM_WORDS}",
            words.len()
        ));
    }
    if !cost.is_valid() {
        return Err("lifted CostBound must have linear denominator >= 1 on every axis".to_string());
    }
    let spec_term = emit_wrela_spec_lean(spec);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    Ok(format!(
        "import WrelaCore.Constitution.Lift\n\n\
def liftedWords : List (BitVec 32) := sorry\n\n\
def liftedCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem lifted_words_exact :\n\
    liftedWords = [{words_list}] := sorry\n\n\
theorem lifted_cost_exact :\n\
    liftedCostBound = {cost_literal} := sorry\n\n\
theorem lifted_total_correct_base_to_ext :\n\
    WrelaCore.Constitution.TotalCorrect {spec_term} liftedWords liftedCostBound → \
    WrelaCore.Constitution.Lift.TotalCorrectLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) liftedWords liftedCostBound := sorry\n\n\
theorem lifted_within_budget_base_to_ext :\n\
    WrelaCore.Constitution.WithinBudget {spec_term} liftedCostBound → \
    WrelaCore.Constitution.Lift.WithinBudgetLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) ({{ maxStepsPerChunk := none, expectedBound := none }} : WrelaCore.Constitution.Lift.DeployBudget) liftedWords liftedCostBound := sorry\n"
    ))
}

pub fn emit_lift_solution_lean(
    spec: &LoweredSpec,
    words: &[u32],
    cost: &CostBound,
) -> Result<String, String> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(format!(
            "lifted binary length ({} words) outside 1..={MAX_PROGRAM_WORDS}",
            words.len()
        ));
    }
    if !cost.is_valid() {
        return Err("lifted CostBound must have linear denominator >= 1 on every axis".to_string());
    }
    let spec_term = emit_wrela_spec_lean(spec);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();
    Ok(format!(
        "import WrelaCore.Constitution.Lift\n\n\
def liftedWords : List (BitVec 32) := [{words_list}]\n\n\
def liftedCostBound : WrelaCore.Constitution.CostBound := {cost_literal}\n\n\
theorem lifted_words_exact :\n\
    liftedWords = [{words_list}] := rfl\n\n\
theorem lifted_cost_exact :\n\
    liftedCostBound = {cost_literal} := rfl\n\n\
theorem lifted_total_correct_base_to_ext :\n\
    WrelaCore.Constitution.TotalCorrect {spec_term} liftedWords liftedCostBound → \
    WrelaCore.Constitution.Lift.TotalCorrectLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) liftedWords liftedCostBound :=\n  \
WrelaCore.Constitution.Lift.totalCorrect_lift {spec_term} liftedWords liftedCostBound\n\n\
theorem lifted_within_budget_base_to_ext :\n\
    WrelaCore.Constitution.WithinBudget {spec_term} liftedCostBound → \
    WrelaCore.Constitution.Lift.WithinBudgetLifted (WrelaCore.Constitution.Lift.liftBaseSpec {spec_term}) ({{ maxStepsPerChunk := none, expectedBound := none }} : WrelaCore.Constitution.Lift.DeployBudget) liftedWords liftedCostBound :=\n  \
WrelaCore.Constitution.Lift.withinBudget_lift {spec_term} liftedWords liftedCostBound\n"
    ))
}

pub fn collect_stdlib_sources(path: &Path) -> Result<Vec<(String, Vec<u8>)>, String> {
    if path.is_file() {
        let name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("invalid stdlib path {}", path.display()))?
            .to_string();
        validate_stdlib_module_name(&name)?;
        let bytes =
            fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        return Ok(vec![(name, bytes)]);
    }
    if path.is_dir() {
        let mut entries = Vec::new();
        for entry_res in
            fs::read_dir(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?
        {
            let entry = entry_res.map_err(|e| format!("failed to read {}: {e}", path.display()))?;
            let p = entry.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("lean") {
                let name = p
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .ok_or_else(|| format!("invalid stdlib filename {}", p.display()))?
                    .to_string();
                validate_stdlib_module_name(&name)?;
                let bytes =
                    fs::read(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
                entries.push((name, bytes));
            }
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        return Ok(entries);
    }
    Err(format!("stdlib path does not exist: {}", path.display()))
}

fn read_pipe_bounded<R: Read>(
    mut pipe: R,
    cap: usize,
    overflow: Arc<AtomicBool>,
) -> (Vec<u8>, bool) {
    let (mut buf, mut ch, mut trunc) = (Vec::new(), [0u8; 8192], false);
    loop {
        match pipe.read(&mut ch) {
            Ok(0) => break,
            Ok(n) if !trunc => {
                let rem = cap.saturating_sub(buf.len());
                if n <= rem {
                    buf.extend_from_slice(&ch[..n]);
                } else {
                    buf.extend_from_slice(&ch[..rem]);
                    trunc = true;
                    overflow.store(true, Ordering::Relaxed);
                }
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    (buf, trunc)
}

pub fn wait_with_timeout(
    child: std::process::Child,
    work_dir: &Path,
    timeout: Duration,
) -> Result<Output, String> {
    wait_with_timeout_bounded(child, work_dir, timeout, MAX_CAPTURE_BYTES)
}

pub fn wait_with_timeout_bounded(
    mut child: std::process::Child,
    work_dir: &Path,
    timeout: Duration,
    cap: usize,
) -> Result<Output, String> {
    let op = child
        .stdout
        .take()
        .ok_or_else(|| format!("missing stdout pipe at {}", work_dir.display()))?;
    let ep = child
        .stderr
        .take()
        .ok_or_else(|| format!("missing stderr pipe at {}", work_dir.display()))?;
    let (oo, eo) = (
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    );
    let (oo2, eo2) = (Arc::clone(&oo), Arc::clone(&eo));
    let oh = thread::spawn(move || read_pipe_bounded(op, cap, oo2));
    let eh = thread::spawn(move || read_pipe_bounded(ep, cap, eo2));
    let start = Instant::now();
    let status = loop {
        if oo.load(Ordering::Relaxed) || eo.load(Ordering::Relaxed) {
            let _ = child.kill();
            let _ = child.wait();
            let _ = oh.join();
            let _ = eh.join();
            return Err(format!(
                "sandboxed process exceeded maximum capture limit of {cap} bytes"
            ));
        }
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if start.elapsed() >= timeout => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = oh.join();
                let _ = eh.join();
                return Err(format!(
                    "sandboxed process exceeded wall-clock timeout of {} s",
                    timeout.as_secs()
                ));
            }
            Ok(None) => thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = child.kill();
                let _ = oh.join();
                let _ = eh.join();
                return Err(format!(
                    "error waiting on child at {}: {e}",
                    work_dir.display()
                ));
            }
        }
    };
    let ((stdout, ot), (stderr, et)) =
        (oh.join().unwrap_or_default(), eh.join().unwrap_or_default());
    if ot || et {
        return Err(format!(
            "sandboxed process exceeded maximum capture limit of {cap} bytes"
        ));
    }
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}

fn parse_lean_name_segs(name: &str) -> Vec<String> {
    let bytes = name.as_bytes();
    let (mut segs, mut cur, mut i) = (Vec::new(), String::new(), 0usize);
    while i < bytes.len() {
        if name[i..].starts_with('«') {
            let open = '«'.len_utf8();
            let rest = &name[i + open..];
            if let Some(rel) = rest.find('»') {
                cur.push_str(&rest[..rel]);
                i += open + rel + '»'.len_utf8();
                continue;
            }
            cur.push_str(rest);
            break;
        }
        if bytes[i] == b'.' {
            if !cur.is_empty() {
                segs.push(std::mem::take(&mut cur));
            }
            i += 1;
            continue;
        }
        let ch = name[i..].chars().next().unwrap();
        cur.push(ch);
        i += ch.len_utf8();
    }
    if !cur.is_empty() {
        segs.push(cur);
    }
    segs
}

/// Non-TCB export reachability helper used by `wrela distill` to account for parent stdlib
/// module MDL charging. Soundness-critical export checks happen inside `wrela-admit`.
pub fn export_references_any_const_from_roots(
    export_ndjson: &[u8],
    root_decl_names: &[&str],
    lib_consts: &[String],
) -> bool {
    if lib_consts.is_empty() || root_decl_names.is_empty() {
        return false;
    }
    let Ok(text) = std::str::from_utf8(export_ndjson) else {
        return false;
    };
    let mut names: BTreeMap<u64, Vec<String>> = BTreeMap::from([(0, Vec::new())]);
    let mut exprs: BTreeMap<u64, (Vec<u64>, Vec<u64>)> = BTreeMap::new();
    let mut decls: BTreeMap<u64, (Vec<u64>, Vec<u64>)> = BTreeMap::new();

    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let Ok(val) = parse_json(line) else {
            return false;
        };
        if let Some(nid) = val.get("in").and_then(JsonValue::as_u64) {
            if let Some(o) = val.get("str")
                && let (Some(pre), Some(seg)) = (
                    o.get("pre").and_then(JsonValue::as_u64),
                    o.get("str").and_then(JsonValue::as_str),
                )
            {
                let mut s = names.get(&pre).cloned().unwrap_or_default();
                s.push(seg.to_string());
                names.insert(nid, s);
            } else if let Some(o) = val.get("num")
                && let (Some(pre), Some(num)) = (
                    o.get("pre").and_then(JsonValue::as_u64),
                    o.get("i").and_then(JsonValue::as_u64),
                )
            {
                let mut s = names.get(&pre).cloned().unwrap_or_default();
                s.push(num.to_string());
                names.insert(nid, s);
            }
            continue;
        }
        if let Some(eid) = val.get("ie").and_then(JsonValue::as_u64) {
            let (mut ce, mut cn) = (Vec::new(), Vec::new());
            if let Some(nid) = val
                .get("const")
                .and_then(|o| o.get("name"))
                .and_then(JsonValue::as_u64)
            {
                cn.push(nid);
            } else if let Some(o) = val.get("app") {
                for k in ["fn", "arg"] {
                    if let Some(id) = o.get(k).and_then(JsonValue::as_u64) {
                        ce.push(id);
                    }
                }
            } else if let Some(o) = val.get("lam").or_else(|| val.get("forallE")) {
                for k in ["type", "body"] {
                    if let Some(id) = o.get(k).and_then(JsonValue::as_u64) {
                        ce.push(id);
                    }
                }
            } else if let Some(o) = val.get("letE") {
                for k in ["type", "value", "body"] {
                    if let Some(id) = o.get(k).and_then(JsonValue::as_u64) {
                        ce.push(id);
                    }
                }
            } else if let Some(o) = val.get("proj") {
                if let Some(tn) = o.get("typeName").and_then(JsonValue::as_u64) {
                    cn.push(tn);
                }
                if let Some(e) = o
                    .get("struct")
                    .or_else(|| o.get("expr"))
                    .and_then(JsonValue::as_u64)
                {
                    ce.push(e);
                }
            } else if let Some(e) = val
                .get("mdata")
                .and_then(|o| o.get("expr"))
                .and_then(JsonValue::as_u64)
            {
                ce.push(e);
            }
            exprs.insert(eid, (ce, cn));
            continue;
        }
        for key in ["thm", "def", "opaque"] {
            if let Some(o) = val.get(key)
                && let Some(nid) = o.get("name").and_then(JsonValue::as_u64)
            {
                let e = decls.entry(nid).or_default();
                for fk in ["type", "value"] {
                    if let Some(id) = o.get(fk).and_then(JsonValue::as_u64) {
                        e.0.push(id);
                    }
                }
            }
        }
        if let Some(ind) = val.get("inductive") {
            for ak in ["types", "ctors", "recs"] {
                for item in ind.get(ak).and_then(JsonValue::as_array).unwrap_or(&[]) {
                    if let Some(nid) = item.get("name").and_then(JsonValue::as_u64) {
                        let e = decls.entry(nid).or_default();
                        if let Some(ty) = item.get("type").and_then(JsonValue::as_u64) {
                            e.0.push(ty);
                        }
                        if let Some(ii) = item.get("induct").and_then(JsonValue::as_u64) {
                            e.1.push(ii);
                        }
                        for c in item
                            .get("ctors")
                            .and_then(JsonValue::as_array)
                            .unwrap_or(&[])
                        {
                            if let Some(cid) = c.as_u64() {
                                e.1.push(cid);
                            }
                        }
                        for r in item
                            .get("rules")
                            .and_then(JsonValue::as_array)
                            .unwrap_or(&[])
                        {
                            if let Some(cid) = r.get("ctor").and_then(JsonValue::as_u64) {
                                e.1.push(cid);
                            }
                            if let Some(rhs) = r.get("rhs").and_then(JsonValue::as_u64) {
                                e.0.push(rhs);
                            }
                        }
                    }
                }
            }
        }
    }

    let targets: BTreeSet<Vec<String>> = lib_consts
        .iter()
        .map(|c| parse_lean_name_segs(c))
        .filter(|s| !s.is_empty())
        .collect();
    let root_sets: BTreeSet<Vec<String>> = root_decl_names
        .iter()
        .map(|r| parse_lean_name_segs(r))
        .filter(|s| !s.is_empty())
        .collect();
    let (mut vd, mut ve, mut dq, mut eq) = (
        BTreeSet::new(),
        BTreeSet::new(),
        VecDeque::new(),
        VecDeque::new(),
    );
    for &id in decls.keys() {
        if names.get(&id).is_some_and(|s| root_sets.contains(s)) && vd.insert(id) {
            dq.push_back(id);
        }
    }
    loop {
        if let Some(did) = dq.pop_front() {
            if names.get(&did).is_some_and(|s| targets.contains(s)) {
                return true;
            }
            if let Some((es, cs)) = decls.get(&did) {
                for &eid in es {
                    if ve.insert(eid) {
                        eq.push_back(eid);
                    }
                }
                for &cid in cs {
                    if vd.insert(cid) {
                        dq.push_back(cid);
                    }
                }
            }
        } else if let Some(eid) = eq.pop_front() {
            if let Some((ce, cn)) = exprs.get(&eid) {
                for &cid in cn {
                    if names.get(&cid).is_some_and(|s| targets.contains(s)) {
                        return true;
                    }
                    if vd.insert(cid) {
                        dq.push_back(cid);
                    }
                }
                for &c in ce {
                    if ve.insert(c) {
                        eq.push_back(c);
                    }
                }
            }
        } else {
            return false;
        }
    }
}
