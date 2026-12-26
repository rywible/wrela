//! Private Tier 0A untrusted Lean source scanning, sandboxed `.olean` `Environment`
//! inspection, and NDJSON export axiom & dependency-graph reachability verification.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::path::Path;

use wrela_admit::json::{JsonValue, parse_json};

use crate::challenge::{
    CHALLENGE_THEOREM_NAMES, CHECKER_THEOREM_NAMES, COMPILER_THEOREM_NAMES, LIFT_THEOREM_NAMES,
    PERMITTED_AXIOMS, REFUTE_THEOREM_NAMES,
};

use super::{
    ComparatorError, DEFAULT_SANDBOX_TIMEOUT, MAX_CAPTURE_BYTES, TempWorkspace, TrustedLeanEnv,
    combine_process_output, ensure_regular_non_symlink, run_in_bwrap_sandbox_for_env,
};

pub fn validate_stdlib_module_name(name: &str) -> Result<(), ComparatorError> {
    wrela_admit::cas::validate_stdlib_module_name(name).map_err(ComparatorError::InvalidInput)
}

fn match_lean_guillemet_ident(s: &str) -> Option<usize> {
    if !s.starts_with('«') { return None; }
    let open = '«'.len_utf8();
    Some(match s[open..].find('»') {
        Some(rel) => open + rel + '»'.len_utf8(),
        None => s.len(),
    })
}

fn strip_lean_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let (mut i, mut block_depth, mut prev_ident) = (0usize, 0usize, false);

    while i < len {
        if block_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' { block_depth += 1; i += 2; }
            else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1; i += 2;
                if block_depth == 0 { out.push(' '); prev_ident = false; }
            } else { i += src[i..].chars().next().unwrap().len_utf8(); }
            continue;
        }
        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' { i += 1; }
            out.push('\n'); prev_ident = false; continue;
        }
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' { block_depth = 1; i += 2; continue; }
        if let Some(glen) = match_lean_guillemet_ident(&src[i..]) {
            out.push_str(&src[i..i + glen]); prev_ident = true; i += glen; continue;
        }
        if !prev_ident && bytes[i] == b'r' {
            let mut hashes = 0usize;
            while i + 1 + hashes < len && bytes[i + 1 + hashes] == b'#' { hashes += 1; }
            if i + 1 + hashes < len && bytes[i + 1 + hashes] == b'"' {
                i += 2 + hashes;
                while i < len {
                    if bytes[i] == b'"' && i + 1 + hashes <= len && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#') {
                        i += 1 + hashes; break;
                    }
                    i += 1;
                }
                out.push_str(" \"\" "); prev_ident = false; continue;
            }
        }
        if bytes[i] == b'"' {
            i += 1;
            let mut esc = false;
            while i < len {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if esc { esc = false; } else if ch == '\\' { esc = true; } else if ch == '"' { break; }
            }
            out.push_str(" \"\" "); prev_ident = false; continue;
        }
        if bytes[i] == b'\'' && !prev_ident && i + 2 < len {
            let char_end = if bytes[i + 1] == b'\\' && i + 3 < len {
                let nc = src[i + 2..].chars().next().unwrap_or(' ');
                if nc == 'x' && i + 5 < len && bytes[i + 3..i + 5].iter().all(u8::is_ascii_hexdigit) && bytes[i + 5] == b'\'' {
                    Some(i + 6)
                } else if nc == 'u' && i + 7 < len && bytes[i + 3..i + 7].iter().all(u8::is_ascii_hexdigit) && bytes[i + 7] == b'\'' {
                    Some(i + 8)
                } else {
                    let e = i + 2 + nc.len_utf8();
                    (bytes.get(e) == Some(&b'\'')).then_some(e + 1)
                }
            } else if bytes[i + 1] != b'\'' && bytes[i + 1] != b'\n' && bytes[i + 1] != b'\r' {
                let e = i + 1 + src[i + 1..].chars().next().unwrap().len_utf8();
                (bytes.get(e) == Some(&b'\'')).then_some(e + 1)
            } else {
                None
            };
            if let Some(next_i) = char_end {
                out.push_str(" '' "); i = next_i; prev_ident = false; continue;
            }
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        prev_ident = ch.is_alphanumeric() || ch == '_' || ch == '\'';
        i += ch.len_utf8();
    }
    out
}

fn scan_balanced_attr_block(stripped: &str, start_after_lbrack: usize) -> (&str, usize) {
    let bytes = stripped.as_bytes();
    let (mut i, mut depth) = (start_after_lbrack, 1usize);
    while i < bytes.len() && depth > 0 {
        if let Some(glen) = match_lean_guillemet_ident(&stripped[i..]) { i += glen; continue; }
        match bytes[i] {
            b'[' => { depth += 1; i += 1; }
            b']' => { depth -= 1; i += 1; }
            _ => i += stripped[i..].chars().next().unwrap().len_utf8(),
        }
    }
    let end = if depth == 0 { i.saturating_sub(1) } else { i };
    (&stripped[start_after_lbrack..end], i)
}

fn check_attr_block_forbidden(label: &str, prefix: &str, block: &str, forbidden_attrs: &[&str]) -> Result<(), ComparatorError> {
    let bytes = block.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(glen) = match_lean_guillemet_ident(&block[i..]) {
            let raw = &block[i..i + glen];
            let inner = raw.strip_prefix('«').and_then(|s| s.strip_suffix('»')).unwrap_or(&raw['«'.len_utf8()..]);
            if forbidden_attrs.contains(&inner) {
                return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden attribute '{prefix}[{inner}]'")));
            }
            i += glen; continue;
        }
        let ch = block[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c2 = block[i..].chars().next().unwrap();
                if c2.is_ascii_alphanumeric() || c2 == '_' { i += c2.len_utf8(); } else { break; }
            }
            let word = &block[start..i];
            if forbidden_attrs.contains(&word) {
                return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden attribute '{prefix}[{word}]'")));
            }
        } else {
            i += ch.len_utf8();
        }
    }
    Ok(())
}

fn check_lean_source_forbidden(
    label: &str,
    src: &str,
    forbidden_keywords: &[&str],
    forbidden_guillemets: &[&str],
) -> Result<(), ComparatorError> {
    const FORBIDDEN_HASH_CMDS: &[&str] = &["eval", "reduce", "guard_msgs"];
    const FORBIDDEN_ATTRS: &[&str] = &[
        "implemented_by", "extern", "csimp", "macro", "elab",
        "term_elab", "command_elab", "tactic", "init", "builtin_init",
    ];
    let stripped = strip_lean_comments_and_strings(src);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if let Some(glen) = match_lean_guillemet_ident(&stripped[i..]) {
            if !forbidden_guillemets.is_empty() {
                let raw = &stripped[i..i + glen];
                let inner = raw.strip_prefix('«').and_then(|s| s.strip_suffix('»')).unwrap_or(&raw['«'.len_utf8()..]);
                if forbidden_guillemets.contains(&inner) {
                    return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden identifier '«{inner}»'")));
                }
            }
            i += glen; continue;
        }
        if bytes[i] == b'#' {
            let mut j = i + 1;
            while j < len && matches!(bytes[j], b' ' | b'\t') { j += 1; }
            if j < len {
                let c = stripped[j..].chars().next().unwrap();
                if c.is_ascii_alphabetic() || c == '_' {
                    let s = j; j += c.len_utf8();
                    while j < len {
                        let c2 = stripped[j..].chars().next().unwrap();
                        if c2.is_ascii_alphanumeric() || c2 == '_' { j += c2.len_utf8(); } else { break; }
                    }
                    let cmd = &stripped[s..j];
                    if FORBIDDEN_HASH_CMDS.contains(&cmd) {
                        return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden compile-time command '#{cmd}'")));
                    }
                }
            }
            i += 1; continue;
        }
        if bytes[i] == b'@' && bytes.get(i + 1) == Some(&b'[') {
            let (block, next_i) = scan_balanced_attr_block(&stripped, i + 2);
            check_attr_block_forbidden(label, "@", block, FORBIDDEN_ATTRS)?;
            i = next_i; continue;
        }
        let ch = stripped[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i; i += ch.len_utf8();
            while i < len {
                let c2 = stripped[i..].chars().next().unwrap();
                if c2.is_ascii_alphanumeric() || c2 == '_' || c2 == '\'' { i += c2.len_utf8(); } else { break; }
            }
            let ident = &stripped[start..i];
            if forbidden_keywords.contains(&ident) {
                return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden construct '{ident}'")));
            }
            if ident == "attribute" {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() { j += 1; }
                if bytes.get(j) == Some(&b'[') {
                    let (block, next_i) = scan_balanced_attr_block(&stripped, j + 1);
                    check_attr_block_forbidden(label, "attribute ", block, FORBIDDEN_ATTRS)?;
                    i = next_i;
                }
            }
            continue;
        }
        i += ch.len_utf8();
    }
    Ok(())
}

pub fn check_stdlib_source_forbidden_constructs(lib_name: &str, lib_src: &str) -> Result<(), ComparatorError> {
    const KWS: &[&str] = &[
        "macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules",
        "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta",
    ];
    check_lean_source_forbidden(&format!("stdlib module '{lib_name}'"), lib_src, KWS, &[])
}

pub fn check_solution_source_forbidden_constructs(solution_src: &str) -> Result<(), ComparatorError> {
    const KWS: &[&str] = &[
        "macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules",
        "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta",
        "opaque", "partial", "unsafe", "implemented_by", "extern", "csimp",
        "ofReduceBool", "native_decide", "bv_decide",
    ];
    const GUIL: &[&str] = &["ofReduceBool", "native_decide", "bv_decide", "implemented_by", "extern", "csimp"];
    check_lean_source_forbidden("Solution.lean", solution_src, KWS, GUIL)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InspectedStdlibModule {
    pub const_names: Vec<String>,
    pub imports: Vec<String>,
}

pub fn inspect_stdlib_module_sandboxed(
    env: &TrustedLeanEnv,
    lib_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    lib_name: &str,
) -> Result<InspectedStdlibModule, ComparatorError> {
    ensure_regular_non_symlink(&lib_ws.join(format!("{lib_name}.olean")))?;
    let inspect_ws = TempWorkspace::create("stdlib_inspect")?;
    let script_path = inspect_ws.path().join("Inspect.lean");
    let script = concat!(
        "import Lean\nopen Lean\n",
        "private def hasForbiddenTypeRef (e : Expr) : Option Name :=\n",
        "  e.getUsedConstants.find? fun c => match c.components with\n",
        "    | `IO :: _ | `EIO :: _ | `Lean :: `Syntax :: _ | `Lean :: `Macro :: _ | `Lean :: `Elab :: _ | `Lean :: `Meta :: _ => true\n",
        "    | _ => false\n",
        "def main (args : List String) : IO Unit := do\n",
        "  let modStr := args.head!\n  initSearchPath (← findSysroot)\n",
        "  let modName := Syntax.decodeNameLit (\"`\" ++ modStr) |>.get!\n",
        "  let env ← importModules #[{ module := modName }] {}\n",
        "  let some idx := env.getModuleIdx? modName | throw (IO.userError s!\"module not found: {modStr}\")\n",
        "  if (Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:csimp\"\n",
        "  if (Lean.Parser.parserExtension.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:syntax_parser\"\n",
        "  if (Lean.Elab.macroAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:macro\"\n",
        "  if (Lean.Elab.Command.commandElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:command_elab\"\n",
        "  if (Lean.Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:term_elab\"\n",
        "  if (Lean.Elab.Tactic.tacticElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:tactic_elab\"\n",
        "  if (Lean.regularInitAttr.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:initialize\"\n",
        "  if (Lean.builtinInitAttr.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:builtin_initialize\"\n",
        "  let mdata := env.header.moduleData[idx]!\n",
        "  for imp in mdata.imports do\n    IO.println s!\"WRELA_IMPORT_JSON:{(Json.mkObj [(\"module\", Json.str imp.module.toString)]).compress}\"\n",
        "  for n in mdata.constNames do\n    if let some ci := env.constants.find? n then\n",
        "      let (kind, nm) := if (Lean.Compiler.getImplementedBy? env n).isSome then (\"implemented_by\", n.toString)\n",
        "        else if Lean.isExtern env n then (\"extern\", n.toString)\n",
        "        else if let some badRef := hasForbiddenTypeRef ci.type then (\"forbidden_meta_type\", s!\"{n} (references {badRef})\")\n",
        "        else (match ci with\n",
        "          | .axiomInfo _ => \"axiom\" | .opaqueInfo _ => \"opaque\" | .quotInfo _ => \"quot\" | .thmInfo _ => \"thm\"\n",
        "          | .defnInfo v => if v.safety == DefinitionSafety.safe then \"def\" else \"unsafe_def\"\n",
        "          | .inductInfo v => if v.isUnsafe then \"unsafe_induct\" else \"induct\"\n",
        "          | .ctorInfo v => if v.isUnsafe then \"unsafe_ctor\" else \"ctor\"\n",
        "          | .recInfo v => if v.isUnsafe then \"unsafe_rec\" else \"rec\", n.toString)\n",
        "      IO.println s!\"WRELA_CONST_JSON:{(Json.mkObj [(\"kind\", Json.str kind), (\"name\", Json.str nm)]).compress}\"\n",
    );
    fs::write(&script_path, script).map_err(|e| ComparatorError::Io { path: Some(script_path.clone()), message: e.to_string() })?;

    let args: Vec<&OsStr> = vec![env.lean_bin.as_os_str(), OsStr::new("--run"), script_path.as_os_str(), OsStr::new(lib_name)];
    let mut extra_ro = vec![inspect_ws.path().to_path_buf()];
    if let Some(ro) = ro_stdlib_dir { extra_ro.push(ro.to_path_buf()); }
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, lib_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox_for_env(env, lib_ws, false, &extra_ro, &args, &env_refs, DEFAULT_SANDBOX_TIMEOUT, MAX_CAPTURE_BYTES)?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed { stage: format!("inspect stdlib {lib_name} (sandboxed)"), stderr: combine_process_output(&output) });
    }

    let (mut all_consts, mut imports, mut has_thm_or_def) = (Vec::new(), Vec::new(), false);
    let (mut seen, mut seen_imports) = (BTreeSet::new(), BTreeSet::new());
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        if let Some(ext_kind) = line.strip_prefix("WRELA_EXT_FORBIDDEN:") {
            return Err(ComparatorError::InvalidInput(format!("stdlib module '{lib_name}' registers forbidden Lean environment extension '{ext_kind}'")));
        }
        if let Some(imp_payload) = line.strip_prefix("WRELA_IMPORT_JSON:") {
            let obj = parse_json(imp_payload).map_err(|e| ComparatorError::MalformedReport(format!("invalid inspector import JSON: {e}")))?;
            let m = obj.req_str("module").map_err(ComparatorError::MalformedReport)?.to_string();
            if seen_imports.insert(m.clone()) { imports.push(m); }
            continue;
        }
        let Some(payload) = line.strip_prefix("WRELA_CONST_JSON:") else { continue; };
        let obj = parse_json(payload).map_err(|e| ComparatorError::MalformedReport(format!("invalid inspector JSON: {e}")))?;
        let kind = obj.req_str("kind").map_err(ComparatorError::MalformedReport)?;
        let name = obj.req_str("name").map_err(ComparatorError::MalformedReport)?.to_string();
        match kind {
            "axiom" | "opaque" | "quot" | "implemented_by" | "extern" | "forbidden_meta_type"
            | "unsafe_def" | "unsafe_induct" | "unsafe_ctor" | "unsafe_rec" => {
                return Err(ComparatorError::InvalidInput(format!("stdlib module '{lib_name}' declares forbidden {kind} constant '{name}'")));
            }
            "thm" | "def" => { has_thm_or_def = true; if seen.insert(name.clone()) { all_consts.push(name); } }
            "induct" | "ctor" | "rec" => { if seen.insert(name.clone()) { all_consts.push(name); } }
            other => return Err(ComparatorError::MalformedReport(format!("unexpected constant kind '{other}' in stdlib '{lib_name}'"))),
        }
    }
    if !has_thm_or_def {
        return Err(ComparatorError::InvalidInput(format!("stdlib module '{lib_name}' declares zero safe theorems or definitions")));
    }
    Ok(InspectedStdlibModule { const_names: all_consts, imports })
}

fn parse_lean_const_name_segments(name: &str) -> Vec<String> {
    let bytes = name.as_bytes();
    let (mut segs, mut cur, mut i) = (Vec::new(), String::new(), 0usize);
    while i < bytes.len() {
        if name[i..].starts_with('«') {
            let open = '«'.len_utf8();
            let rest = &name[i + open..];
            if let Some(rel) = rest.find('»') { cur.push_str(&rest[..rel]); i += open + rel + '»'.len_utf8(); continue; }
            cur.push_str(rest); break;
        }
        if bytes[i] == b'.' {
            if !cur.is_empty() { segs.push(std::mem::take(&mut cur)); }
            i += 1; continue;
        }
        let ch = name[i..].chars().next().unwrap();
        cur.push(ch); i += ch.len_utf8();
    }
    if !cur.is_empty() { segs.push(cur); }
    segs
}

#[derive(Default)]
struct ExprNode { child_exprs: Vec<u64>, const_names: Vec<u64> }
#[derive(Default)]
struct DeclNode { exprs: Vec<u64>, direct_consts: Vec<u64> }
struct ParsedExportGraph {
    names: BTreeMap<u64, Vec<String>>,
    exprs: BTreeMap<u64, ExprNode>,
    decls: BTreeMap<u64, DeclNode>,
    thm_or_def_ids: Vec<u64>,
    axiom_ids: BTreeSet<u64>,
}

fn parse_export_ndjson_graph(export_ndjson: &[u8], axioms_only: bool) -> Result<ParsedExportGraph, ComparatorError> {
    let text = std::str::from_utf8(export_ndjson).map_err(|e| ComparatorError::MalformedReport(format!("NDJSON export is not valid UTF-8: {e}")))?;
    let mut names = BTreeMap::from([(0u64, Vec::new())]);
    let (mut exprs, mut decls) = (BTreeMap::<u64, ExprNode>::new(), BTreeMap::<u64, DeclNode>::new());
    let (mut thm_or_def_ids, mut axiom_ids) = (Vec::<u64>::new(), BTreeSet::<u64>::new());
    const KINDS: &[&str] = &["in", "ie", "il", "axiom", "thm", "def", "opaque", "quot", "inductive"];

    for (line_no, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() { continue; }
        if axioms_only && !line.contains("\\u") && !line.contains("\"in\"") && !line.contains("\"axiom\"") { continue; }
        let val = parse_json(line).map_err(|e| ComparatorError::MalformedReport(format!("malformed NDJSON line {}: {e}", line_no + 1)))?;
        let present: Vec<&str> = KINDS.iter().copied().filter(|&k| val.get(k).is_some()).collect();
        if present.len() > 1 {
            return Err(ComparatorError::MalformedReport(format!("NDJSON line {} combines multiple record kinds [{}]", line_no + 1, present.join(", "))));
        }
        if let Some(nid) = val.get("in").and_then(JsonValue::as_u64) {
            if nid == 0 || names.contains_key(&nid) {
                return Err(ComparatorError::MalformedReport(format!("duplicate or reserved NDJSON name ID {nid} at line {}", line_no + 1)));
            }
            if let Some(o) = val.get("str") && let (Some(pre), Some(seg)) = (o.get("pre").and_then(JsonValue::as_u64), o.get("str").and_then(JsonValue::as_str)) {
                let mut segs = names.get(&pre).cloned().unwrap_or_default(); segs.push(seg.to_string()); names.insert(nid, segs);
            } else if let Some(o) = val.get("num") && let (Some(pre), Some(num)) = (o.get("pre").and_then(JsonValue::as_u64), o.get("i").and_then(JsonValue::as_u64)) {
                let mut segs = names.get(&pre).cloned().unwrap_or_default(); segs.push(num.to_string()); names.insert(nid, segs);
            }
            continue;
        }
        if axioms_only {
            if let Some(nid) = val.get("axiom").and_then(|o| o.get("name")).and_then(JsonValue::as_u64) { axiom_ids.insert(nid); }
            continue;
        }
        if let Some(eid) = val.get("ie").and_then(JsonValue::as_u64) {
            if exprs.contains_key(&eid) {
                return Err(ComparatorError::MalformedReport(format!("duplicate NDJSON expression ID {eid} at line {}", line_no + 1)));
            }
            let mut node = ExprNode::default();
            if let Some(nid) = val.get("const").and_then(|o| o.get("name")).and_then(JsonValue::as_u64) { node.const_names.push(nid); }
            else if let Some(o) = val.get("app") {
                for k in ["fn", "arg"] { if let Some(id) = o.get(k).and_then(JsonValue::as_u64) { node.child_exprs.push(id); } }
            } else if let Some(o) = val.get("lam").or_else(|| val.get("forallE")) {
                for k in ["type", "body"] { if let Some(id) = o.get(k).and_then(JsonValue::as_u64) { node.child_exprs.push(id); } }
            } else if let Some(o) = val.get("letE") {
                for k in ["type", "value", "body"] { if let Some(id) = o.get(k).and_then(JsonValue::as_u64) { node.child_exprs.push(id); } }
            } else if let Some(o) = val.get("proj") {
                if let Some(tn) = o.get("typeName").and_then(JsonValue::as_u64) { node.const_names.push(tn); }
                if let Some(e) = o.get("struct").or_else(|| o.get("expr")).and_then(JsonValue::as_u64) { node.child_exprs.push(e); }
            } else if let Some(e) = val.get("mdata").and_then(|o| o.get("expr")).and_then(JsonValue::as_u64) {
                node.child_exprs.push(e);
            }
            exprs.insert(eid, node);
            continue;
        }
        for key in ["thm", "def", "opaque"] {
            if let Some(o) = val.get(key) && let Some(nid) = o.get("name").and_then(JsonValue::as_u64) {
                let e = decls.entry(nid).or_default();
                for fk in ["type", "value"] { if let Some(id) = o.get(fk).and_then(JsonValue::as_u64) { e.exprs.push(id); } }
                if key != "opaque" { thm_or_def_ids.push(nid); }
            }
        }
        if let Some(o) = val.get("axiom") && let Some(nid) = o.get("name").and_then(JsonValue::as_u64) {
            let e = decls.entry(nid).or_default();
            if let Some(ty) = o.get("type").and_then(JsonValue::as_u64) { e.exprs.push(ty); }
            axiom_ids.insert(nid);
        }
        if let Some(ind) = val.get("inductive") {
            for ak in ["types", "ctors", "recs"] {
                for item in ind.get(ak).and_then(JsonValue::as_array).unwrap_or(&[]) {
                    if let Some(nid) = item.get("name").and_then(JsonValue::as_u64) {
                        let e = decls.entry(nid).or_default();
                        if let Some(ty) = item.get("type").and_then(JsonValue::as_u64) { e.exprs.push(ty); }
                        if let Some(ii) = item.get("induct").and_then(JsonValue::as_u64) { e.direct_consts.push(ii); }
                        for c in item.get("ctors").and_then(JsonValue::as_array).unwrap_or(&[]) {
                            if let Some(cid) = c.as_u64() { e.direct_consts.push(cid); }
                        }
                        for r in item.get("rules").and_then(JsonValue::as_array).unwrap_or(&[]) {
                            if let Some(cid) = r.get("ctor").and_then(JsonValue::as_u64) { e.direct_consts.push(cid); }
                            if let Some(rhs) = r.get("rhs").and_then(JsonValue::as_u64) { e.exprs.push(rhs); }
                        }
                    }
                }
            }
        }
    }
    Ok(ParsedExportGraph { names, exprs, decls, thm_or_def_ids, axiom_ids })
}

fn graph_reaches_any_target(g: &ParsedExportGraph, roots: &[u64], targets: &BTreeSet<Vec<String>>) -> bool {
    let (mut vd, mut ve, mut dq, mut eq) = (BTreeSet::new(), BTreeSet::new(), VecDeque::new(), VecDeque::new());
    for &r in roots { if vd.insert(r) { dq.push_back(r); } }
    loop {
        if let Some(did) = dq.pop_front() {
            if g.names.get(&did).is_some_and(|s| targets.contains(s)) { return true; }
            if let Some(n) = g.decls.get(&did) {
                for &eid in &n.exprs { if ve.insert(eid) { eq.push_back(eid); } }
                for &cid in &n.direct_consts { if vd.insert(cid) { dq.push_back(cid); } }
            }
        } else if let Some(eid) = eq.pop_front() {
            if let Some(n) = g.exprs.get(&eid) {
                for &cid in &n.const_names {
                    if g.names.get(&cid).is_some_and(|s| targets.contains(s)) { return true; }
                    if vd.insert(cid) { dq.push_back(cid); }
                }
                for &c in &n.child_exprs { if ve.insert(c) { eq.push_back(c); } }
            }
        } else { break; }
    }
    false
}

pub fn export_references_any_const_from_roots(export_ndjson: &[u8], root_decl_names: &[&str], lib_consts: &[String]) -> bool {
    if lib_consts.is_empty() || root_decl_names.is_empty() { return false; }
    let Ok(g) = parse_export_ndjson_graph(export_ndjson, false) else { return false; };
    let targets: BTreeSet<Vec<String>> = lib_consts.iter().map(|c| parse_lean_const_name_segments(c)).filter(|s| !s.is_empty()).collect();
    let root_sets: BTreeSet<Vec<String>> = root_decl_names.iter().map(|r| parse_lean_const_name_segments(r)).filter(|s| !s.is_empty()).collect();
    let roots: Vec<u64> = g.decls.keys().copied().filter(|id| g.names.get(id).is_some_and(|s| root_sets.contains(s))).collect();
    !targets.is_empty() && !roots.is_empty() && graph_reaches_any_target(&g, &roots, &targets)
}

#[allow(dead_code)]
pub fn export_references_any_const(export_ndjson: &[u8], lib_consts: &[String]) -> bool {
    if lib_consts.is_empty() { return false; }
    let Ok(g) = parse_export_ndjson_graph(export_ndjson, false) else { return false; };
    let targets: BTreeSet<Vec<String>> = lib_consts.iter().map(|c| parse_lean_const_name_segments(c)).filter(|s| !s.is_empty()).collect();
    if targets.is_empty() { return false; }
    for group in [CHALLENGE_THEOREM_NAMES, CHECKER_THEOREM_NAMES, COMPILER_THEOREM_NAMES, REFUTE_THEOREM_NAMES, LIFT_THEOREM_NAMES] {
        let gs: BTreeSet<Vec<String>> = group.iter().map(|r| parse_lean_const_name_segments(r)).collect();
        let matched: Vec<u64> = g.decls.keys().copied().filter(|id| g.names.get(id).is_some_and(|s| gs.contains(s))).collect();
        if !matched.is_empty() { return graph_reaches_any_target(&g, &matched, &targets); }
    }
    !g.thm_or_def_ids.is_empty() && graph_reaches_any_target(&g, &g.thm_or_def_ids, &targets)
}

pub fn verify_export_axioms_permitted(export_ndjson: &[u8]) -> Result<(), ComparatorError> {
    let parsed = parse_export_ndjson_graph(export_ndjson, true)?;
    let allowed: BTreeSet<Vec<String>> = PERMITTED_AXIOMS.iter().map(|&a| parse_lean_const_name_segments(a)).collect();
    for id in parsed.axiom_ids {
        let segs = parsed.names.get(&id).cloned().unwrap_or_default();
        if !allowed.contains(&segs) {
            return Err(ComparatorError::InvalidInput(format!("exported module contains forbidden axiom '{}'", segs.join("."))));
        }
    }
    Ok(())
}
