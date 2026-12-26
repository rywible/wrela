//! Private Tier 0A untrusted Lean source scanning, strict `Challenge.lean` structural
//! verification, sandboxed `.olean` `Environment` inspection, and NDJSON export axiom &
//! kernel-AST verification.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::path::Path;

use wrela_admit::cas::CostBound;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::parse_lean_header_imports;

use crate::challenge::{PERMITTED_AXIOMS, format_words_lean_list};

use super::{
    ComparatorError, DEFAULT_SANDBOX_TIMEOUT, MAX_CAPTURE_BYTES, TempWorkspace, TrustedLeanEnv,
    combine_process_output, ensure_regular_non_symlink, run_in_bwrap_sandbox_for_env,
};

pub fn validate_stdlib_module_name(name: &str) -> Result<(), ComparatorError> {
    wrela_admit::cas::validate_stdlib_module_name(name).map_err(ComparatorError::InvalidInput)
}

fn match_guil(s: &str) -> Option<usize> {
    if !s.starts_with('«') { return None; }
    let o = '«'.len_utf8();
    Some(match s[o..].find('»') { Some(r) => o + r + '»'.len_utf8(), None => s.len() })
}

/// Matches a Lean string (`"..."`), raw string (`r#"..."#`), or char (`'x'`) literal at `s[i..]`.
fn match_lean_lit(s: &str, i: usize, prev_ident: bool) -> Option<(usize, &'static str)> {
    let (b, len) = (s.as_bytes(), s.len());
    if !prev_ident && b[i] == b'r' {
        let mut h = 0usize;
        while i + 1 + h < len && b[i + 1 + h] == b'#' { h += 1; }
        if i + 1 + h < len && b[i + 1 + h] == b'"' {
            let mut j = i + 2 + h;
            while j < len {
                if b[j] == b'"' && j + 1 + h <= len && b[j + 1..j + 1 + h].iter().all(|&x| x == b'#') { return Some((j + 1 + h, " \"\" ")); }
                j += 1;
            }
            return Some((len, " \"\" "));
        }
    }
    if b[i] == b'"' {
        let (mut j, mut esc) = (i + 1, false);
        while j < len {
            let ch = s[j..].chars().next().unwrap(); j += ch.len_utf8();
            if esc { esc = false; } else if ch == '\\' { esc = true; } else if ch == '"' { break; }
        }
        return Some((j, " \"\" "));
    }
    if b[i] == b'\'' && !prev_ident && i + 2 < len {
        let end = if b[i + 1] == b'\\' && i + 3 < len {
            let nc = s[i + 2..].chars().next().unwrap_or(' ');
            if nc == 'x' && i + 5 < len && b[i + 3..i + 5].iter().all(u8::is_ascii_hexdigit) && b[i + 5] == b'\'' { Some(i + 6) }
            else if nc == 'u' && i + 7 < len && b[i + 3..i + 7].iter().all(u8::is_ascii_hexdigit) && b[i + 7] == b'\'' { Some(i + 8) }
            else { let e = i + 2 + nc.len_utf8(); (b.get(e) == Some(&b'\'')).then_some(e + 1) }
        } else if !matches!(b[i + 1], b'\'' | b'\n' | b'\r') {
            let e = i + 1 + s[i + 1..].chars().next().unwrap().len_utf8();
            (b.get(e) == Some(&b'\'')).then_some(e + 1)
        } else { None };
        if let Some(ni) = end { return Some((ni, " '' ")); }
    }
    None
}

fn strip_lean_comments_ex(src: &str, strip_strings: bool) -> Result<String, ComparatorError> {
    let (bytes, len) = (src.as_bytes(), src.len());
    let (mut out, mut i, mut depth, mut prev_id) = (String::with_capacity(len), 0usize, 0usize, false);
    while i < len {
        if depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' { depth += 1; i += 2; }
            else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' { depth -= 1; i += 2; if depth == 0 { out.push(' '); prev_id = false; } }
            else { i += src[i..].chars().next().unwrap().len_utf8(); }
            continue;
        }
        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' { i += 2; while i < len && bytes[i] != b'\n' { i += 1; } out.push('\n'); prev_id = false; continue; }
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' { depth = 1; i += 2; continue; }
        if let Some(g) = match_guil(&src[i..]) { out.push_str(&src[i..i + g]); prev_id = true; i += g; continue; }
        if let Some((ni, repl)) = match_lean_lit(src, i, prev_id) {
            if strip_strings { out.push_str(repl); } else { out.push_str(&src[i..ni]); }
            i = ni; prev_id = false; continue;
        }
        let ch = src[i..].chars().next().unwrap(); out.push(ch);
        prev_id = ch.is_alphanumeric() || ch == '_' || ch == '\'';
        i += ch.len_utf8();
    }
    if depth > 0 { return Err(ComparatorError::InvalidInput("unclosed Lean block comment '/-'".into())); }
    Ok(out)
}

fn scan_attr_block(s: &str, start: usize) -> (&str, usize) {
    let (b, mut i, mut d) = (s.as_bytes(), start, 1usize);
    while i < b.len() && d > 0 {
        if let Some(g) = match_guil(&s[i..]) { i += g; continue; }
        match b[i] { b'[' => { d += 1; i += 1; } b']' => { d -= 1; i += 1; } _ => i += s[i..].chars().next().unwrap().len_utf8() }
    }
    (&s[start..if d == 0 { i.saturating_sub(1) } else { i }], i)
}

fn check_attr_forbidden(label: &str, prefix: &str, block: &str, forbidden: &[&str]) -> Result<(), ComparatorError> {
    let (b, mut i) = (block.as_bytes(), 0usize);
    while i < b.len() {
        if let Some(g) = match_guil(&block[i..]) {
            let raw = &block[i..i + g];
            let inner = raw.strip_prefix('«').and_then(|s| s.strip_suffix('»')).unwrap_or(&raw['«'.len_utf8()..]);
            if forbidden.contains(&inner) { return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden attribute '{prefix}[{inner}]'"))); }
            i += g; continue;
        }
        let ch = block[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let st = i; i += ch.len_utf8();
            while i < b.len() && { let c = block[i..].chars().next().unwrap(); c.is_ascii_alphanumeric() || c == '_' } { i += 1; }
            if forbidden.contains(&&block[st..i]) { return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden attribute '{prefix}[{}]'",&block[st..i]))); }
        } else { i += ch.len_utf8(); }
    }
    Ok(())
}

fn check_lean_source_forbidden(label: &str, src: &str, kws: &[&str], guils: &[&str], hashes: &[&str]) -> Result<String, ComparatorError> {
    const ATTRS: &[&str] = &["implemented_by", "extern", "csimp", "macro", "elab", "term_elab", "command_elab", "tactic", "init", "builtin_init"];
    let stripped = strip_lean_comments_ex(src, true)?;
    let (b, len, mut i) = (stripped.as_bytes(), stripped.len(), 0usize);
    while i < len {
        if let Some(g) = match_guil(&stripped[i..]) {
            if !guils.is_empty() {
                let raw = &stripped[i..i + g];
                let inner = raw.strip_prefix('«').and_then(|s| s.strip_suffix('»')).unwrap_or(&raw['«'.len_utf8()..]);
                if guils.contains(&inner) { return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden identifier '«{inner}»'"))); }
            }
            i += g; continue;
        }
        if b[i] == b'#' {
            let mut j = i + 1;
            while j < len && matches!(b[j], b' ' | b'\t') { j += 1; }
            if j < len && (b[j].is_ascii_alphabetic() || b[j] == b'_') {
                let st = j; while j < len && (b[j].is_ascii_alphanumeric() || b[j] == b'_') { j += 1; }
                if hashes.contains(&&stripped[st..j]) { return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden compile-time command '#{}'", &stripped[st..j]))); }
            }
            i += 1; continue;
        }
        if b[i] == b'@' && b.get(i + 1) == Some(&b'[') {
            let (blk, ni) = scan_attr_block(&stripped, i + 2);
            check_attr_forbidden(label, "@", blk, ATTRS)?;
            i = ni; continue;
        }
        let ch = stripped[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let st = i; i += ch.len_utf8();
            while i < len && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'\'') { i += 1; }
            let id = &stripped[st..i];
            if kws.contains(&id) { return Err(ComparatorError::InvalidInput(format!("{label} uses forbidden construct '{id}'"))); }
            if id == "attribute" {
                let mut j = i; while j < len && b[j].is_ascii_whitespace() { j += 1; }
                if b.get(j) == Some(&b'[') { let (blk, ni) = scan_attr_block(&stripped, j + 1); check_attr_forbidden(label, "attribute ", blk, ATTRS)?; i = ni; }
            }
            continue;
        }
        i += ch.len_utf8();
    }
    Ok(stripped)
}

pub fn check_stdlib_source_forbidden_constructs(lib_name: &str, lib_src: &str) -> Result<(), ComparatorError> {
    const KWS: &[&str] = &["macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules", "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta"];
    check_lean_source_forbidden(&format!("stdlib module '{lib_name}'"), lib_src, KWS, &[], &["eval", "reduce", "guard_msgs"]).map(|_| ())
}

pub fn check_solution_source_forbidden_constructs(solution_src: &str) -> Result<(), ComparatorError> {
    const KWS: &[&str] = &["macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules", "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta", "opaque", "partial", "unsafe", "implemented_by", "extern", "csimp", "ofReduceBool", "native_decide", "bv_decide"];
    const GUIL: &[&str] = &["ofReduceBool", "native_decide", "bv_decide", "implemented_by", "extern", "csimp"];
    check_lean_source_forbidden("Solution.lean", solution_src, KWS, GUIL, &["eval", "reduce", "guard_msgs"]).map(|_| ())
}

pub fn check_challenge_source_forbidden_constructs(ch_src: &str) -> Result<(), ComparatorError> {
    const KWS: &[&str] = &["macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules", "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta", "opaque", "partial", "unsafe", "implemented_by", "extern", "csimp", "axiom", "ofReduceBool", "native_decide", "bv_decide"];
    const GUIL: &[&str] = &["ofReduceBool", "native_decide", "bv_decide", "implemented_by", "extern", "csimp", "Lean", "Lake", "WrelaCI"];
    const HASH: &[&str] = &["eval", "reduce", "check", "guard_msgs", "print"];
    let stripped = check_lean_source_forbidden("Challenge.lean", ch_src, KWS, GUIL, HASH)?;
    for imp in parse_lean_header_imports(ch_src).map_err(|e| ComparatorError::InvalidInput(format!("Challenge.lean invalid import header: {e}")))? {
        if imp.has_guillemet || matches!(imp.module.split('.').next().unwrap_or(""), "Lean" | "Lake" | "WrelaCI") {
            return Err(ComparatorError::InvalidInput(format!("Challenge.lean forbids importing '{}'", imp.module)));
        }
    }
    let toks: Vec<&str> = stripped.split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '\'' | '.')).filter(|s| !s.is_empty()).collect();
    for p in toks.windows(2) {
        if p[0] == "import" && matches!(p[1].split('.').next().unwrap_or(""), "Lean" | "Lake" | "WrelaCI") {
            return Err(ComparatorError::InvalidInput(format!("Challenge.lean forbids importing '{}'", p[1])));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Strict comment-stripped structural validation for Challenge.lean
// ---------------------------------------------------------------------------

fn norm_ws(s: &str) -> String { s.split_whitespace().collect::<Vec<_>>().join(" ") }
fn is_id_ch(c: char) -> bool { c.is_alphanumeric() || c == '_' || c == '\'' }
fn is_sorry_body(b: &str) -> bool { matches!(norm_ws(b).as_str(), "sorry" | "by sorry") }
fn starts_pred(ty: &str, pred: &str) -> bool { ty.strip_prefix(pred).is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace) || r.starts_with('(')) }
fn has_id(s: &str, target: &str) -> bool { s.split(|c: char| !is_id_ch(c) && c != '.').any(|t| t == target) }

fn parse_strict_challenge_decls(ch_lean: &str, expected: &[(&str, &str)]) -> Result<BTreeMap<String, (String, String)>, ComparatorError> {
    check_challenge_source_forbidden_constructs(ch_lean)?;
    let s = strip_lean_comments_ex(ch_lean, false)?;
    let (b, len, mut i) = (s.as_bytes(), s.len(), 0usize);
    let skip_ws = |i: &mut usize| { while *i < len && s[*i..].chars().next().is_some_and(char::is_whitespace) { *i += s[*i..].chars().next().unwrap().len_utf8(); } };
    let read_w = |i: &mut usize| { let st = *i; while *i < len && { let c = s[*i..].chars().next().unwrap(); is_id_ch(c) || c == '.' } { *i += s[*i..].chars().next().unwrap().len_utf8(); } &s[st..*i] };
    loop {
        skip_ws(&mut i); if i >= len { break; }
        let save = i;
        if read_w(&mut i) == "import" {
            skip_ws(&mut i);
            let m = read_w(&mut i);
            if m != "WrelaCore" && !m.starts_with("WrelaCore.") && !m.starts_with("WrelaTargets.") {
                return Err(ComparatorError::InvalidInput(format!("Challenge.lean import '{m}' outside WrelaCore/WrelaTargets")));
            }
            continue;
        }
        i = save; break;
    }
    let mut decls = BTreeMap::new();
    while i < len {
        skip_ws(&mut i); if i >= len { break; }
        let kw = read_w(&mut i);
        if kw != "def" && kw != "theorem" { return Err(ComparatorError::InvalidInput(format!("Challenge.lean unexpected top-level construct '{kw}'"))); }
        skip_ws(&mut i);
        let name = read_w(&mut i).to_string();
        if name.is_empty() || name.contains('.') { return Err(ComparatorError::InvalidInput(format!("Challenge.lean invalid decl name '{name}'"))); }
        skip_ws(&mut i);
        if b.get(i) != Some(&b':') || b.get(i + 1) == Some(&b'=') { return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{name}' missing ': <type>'"))); }
        i += 1;
        let (ty_st, mut d, mut pid, mut got_eq) = (i, 0i32, false, false);
        while i < len {
            if let Some(g) = match_guil(&s[i..]) { i += g; pid = true; continue; }
            if let Some((ni, _)) = match_lean_lit(&s, i, pid) { i = ni; pid = false; continue; }
            if d == 0 && i + 1 < len && b[i] == b':' && b[i + 1] == b'=' { got_eq = true; break; }
            match b[i] {
                b'(' | b'[' | b'{' => { d += 1; pid = false; i += 1; }
                b')' | b']' | b'}' => { d -= 1; if d < 0 { return Err(ComparatorError::InvalidInput(format!("unbalanced delimiter in '{name}'"))); } pid = false; i += 1; }
                _ => { let c = s[i..].chars().next().unwrap(); pid = is_id_ch(c); i += c.len_utf8(); }
            }
        }
        if !got_eq { return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{name}' missing ':='"))); }
        let ty = s[ty_st..i].trim().to_string();
        if has_id(&strip_lean_comments_ex(&ty, true)?, "sorry") { return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{name}' forbids 'sorry' in type"))); }
        i += 2;
        let (bd_st, mut bd, mut bpid, mut bd_end) = (i, 0i32, false, len);
        while i < len {
            if let Some(g) = match_guil(&s[i..]) { i += g; bpid = true; continue; }
            if let Some((ni, _)) = match_lean_lit(&s, i, bpid) { i = ni; bpid = false; continue; }
            if bd == 0 && !bpid && ["def", "theorem"].iter().any(|k| s[i..].starts_with(k) && s[i + k.len()..].chars().next().is_some_and(char::is_whitespace)) { bd_end = i; break; }
            match b[i] {
                b'(' | b'[' | b'{' => { bd += 1; bpid = false; i += 1; }
                b')' | b']' | b'}' => { bd -= 1; if bd < 0 { return Err(ComparatorError::InvalidInput(format!("unbalanced delimiter in body of '{name}'"))); } bpid = false; i += 1; }
                _ => { let c = s[i..].chars().next().unwrap(); bpid = is_id_ch(c); i += c.len_utf8(); }
            }
        }
        if decls.insert(name.clone(), (kw.to_string(), ty, s[bd_st..bd_end].trim().to_string())).is_some() {
            return Err(ComparatorError::InvalidInput(format!("Challenge.lean duplicate declaration '{name}'")));
        }
    }
    if decls.len() != expected.len() { return Err(ComparatorError::InvalidInput(format!("Challenge.lean declaration count {} != expected {}", decls.len(), expected.len()))); }
    let mut out = BTreeMap::new();
    for &(ek, en) in expected {
        let Some((ak, ty, body)) = decls.remove(en) else { return Err(ComparatorError::InvalidInput(format!("Challenge.lean missing '{ek} {en}'"))); };
        if ak != ek { return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{en}' must be '{ek}', got '{ak}'"))); }
        out.insert(en.to_string(), (ty, body));
    }
    Ok(out)
}

fn check_words_cost(decls: &BTreeMap<String, (String, String)>, wn: &str, cn: &str, wt: &str, ct: &str, words: &[u32], cost: &CostBound) -> Result<(), ComparatorError> {
    let (wl, cl) = (format!("[{}]", format_words_lean_list(words)), cost.to_lean_literal());
    if norm_ws(&decls[wn].0) != "List (BitVec 32)" || (norm_ws(&decls[wn].1) != "sorry" && norm_ws(&decls[wn].1) != wl) {
        return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{wn}' binding mismatch")));
    }
    if norm_ws(&decls[cn].0) != "WrelaCore.Constitution.CostBound" || (norm_ws(&decls[cn].1) != "sorry" && norm_ws(&decls[cn].1) != cl) {
        return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{cn}' binding mismatch")));
    }
    if norm_ws(&decls[wt].0) != format!("{wn} = {wl}") || !is_sorry_body(&decls[wt].1) {
        return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{wt}' does not bind exact --bin words")));
    }
    if norm_ws(&decls[ct].0) != format!("{cn} = {cl}") || !is_sorry_body(&decls[ct].1) {
        return Err(ComparatorError::InvalidInput(format!("Challenge.lean '{ct}' does not bind exact --cost bound")));
    }
    Ok(())
}

pub fn validate_admit_challenge_source(ch_lean: &str, words: &[u32], cost: &CostBound) -> Result<bool, ComparatorError> {
    const EXP: &[(&str, &str)] = &[("def", "candidateWords"), ("def", "candidateCostBound"), ("theorem", "candidate_words_exact"), ("theorem", "candidate_cost_exact"), ("theorem", "candidate_total_correct"), ("theorem", "candidate_budget_ok"), ("theorem", "spec_non_vacuous")];
    let d = parse_strict_challenge_decls(ch_lean, EXP)?;
    check_words_cost(&d, "candidateWords", "candidateCostBound", "candidate_words_exact", "candidate_cost_exact", words, cost)?;
    let ((tc_t, tc_b), (bg_t, bg_b), (nv_t, nv_b)) = (&d["candidate_total_correct"], &d["candidate_budget_ok"], &d["spec_non_vacuous"]);
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) || !is_sorry_body(nv_b) { return Err(ComparatorError::InvalidInput("Challenge.lean theorems must have body ':= sorry'".into())); }
    let is_ext = if starts_pred(tc_t, "WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec") { true }
        else if starts_pred(tc_t, "WrelaCore.Constitution.TotalCorrect") { false }
        else { return Err(ComparatorError::InvalidInput("Challenge.lean candidate_total_correct must apply TotalCorrect or TotalCorrectExtSpec".into())); };
    let (eb, en) = if is_ext { ("WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec", "WrelaCore.Constitution.ExtendedSpec.NonVacuousExt") }
        else { ("WrelaCore.Constitution.WithinBudget", "WrelaCore.Constitution.NonVacuous") };
    if !has_id(tc_t, "candidateWords") || !has_id(tc_t, "candidateCostBound") { return Err(ComparatorError::InvalidInput("candidate_total_correct missing candidateWords/candidateCostBound".into())); }
    if !starts_pred(bg_t, eb) || !has_id(bg_t, "candidateCostBound") { return Err(ComparatorError::InvalidInput(format!("candidate_budget_ok must apply {eb} with candidateCostBound"))); }
    if !starts_pred(nv_t, en) { return Err(ComparatorError::InvalidInput(format!("spec_non_vacuous must apply {en}"))); }
    Ok(is_ext)
}

pub fn validate_lift_challenge_source(ch_lean: &str, words: &[u32], cost: &CostBound) -> Result<(), ComparatorError> {
    const EXP: &[(&str, &str)] = &[("def", "liftedWords"), ("def", "liftedCostBound"), ("theorem", "lifted_words_exact"), ("theorem", "lifted_cost_exact"), ("theorem", "lifted_total_correct_v2_to_v3"), ("theorem", "lifted_within_budget_v2_to_v3")];
    let d = parse_strict_challenge_decls(ch_lean, EXP)?;
    check_words_cost(&d, "liftedWords", "liftedCostBound", "lifted_words_exact", "lifted_cost_exact", words, cost)?;
    let ((tc_t, tc_b), (bg_t, bg_b)) = (&d["lifted_total_correct_v2_to_v3"], &d["lifted_within_budget_v2_to_v3"]);
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) { return Err(ComparatorError::InvalidInput("lift Challenge.lean theorems must have body ':= sorry'".into())); }
    if !starts_pred(tc_t, "WrelaCore.Constitution.TotalCorrect") || !has_id(tc_t, "WrelaCore.Constitution.Lift.TotalCorrectLifted") || !has_id(tc_t, "liftedWords") || !has_id(tc_t, "liftedCostBound") {
        return Err(ComparatorError::InvalidInput("lift Challenge.lean lifted_total_correct_v2_to_v3 malformed".into()));
    }
    if !starts_pred(bg_t, "WrelaCore.Constitution.WithinBudget") || !has_id(bg_t, "WrelaCore.Constitution.Lift.WithinBudgetLifted") || !has_id(bg_t, "liftedWords") || !has_id(bg_t, "liftedCostBound") {
        return Err(ComparatorError::InvalidInput("lift Challenge.lean lifted_within_budget_v2_to_v3 malformed".into()));
    }
    Ok(())
}

pub fn validate_refute_challenge_source(ch_lean: &str, req_const: &str) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(ch_lean, &[("theorem", "spec_impossible")])?;
    if !is_sorry_body(&d["spec_impossible"].1) || !starts_pred(&d["spec_impossible"].0, req_const) {
        return Err(ComparatorError::InvalidInput(format!("refute Challenge.lean spec_impossible must apply {req_const}")));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Sandboxed stdlib Environment inspection & NDJSON export graph verification
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InspectedStdlibModule { pub const_names: Vec<String>, pub imports: Vec<String> }

pub fn inspect_stdlib_module_sandboxed(env: &TrustedLeanEnv, lib_ws: &Path, ro_stdlib_dir: Option<&Path>, lib_name: &str) -> Result<InspectedStdlibModule, ComparatorError> {
    ensure_regular_non_symlink(&lib_ws.join(format!("{lib_name}.olean")))?;
    let inspect_ws = TempWorkspace::create("stdlib_inspect")?;
    let script_path = inspect_ws.path().join("Inspect.lean");
    let script = concat!(
        "import Lean\nopen Lean\n",
        "private def hasForbiddenTypeRef (e : Expr) : Option Name :=\n",
        "  e.getUsedConstants.find? fun c => match c.components with\n",
        "    | `IO :: _ | `EIO :: _ | `Lean :: `Syntax :: _ | `Lean :: `Macro :: _ | `Lean :: `Elab :: _ | `Lean :: `Meta :: _ => true | _ => false\n",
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
        "  for imp in mdata.imports do IO.println s!\"WRELA_IMPORT_JSON:{(Json.mkObj [(\"module\", Json.str imp.module.toString)]).compress}\"\n",
        "  for n in mdata.constNames do if let some ci := env.constants.find? n then\n",
        "    let (kind, nm) := if (Lean.Compiler.getImplementedBy? env n).isSome then (\"implemented_by\", n.toString)\n",
        "      else if Lean.isExtern env n then (\"extern\", n.toString)\n",
        "      else if let some badRef := hasForbiddenTypeRef ci.type then (\"forbidden_meta_type\", s!\"{n} (references {badRef})\")\n",
        "      else (match ci with\n",
        "        | .axiomInfo _ => \"axiom\" | .opaqueInfo _ => \"opaque\" | .quotInfo _ => \"quot\" | .thmInfo _ => \"thm\"\n",
        "        | .defnInfo v => if v.safety == DefinitionSafety.safe then \"def\" else \"unsafe_def\"\n",
        "        | .inductInfo v => if v.isUnsafe then \"unsafe_induct\" else \"induct\"\n",
        "        | .ctorInfo v => if v.isUnsafe then \"unsafe_ctor\" else \"ctor\"\n",
        "        | .recInfo v => if v.isUnsafe then \"unsafe_rec\" else \"rec\", n.toString)\n",
        "    IO.println s!\"WRELA_CONST_JSON:{(Json.mkObj [(\"kind\", Json.str kind), (\"name\", Json.str nm)]).compress}\"\n",
    );
    fs::write(&script_path, script).map_err(|e| ComparatorError::Io { path: Some(script_path.clone()), message: e.to_string() })?;
    let args: Vec<&OsStr> = vec![env.lean_bin.as_os_str(), OsStr::new("--run"), script_path.as_os_str(), OsStr::new(lib_name)];
    let mut extra_ro = vec![inspect_ws.path().to_path_buf()];
    if let Some(ro) = ro_stdlib_dir { extra_ro.push(ro.to_path_buf()); }
    let eo = env.sandbox_env_vars(ro_stdlib_dir, lib_ws);
    let er: Vec<(&str, &str)> = eo.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox_for_env(env, lib_ws, false, &extra_ro, &args, &er, DEFAULT_SANDBOX_TIMEOUT, MAX_CAPTURE_BYTES)?;
    if !output.status.success() { return Err(ComparatorError::LeanBuildFailed { stage: format!("inspect stdlib {lib_name} (sandboxed)"), stderr: combine_process_output(&output) }); }
    let (mut all_consts, mut imports, mut has_td, mut seen, mut seen_i) = (Vec::new(), Vec::new(), false, BTreeSet::new(), BTreeSet::new());
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        if let Some(k) = line.strip_prefix("WRELA_EXT_FORBIDDEN:") { return Err(ComparatorError::InvalidInput(format!("stdlib '{lib_name}' registers forbidden extension '{k}'"))); }
        if let Some(p) = line.strip_prefix("WRELA_IMPORT_JSON:") {
            let m = parse_json(p).map_err(|e| ComparatorError::MalformedReport(e.to_string()))?.req_str("module").map_err(ComparatorError::MalformedReport)?.to_string();
            if seen_i.insert(m.clone()) { imports.push(m); }
            continue;
        }
        let Some(p) = line.strip_prefix("WRELA_CONST_JSON:") else { continue; };
        let obj = parse_json(p).map_err(|e| ComparatorError::MalformedReport(e.to_string()))?;
        let (kind, name) = (obj.req_str("kind").map_err(ComparatorError::MalformedReport)?, obj.req_str("name").map_err(ComparatorError::MalformedReport)?.to_string());
        match kind {
            "axiom" | "opaque" | "quot" | "implemented_by" | "extern" | "forbidden_meta_type" | "unsafe_def" | "unsafe_induct" | "unsafe_ctor" | "unsafe_rec" => {
                return Err(ComparatorError::InvalidInput(format!("stdlib '{lib_name}' declares forbidden {kind} '{name}'")));
            }
            "thm" | "def" => { has_td = true; if seen.insert(name.clone()) { all_consts.push(name); } }
            "induct" | "ctor" | "rec" => { if seen.insert(name.clone()) { all_consts.push(name); } }
            o => return Err(ComparatorError::MalformedReport(format!("unexpected kind '{o}' in stdlib '{lib_name}'"))),
        }
    }
    if !has_td { return Err(ComparatorError::InvalidInput(format!("stdlib '{lib_name}' declares zero safe theorems/defs"))); }
    Ok(InspectedStdlibModule { const_names: all_consts, imports })
}

fn parse_const_segs(name: &str) -> Vec<String> {
    let (b, mut segs, mut cur, mut i) = (name.as_bytes(), Vec::new(), String::new(), 0usize);
    while i < b.len() {
        if name[i..].starts_with('«') {
            let o = '«'.len_utf8();
            if let Some(r) = name[i + o..].find('»') { cur.push_str(&name[i + o..i + o + r]); i += o + r + '»'.len_utf8(); continue; }
            cur.push_str(&name[i + o..]); break;
        }
        if b[i] == b'.' { if !cur.is_empty() { segs.push(std::mem::take(&mut cur)); } i += 1; continue; }
        let ch = name[i..].chars().next().unwrap(); cur.push(ch); i += ch.len_utf8();
    }
    if !cur.is_empty() { segs.push(cur); }
    segs
}

#[derive(Default, Clone, Copy)]
enum ExprKind { #[default] Other, Const(u64), App(u64), Forall(u64, u64), Mdata(u64) }
#[derive(Default)]
struct ExprNode { kind: ExprKind, child_exprs: Vec<u64>, const_names: Vec<u64> }
#[derive(Default)]
struct DeclNode { ty_expr: Option<u64>, exprs: Vec<u64>, direct_consts: Vec<u64> }
struct ParsedExportGraph { names: BTreeMap<u64, Vec<String>>, exprs: BTreeMap<u64, ExprNode>, decls: BTreeMap<u64, DeclNode>, axiom_ids: BTreeSet<u64> }

fn parse_export_ndjson_graph(export_ndjson: &[u8], axioms_only: bool) -> Result<ParsedExportGraph, ComparatorError> {
    let text = std::str::from_utf8(export_ndjson).map_err(|e| ComparatorError::MalformedReport(format!("NDJSON export not UTF-8: {e}")))?;
    let (mut names, mut exprs, mut decls, mut axiom_ids) = (BTreeMap::from([(0u64, Vec::new())]), BTreeMap::<u64, ExprNode>::new(), BTreeMap::<u64, DeclNode>::new(), BTreeSet::new());
    const KINDS: &[&str] = &["in", "ie", "il", "axiom", "thm", "def", "opaque", "quot", "inductive"];
    for (ln, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || (axioms_only && !line.contains("\\u") && !line.contains("\"in\"") && !line.contains("\"axiom\"")) { continue; }
        let val = parse_json(line).map_err(|e| ComparatorError::MalformedReport(format!("malformed NDJSON line {}: {e}", ln + 1)))?;
        if KINDS.iter().filter(|&&k| val.get(k).is_some()).count() > 1 { return Err(ComparatorError::MalformedReport(format!("NDJSON line {} combines multiple kinds", ln + 1))); }
        if let Some(nid) = val.get("in").and_then(JsonValue::as_u64) {
            if nid == 0 || names.contains_key(&nid) { return Err(ComparatorError::MalformedReport(format!("bad NDJSON name ID {nid} at line {}", ln + 1))); }
            if let Some(o) = val.get("str") && let (Some(pre), Some(seg)) = (o.get("pre").and_then(JsonValue::as_u64), o.get("str").and_then(JsonValue::as_str)) {
                let mut s = names.get(&pre).cloned().unwrap_or_default(); s.push(seg.into()); names.insert(nid, s);
            } else if let Some(o) = val.get("num") && let (Some(pre), Some(num)) = (o.get("pre").and_then(JsonValue::as_u64), o.get("i").and_then(JsonValue::as_u64)) {
                let mut s = names.get(&pre).cloned().unwrap_or_default(); s.push(num.to_string()); names.insert(nid, s);
            }
            continue;
        }
        if axioms_only { if let Some(nid) = val.get("axiom").and_then(|o| o.get("name")).and_then(JsonValue::as_u64) { axiom_ids.insert(nid); } continue; }
        if let Some(eid) = val.get("ie").and_then(JsonValue::as_u64) {
            if exprs.contains_key(&eid) { return Err(ComparatorError::MalformedReport(format!("duplicate NDJSON expr ID {eid} at line {}", ln + 1))); }
            let mut n = ExprNode::default();
            if let Some(nid) = val.get("const").and_then(|o| o.get("name")).and_then(JsonValue::as_u64) { n.kind = ExprKind::Const(nid); n.const_names.push(nid); }
            else if let Some(o) = val.get("app") {
                if let Some(f) = o.get("fn").and_then(JsonValue::as_u64) { n.kind = ExprKind::App(f); n.child_exprs.push(f); }
                if let Some(a) = o.get("arg").and_then(JsonValue::as_u64) { n.child_exprs.push(a); }
            } else if let Some(o) = val.get("forallE") {
                let (t, b) = (o.get("type").and_then(JsonValue::as_u64), o.get("body").and_then(JsonValue::as_u64));
                if let (Some(tv), Some(bv)) = (t, b) { n.kind = ExprKind::Forall(tv, bv); }
                for id in [t, b].into_iter().flatten() { n.child_exprs.push(id); }
            } else if let Some(o) = val.get("lam") { for k in ["type", "body"] { if let Some(id) = o.get(k).and_then(JsonValue::as_u64) { n.child_exprs.push(id); } } }
            else if let Some(o) = val.get("letE") { for k in ["type", "value", "body"] { if let Some(id) = o.get(k).and_then(JsonValue::as_u64) { n.child_exprs.push(id); } } }
            else if let Some(o) = val.get("proj") {
                if let Some(tn) = o.get("typeName").and_then(JsonValue::as_u64) { n.const_names.push(tn); }
                if let Some(e) = o.get("struct").or_else(|| o.get("expr")).and_then(JsonValue::as_u64) { n.child_exprs.push(e); }
            } else if let Some(e) = val.get("mdata").and_then(|o| o.get("expr")).and_then(JsonValue::as_u64) { n.kind = ExprKind::Mdata(e); n.child_exprs.push(e); }
            exprs.insert(eid, n); continue;
        }
        for key in ["thm", "def", "opaque", "axiom"] {
            if let Some(o) = val.get(key) && let Some(nid) = o.get("name").and_then(JsonValue::as_u64) {
                let e = decls.entry(nid).or_default();
                if let Some(ty) = o.get("type").and_then(JsonValue::as_u64) { e.ty_expr = Some(ty); e.exprs.push(ty); }
                if let Some(v) = o.get("value").and_then(JsonValue::as_u64) { e.exprs.push(v); }
                if key == "axiom" { axiom_ids.insert(nid); }
            }
        }
        if let Some(ind) = val.get("inductive") {
            for ak in ["types", "ctors", "recs"] {
                for item in ind.get(ak).and_then(JsonValue::as_array).unwrap_or(&[]) {
                    if let Some(nid) = item.get("name").and_then(JsonValue::as_u64) {
                        let e = decls.entry(nid).or_default();
                        if let Some(ty) = item.get("type").and_then(JsonValue::as_u64) { e.exprs.push(ty); }
                        if let Some(ii) = item.get("induct").and_then(JsonValue::as_u64) { e.direct_consts.push(ii); }
                        for c in item.get("ctors").and_then(JsonValue::as_array).unwrap_or(&[]) { if let Some(cid) = c.as_u64() { e.direct_consts.push(cid); } }
                        for r in item.get("rules").and_then(JsonValue::as_array).unwrap_or(&[]) {
                            if let Some(cid) = r.get("ctor").and_then(JsonValue::as_u64) { e.direct_consts.push(cid); }
                            if let Some(rhs) = r.get("rhs").and_then(JsonValue::as_u64) { e.exprs.push(rhs); }
                        }
                    }
                }
            }
        }
    }
    Ok(ParsedExportGraph { names, exprs, decls, axiom_ids })
}

fn expr_head(g: &ParsedExportGraph, mut eid: u64) -> Option<String> {
    let mut seen = BTreeSet::new();
    while seen.insert(eid) {
        match g.exprs.get(&eid)?.kind { ExprKind::Const(n) => return g.names.get(&n).map(|s| s.join(".")), ExprKind::App(f) | ExprKind::Mdata(f) => eid = f, _ => return None }
    }
    None
}
fn expr_forall(g: &ParsedExportGraph, mut eid: u64) -> Option<(u64, u64)> {
    let mut seen = BTreeSet::new();
    while seen.insert(eid) {
        match g.exprs.get(&eid)?.kind { ExprKind::Mdata(x) => eid = x, ExprKind::Forall(d, b) => return Some((d, b)), _ => return None }
    }
    None
}
fn expr_reaches(g: &ParsedExportGraph, root: u64, target: &str) -> bool {
    let (want, mut ve, mut q) = (parse_const_segs(target), BTreeSet::from([root]), VecDeque::from([root]));
    while let Some(eid) = q.pop_front() {
        if let Some(n) = g.exprs.get(&eid) {
            if n.const_names.iter().any(|c| g.names.get(c) == Some(&want)) { return true; }
            for &c in &n.child_exprs { if ve.insert(c) { q.push_back(c); } }
        }
    }
    false
}
fn decl_ty(g: &ParsedExportGraph, name: &str) -> Result<u64, ComparatorError> {
    let want = parse_const_segs(name);
    g.decls.iter().find_map(|(id, d)| (g.names.get(id) == Some(&want)).then_some(d.ty_expr).flatten())
        .ok_or_else(|| ComparatorError::InvalidInput(format!("exported Challenge missing theorem '{name}'")))
}
fn check_head_refs(g: &ParsedExportGraph, eid: u64, label: &str, head: &str, refs: &[&str]) -> Result<(), ComparatorError> {
    if expr_head(g, eid).as_deref() != Some(head) { return Err(ComparatorError::InvalidInput(format!("exported Challenge '{label}' head mismatch: expected '{head}', got {:?}", expr_head(g, eid)))); }
    for &r in refs { if !expr_reaches(g, eid, r) { return Err(ComparatorError::InvalidInput(format!("exported Challenge '{label}' missing reference '{r}'"))); } }
    Ok(())
}

pub fn verify_app_challenge_export(ch_export: &[u8], is_ext: bool) -> Result<(), ComparatorError> {
    let g = parse_export_ndjson_graph(ch_export, false)?;
    let (tc, bg, nv) = if is_ext { ("WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec", "WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec", "WrelaCore.Constitution.ExtendedSpec.NonVacuousExt") }
        else { ("WrelaCore.Constitution.TotalCorrect", "WrelaCore.Constitution.WithinBudget", "WrelaCore.Constitution.NonVacuous") };
    check_head_refs(&g, decl_ty(&g, "candidate_words_exact")?, "candidate_words_exact", "Eq", &["candidateWords"])?;
    check_head_refs(&g, decl_ty(&g, "candidate_cost_exact")?, "candidate_cost_exact", "Eq", &["candidateCostBound"])?;
    check_head_refs(&g, decl_ty(&g, "candidate_total_correct")?, "candidate_total_correct", tc, &["candidateWords", "candidateCostBound"])?;
    check_head_refs(&g, decl_ty(&g, "candidate_budget_ok")?, "candidate_budget_ok", bg, &["candidateCostBound"])?;
    check_head_refs(&g, decl_ty(&g, "spec_non_vacuous")?, "spec_non_vacuous", nv, &[])
}

pub fn verify_lift_challenge_export(ch_export: &[u8]) -> Result<(), ComparatorError> {
    let g = parse_export_ndjson_graph(ch_export, false)?;
    check_head_refs(&g, decl_ty(&g, "lifted_words_exact")?, "lifted_words_exact", "Eq", &["liftedWords"])?;
    check_head_refs(&g, decl_ty(&g, "lifted_cost_exact")?, "lifted_cost_exact", "Eq", &["liftedCostBound"])?;
    let (td, tb) = expr_forall(&g, decl_ty(&g, "lifted_total_correct_v2_to_v3")?).ok_or_else(|| ComparatorError::InvalidInput("lifted_total_correct_v2_to_v3 must be an implication".into()))?;
    check_head_refs(&g, td, "lifted_total_correct(dom)", "WrelaCore.Constitution.TotalCorrect", &["liftedWords", "liftedCostBound"])?;
    check_head_refs(&g, tb, "lifted_total_correct(body)", "WrelaCore.Constitution.Lift.TotalCorrectLifted", &["liftedWords", "liftedCostBound"])?;
    let (bd, bb) = expr_forall(&g, decl_ty(&g, "lifted_within_budget_v2_to_v3")?).ok_or_else(|| ComparatorError::InvalidInput("lifted_within_budget_v2_to_v3 must be an implication".into()))?;
    check_head_refs(&g, bd, "lifted_within_budget(dom)", "WrelaCore.Constitution.WithinBudget", &["liftedCostBound"])?;
    check_head_refs(&g, bb, "lifted_within_budget(body)", "WrelaCore.Constitution.Lift.WithinBudgetLifted", &["liftedWords", "liftedCostBound"])
}

pub fn verify_refute_challenge_export(ch_export: &[u8], req_const: &str) -> Result<(), ComparatorError> {
    let g = parse_export_ndjson_graph(ch_export, false)?;
    check_head_refs(&g, decl_ty(&g, "spec_impossible")?, "spec_impossible", req_const, &[])
}

pub fn export_references_any_const_from_roots(export_ndjson: &[u8], root_decl_names: &[&str], lib_consts: &[String]) -> bool {
    if lib_consts.is_empty() || root_decl_names.is_empty() { return false; }
    let Ok(g) = parse_export_ndjson_graph(export_ndjson, false) else { return false; };
    let targets: BTreeSet<Vec<String>> = lib_consts.iter().map(|c| parse_const_segs(c)).filter(|s| !s.is_empty()).collect();
    let root_sets: BTreeSet<Vec<String>> = root_decl_names.iter().map(|r| parse_const_segs(r)).filter(|s| !s.is_empty()).collect();
    if targets.is_empty() { return false; }
    let (mut vd, mut ve, mut dq, mut eq) = (BTreeSet::new(), BTreeSet::new(), VecDeque::new(), VecDeque::new());
    for &id in g.decls.keys() { if g.names.get(&id).is_some_and(|s| root_sets.contains(s)) && vd.insert(id) { dq.push_back(id); } }
    loop {
        if let Some(did) = dq.pop_front() {
            if g.names.get(&did).is_some_and(|s| targets.contains(s)) { return true; }
            if let Some(n) = g.decls.get(&did) {
                for &eid in &n.exprs { if ve.insert(eid) { eq.push_back(eid); } }
                for &cid in &n.direct_consts { if vd.insert(cid) { dq.push_back(cid); } }
            }
        } else if let Some(eid) = eq.pop_front() {
            if let Some(n) = g.exprs.get(&eid) {
                for &cid in &n.const_names { if g.names.get(&cid).is_some_and(|s| targets.contains(s)) { return true; } else if vd.insert(cid) { dq.push_back(cid); } }
                for &c in &n.child_exprs { if ve.insert(c) { eq.push_back(c); } }
            }
        } else { return false; }
    }
}

pub fn verify_export_axioms_permitted(export_ndjson: &[u8]) -> Result<(), ComparatorError> {
    let parsed = parse_export_ndjson_graph(export_ndjson, true)?;
    let allowed: BTreeSet<Vec<String>> = PERMITTED_AXIOMS.iter().map(|&a| parse_const_segs(a)).collect();
    for id in parsed.axiom_ids {
        let segs = parsed.names.get(&id).cloned().unwrap_or_default();
        if !allowed.contains(&segs) { return Err(ComparatorError::InvalidInput(format!("exported module contains forbidden axiom '{}'", segs.join(".")))); }
    }
    Ok(())
}
