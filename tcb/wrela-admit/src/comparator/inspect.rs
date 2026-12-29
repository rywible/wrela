//! Private Tier 0A untrusted Lean source scanning, strict `Challenge.lean` structural
//! verification, sandboxed `.olean` `Environment` inspection, and NDJSON export verification.

use super::{
    ComparatorError, DEFAULT_SANDBOX_TIMEOUT, MAX_CAPTURE_BYTES, TempWorkspace, TrustedLeanEnv,
    combine_process_output, ensure_regular_non_symlink, run_in_bwrap_sandbox_for_env,
};
use crate::challenge::{PERMITTED_AXIOMS, format_words_lean_list};
use crate::spec_bind::{
    lean_canon_behavior, lean_canon_bytes, lean_canon_deploy, lean_canon_import_pins,
    lean_canon_is_empty_list, lean_canon_nat, lean_cost_bound, lean_option_bytes,
    lean_wasm_adapter_profile, lean_wasm_app_contract, lean_wasm_launch_policy_digest,
    lean_wasm_shared_regions_app_contract, lean_wasm_simd_app_contract, lean_words_list,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::path::Path;
use wrela_admit::canon_roundtrip::{CanonBehavior, CanonDeploy};
use wrela_admit::cas::CostBound;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::parse_lean_header_imports;
pub fn validate_stdlib_module_name(name: &str) -> Result<(), ComparatorError> {
    wrela_admit::cas::validate_stdlib_module_name(name).map_err(ComparatorError::InvalidInput)
}
fn match_guil_strict(s: &str) -> Result<Option<usize>, ComparatorError> {
    if !s.starts_with('«') {
        return Ok(None);
    }
    let o = '«'.len_utf8();
    s[o..]
        .find('»')
        .map(|r| Some(o + r + '»'.len_utf8()))
        .ok_or_else(|| ComparatorError::InvalidInput("unclosed guillemet identifier '«'".into()))
}
fn match_non_interp_lit(
    s: &str,
    i: usize,
    prev_ident: bool,
) -> Result<Option<(usize, &'static str)>, ComparatorError> {
    let (b, len) = (s.as_bytes(), s.len());
    if !prev_ident && b[i] == b'r' {
        let mut h = 0usize;
        while i + 1 + h < len && b[i + 1 + h] == b'#' {
            h += 1;
        }
        if i + 1 + h < len && b[i + 1 + h] == b'"' {
            let mut j = i + 2 + h;
            while j < len {
                if b[j] == b'"'
                    && j + 1 + h <= len
                    && b[j + 1..j + 1 + h].iter().all(|&x| x == b'#')
                {
                    return Ok(Some((j + 1 + h, " \"\" ")));
                }
                j += 1;
            }
            return Err(ComparatorError::InvalidInput(
                "unclosed Lean raw string literal".into(),
            ));
        }
    }
    if b[i] == b'"' {
        let (mut j, mut esc) = (i + 1, false);
        while j < len {
            let ch = s[j..].chars().next().unwrap();
            j += ch.len_utf8();
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                return Ok(Some((j, " \"\" ")));
            }
        }
        return Err(ComparatorError::InvalidInput(
            "unclosed Lean string literal".into(),
        ));
    }
    if b[i] == b'\'' && !prev_ident && i + 2 < len {
        let end = if b[i + 1] == b'\\' && i + 3 < len {
            let nc = s[i + 2..].chars().next().unwrap_or(' ');
            if nc == 'x'
                && i + 5 < len
                && b[i + 3..i + 5].iter().all(u8::is_ascii_hexdigit)
                && b[i + 5] == b'\''
            {
                Some(i + 6)
            } else if nc == 'u'
                && i + 7 < len
                && b[i + 3..i + 7].iter().all(u8::is_ascii_hexdigit)
                && b[i + 7] == b'\''
            {
                Some(i + 8)
            } else {
                let e = i + 2 + nc.len_utf8();
                (b.get(e) == Some(&b'\'')).then_some(e + 1)
            }
        } else if !matches!(b[i + 1], b'\'' | b'\n' | b'\r') {
            let e = i + 1 + s[i + 1..].chars().next().unwrap().len_utf8();
            (b.get(e) == Some(&b'\'')).then_some(e + 1)
        } else {
            None
        };
        if let Some(ni) = end {
            return Ok(Some((ni, " '' ")));
        }
    }
    Ok(None)
}
fn scan_interp_str(
    src: &str,
    i: &mut usize,
    strip: bool,
    out: &mut String,
    rec: usize,
) -> Result<(), ComparatorError> {
    if rec > 64 {
        return Err(ComparatorError::InvalidInput(
            "excessive Lean interpolated string nesting".into(),
        ));
    }
    let (b, len) = (src.as_bytes(), src.len());
    *i += 1;
    out.push_str(if strip { " \"\" " } else { "\"" });
    while *i < len {
        match b[*i] {
            b'\\' => {
                *i += 1;
                if *i >= len {
                    return Err(ComparatorError::InvalidInput(
                        "unclosed Lean interpolated string escape".into(),
                    ));
                }
                let ch = src[*i..].chars().next().unwrap();
                if !strip {
                    out.push('\\');
                    out.push(ch);
                }
                *i += ch.len_utf8();
            }
            b'"' => {
                *i += 1;
                if !strip {
                    out.push('"');
                }
                return Ok(());
            }
            b'{' => {
                *i += 1;
                out.push_str(if strip { " { " } else { "{" });
                scan_lean_seg(src, i, true, strip, false, out, rec + 1)?;
                out.push_str(if strip { " } \"\" " } else { "}" });
            }
            _ => {
                let ch = src[*i..].chars().next().unwrap();
                if !strip {
                    out.push(ch);
                }
                *i += ch.len_utf8();
            }
        }
    }
    Err(ComparatorError::InvalidInput(
        "unclosed Lean interpolated string literal".into(),
    ))
}
fn scan_lean_seg(
    src: &str,
    i: &mut usize,
    stop_rb: bool,
    strip: bool,
    forbid_interp: bool,
    out: &mut String,
    rec: usize,
) -> Result<(), ComparatorError> {
    if rec > 64 {
        return Err(ComparatorError::InvalidInput(
            "excessive Lean nesting depth".into(),
        ));
    }
    let ((bytes, len), mut depth, mut bdepth, mut prev_id, mut prev_bang) =
        ((src.as_bytes(), src.len()), 0usize, 0usize, false, false);
    while *i < len {
        if depth > 0 {
            if bytes.get(*i..*i + 2) == Some(b"/-") {
                depth += 1;
                *i += 2;
            } else if bytes.get(*i..*i + 2) == Some(b"-/") {
                depth -= 1;
                *i += 2;
                if depth == 0 {
                    out.push(' ');
                    prev_id = false;
                }
            } else {
                *i += src[*i..].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        if bytes.get(*i..*i + 2) == Some(b"--") {
            *i += 2;
            while *i < len && bytes[*i] != b'\n' {
                *i += 1;
            }
            out.push('\n');
            prev_id = false;
            continue;
        }
        if bytes.get(*i..*i + 2) == Some(b"/-") {
            depth = 1;
            *i += 2;
            continue;
        }
        if let Some(g) = match_guil_strict(&src[*i..])? {
            out.push_str(&src[*i..*i + g]);
            prev_id = true;
            prev_bang = false;
            *i += g;
            continue;
        }
        if bytes[*i] == b'"' && prev_bang {
            if forbid_interp {
                return Err(ComparatorError::InvalidInput(
                    "Challenge.lean forbids interpolated string literals".into(),
                ));
            }
            scan_interp_str(src, i, strip, out, rec + 1)?;
            prev_id = false;
            prev_bang = false;
            continue;
        }
        if let Some((ni, repl)) = match_non_interp_lit(src, *i, prev_id)? {
            out.push_str(if strip { repl } else { &src[*i..ni] });
            *i = ni;
            prev_id = false;
            prev_bang = false;
            continue;
        }
        if stop_rb && bytes[*i] == b'{' {
            bdepth += 1;
            out.push('{');
            *i += 1;
            prev_id = false;
            prev_bang = false;
            continue;
        }
        if stop_rb && bytes[*i] == b'}' {
            *i += 1;
            if bdepth == 0 {
                return Ok(());
            }
            bdepth -= 1;
            out.push('}');
            prev_id = false;
            prev_bang = false;
            continue;
        }
        let ch = src[*i..].chars().next().unwrap();
        out.push(ch);
        prev_id = ch.is_alphanumeric() || ch == '_' || ch == '\'';
        if !ch.is_whitespace() {
            prev_bang = ch == '!';
        }
        *i += ch.len_utf8();
    }
    if depth > 0 {
        return Err(ComparatorError::InvalidInput(
            "unclosed Lean block comment '/-'".into(),
        ));
    }
    if stop_rb {
        return Err(ComparatorError::InvalidInput(
            "unclosed '{' interpolation in Lean string".into(),
        ));
    }
    Ok(())
}
fn strip_lean_comments_ex(
    src: &str,
    strip: bool,
    forbid_interp: bool,
) -> Result<String, ComparatorError> {
    let (mut out, mut i) = (String::with_capacity(src.len()), 0usize);
    scan_lean_seg(src, &mut i, false, strip, forbid_interp, &mut out, 0)?;
    Ok(out)
}
fn scan_attr_block(s: &str, start: usize) -> Result<(&str, usize), ComparatorError> {
    let (b, mut i, mut d) = (s.as_bytes(), start, 1usize);
    while i < b.len() && d > 0 {
        if let Some(g) = match_guil_strict(&s[i..])? {
            i += g;
            continue;
        }
        match b[i] {
            b'[' => {
                d += 1;
                i += 1;
            }
            b']' => {
                d -= 1;
                i += 1;
            }
            _ => i += s[i..].chars().next().unwrap().len_utf8(),
        }
    }
    Ok((&s[start..if d == 0 { i.saturating_sub(1) } else { i }], i))
}
fn check_attr_forbidden(
    label: &str,
    prefix: &str,
    block: &str,
    forbidden: &[&str],
) -> Result<(), ComparatorError> {
    let (b, mut i) = (block.as_bytes(), 0usize);
    while i < b.len() {
        if let Some(g) = match_guil_strict(&block[i..])? {
            let raw = &block[i..i + g];
            let inner = raw
                .strip_prefix('«')
                .and_then(|s| s.strip_suffix('»'))
                .unwrap_or(&raw['«'.len_utf8()..]);
            if forbidden.contains(&inner) {
                return Err(ComparatorError::InvalidInput(format!(
                    "{label} uses forbidden attribute '{prefix}[{inner}]'"
                )));
            }
            i += g;
            continue;
        }
        let ch = block[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let st = i;
            i += ch.len_utf8();
            while i < b.len() && {
                let c = block[i..].chars().next().unwrap();
                c.is_ascii_alphanumeric() || c == '_'
            } {
                i += 1;
            }
            if forbidden.contains(&&block[st..i]) {
                return Err(ComparatorError::InvalidInput(format!(
                    "{label} uses forbidden attribute '{prefix}[{}]'",
                    &block[st..i]
                )));
            }
        } else {
            i += ch.len_utf8();
        }
    }
    Ok(())
}
const META_KWS: &[&str] = &[
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "elab",
    "elab_rules",
    "initialize",
    "builtin_initialize",
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "dbg_trace",
    "throwError",
    "throwErrorAt",
    "throwNamedError",
    "throwNamedErrorAt",
    "logNamedError",
    "logNamedErrorAt",
    "logNamedWarning",
    "logNamedWarningAt",
    "Macro",
];
const UNSAFE_KWS: &[&str] = &[
    "opaque",
    "partial",
    "unsafe",
    "implemented_by",
    "extern",
    "csimp",
    "ofReduceBool",
    "native_decide",
    "bv_decide",
];
fn check_lean_source_forbidden(
    label: &str,
    src: &str,
    kw_sets: &[&[&str]],
    guils: &[&str],
    hashes: &[&str],
    forbid_interp: bool,
) -> Result<String, ComparatorError> {
    const ATTRS: &[&str] = &[
        "implemented_by",
        "extern",
        "csimp",
        "macro",
        "elab",
        "term_elab",
        "command_elab",
        "tactic",
        "init",
        "builtin_init",
    ];
    let stripped = strip_lean_comments_ex(src, true, forbid_interp)?;
    let (b, len, mut i) = (stripped.as_bytes(), stripped.len(), 0usize);
    while i < len {
        if let Some(g) = match_guil_strict(&stripped[i..])? {
            if !guils.is_empty() {
                let raw = &stripped[i..i + g];
                let inner = raw
                    .strip_prefix('«')
                    .and_then(|s| s.strip_suffix('»'))
                    .unwrap_or(&raw['«'.len_utf8()..]);
                if guils.contains(&inner) {
                    return Err(ComparatorError::InvalidInput(format!(
                        "{label} uses forbidden identifier '«{inner}»'"
                    )));
                }
            }
            i += g;
            continue;
        }
        if b[i] == b'#' {
            let mut j = i + 1;
            while j < len && matches!(b[j], b' ' | b'\t') {
                j += 1;
            }
            if j < len && (b[j].is_ascii_alphabetic() || b[j] == b'_') {
                let st = j;
                while j < len && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                    j += 1;
                }
                if hashes.contains(&&stripped[st..j]) {
                    return Err(ComparatorError::InvalidInput(format!(
                        "{label} uses forbidden compile-time command '#{}'",
                        &stripped[st..j]
                    )));
                }
            }
            i += 1;
            continue;
        }
        if b[i] == b'@' && b.get(i + 1) == Some(&b'[') {
            let (blk, ni) = scan_attr_block(&stripped, i + 2)?;
            check_attr_forbidden(label, "@", blk, ATTRS)?;
            i = ni;
            continue;
        }
        let ch = stripped[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let st = i;
            i += ch.len_utf8();
            while i < len && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'\'') {
                i += 1;
            }
            let id = &stripped[st..i];
            if kw_sets.iter().any(|set| set.contains(&id)) {
                return Err(ComparatorError::InvalidInput(format!(
                    "{label} uses forbidden construct '{id}'"
                )));
            }
            if id == "attribute" {
                let mut j = i;
                while j < len && b[j].is_ascii_whitespace() {
                    j += 1;
                }
                if b.get(j) == Some(&b'[') {
                    let (blk, ni) = scan_attr_block(&stripped, j + 1)?;
                    check_attr_forbidden(label, "attribute ", blk, ATTRS)?;
                    i = ni;
                }
            }
            continue;
        }
        i += ch.len_utf8();
    }
    Ok(stripped)
}
pub fn check_stdlib_source_forbidden_constructs(
    lib_name: &str,
    lib_src: &str,
) -> Result<(), ComparatorError> {
    check_lean_source_forbidden(
        &format!("stdlib module '{lib_name}'"),
        lib_src,
        &[META_KWS],
        &[],
        &["eval", "reduce", "guard", "guard_msgs"],
        false,
    )
    .map(|_| ())
}
pub fn check_solution_source_forbidden_constructs(
    solution_src: &str,
) -> Result<(), ComparatorError> {
    check_lean_source_forbidden(
        "Solution.lean",
        solution_src,
        &[META_KWS, UNSAFE_KWS],
        &[
            "ofReduceBool",
            "native_decide",
            "bv_decide",
            "implemented_by",
            "extern",
            "csimp",
        ],
        &["eval", "reduce", "guard", "guard_msgs"],
        false,
    )
    .map(|_| ())
}
pub fn check_challenge_source_forbidden_constructs(ch_src: &str) -> Result<(), ComparatorError> {
    let stripped = check_lean_source_forbidden(
        "Challenge.lean",
        ch_src,
        &[META_KWS, UNSAFE_KWS, &["axiom"]],
        &[
            "ofReduceBool",
            "native_decide",
            "bv_decide",
            "implemented_by",
            "extern",
            "csimp",
            "Lean",
            "Lake",
            "WrelaCI",
        ],
        &["eval", "reduce", "check", "guard", "guard_msgs", "print"],
        true,
    )?;
    for imp in parse_lean_header_imports(ch_src).map_err(|e| {
        ComparatorError::InvalidInput(format!("Challenge.lean invalid import header: {e}"))
    })? {
        if imp.has_guillemet
            || matches!(
                imp.module.split('.').next().unwrap_or(""),
                "Lean" | "Lake" | "WrelaCI"
            )
        {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean forbids importing '{}'",
                imp.module
            )));
        }
    }
    let toks: Vec<&str> = stripped
        .split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '\'' | '.'))
        .filter(|s| !s.is_empty())
        .collect();
    for p in toks.windows(2) {
        if p[0] == "import"
            && matches!(
                p[1].split('.').next().unwrap_or(""),
                "Lean" | "Lake" | "WrelaCI"
            )
        {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean forbids importing '{}'",
                p[1]
            )));
        }
    }
    Ok(())
}
fn norm_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}
fn is_id_ch(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}
fn is_sorry_body(b: &str) -> bool {
    matches!(norm_ws(b).as_str(), "sorry" | "by sorry")
}
fn starts_pred(ty: &str, pred: &str) -> bool {
    ty.strip_prefix(pred)
        .is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace) || r.starts_with('('))
}
fn has_id(s: &str, target: &str) -> bool {
    s.split(|c: char| !is_id_ch(c) && c != '.')
        .any(|t| t == target)
}
fn scan_balanced_until(
    s: &str,
    i: &mut usize,
    name: &str,
    stop_at: impl Fn(&str, usize, bool) -> bool,
) -> Result<bool, ComparatorError> {
    let ((b, len), mut d, mut pid) = ((s.as_bytes(), s.len()), 0i32, false);
    while *i < len {
        if let Some(g) = match_guil_strict(&s[*i..])? {
            *i += g;
            pid = true;
            continue;
        }
        if let Some((ni, _)) = match_non_interp_lit(s, *i, pid)? {
            *i = ni;
            pid = false;
            continue;
        }
        if d == 0 && stop_at(s, *i, pid) {
            return Ok(true);
        }
        match b[*i] {
            b'(' | b'[' | b'{' => {
                d += 1;
                pid = false;
                *i += 1;
            }
            b')' | b']' | b'}' => {
                d -= 1;
                if d < 0 {
                    return Err(ComparatorError::InvalidInput(format!(
                        "unbalanced delimiter in '{name}'"
                    )));
                }
                pid = false;
                *i += 1;
            }
            _ => {
                let c = s[*i..].chars().next().unwrap();
                pid = is_id_ch(c);
                *i += c.len_utf8();
            }
        }
    }
    Ok(false)
}
fn parse_strict_challenge_decls(
    ch_lean: &str,
    expected: &[(&str, &str)],
) -> Result<BTreeMap<String, (String, String)>, ComparatorError> {
    check_challenge_source_forbidden_constructs(ch_lean)?;
    let s = strip_lean_comments_ex(ch_lean, false, true)?;
    let (b, len, mut i) = (s.as_bytes(), s.len(), 0usize);
    let skip_ws = |i: &mut usize| {
        while *i < len && s[*i..].chars().next().is_some_and(char::is_whitespace) {
            *i += s[*i..].chars().next().unwrap().len_utf8();
        }
    };
    let read_w = |i: &mut usize| {
        let st = *i;
        while *i < len && {
            let c = s[*i..].chars().next().unwrap();
            is_id_ch(c) || c == '.'
        } {
            *i += s[*i..].chars().next().unwrap().len_utf8();
        }
        &s[st..*i]
    };
    loop {
        skip_ws(&mut i);
        if i >= len {
            break;
        }
        let save = i;
        if read_w(&mut i) == "import" {
            skip_ws(&mut i);
            let m = read_w(&mut i);
            if m != "WrelaCore" && !m.starts_with("WrelaCore.") && !m.starts_with("WrelaTargets.") {
                return Err(ComparatorError::InvalidInput(format!(
                    "Challenge.lean import '{m}' outside WrelaCore/WrelaTargets"
                )));
            }
            continue;
        }
        i = save;
        break;
    }
    let mut decls = BTreeMap::new();
    while i < len {
        skip_ws(&mut i);
        if i >= len {
            break;
        }
        let kw = read_w(&mut i);
        if kw != "def" && kw != "theorem" {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean unexpected top-level construct '{kw}'"
            )));
        }
        skip_ws(&mut i);
        let name = read_w(&mut i).to_string();
        if name.is_empty() || name.contains('.') {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean invalid decl name '{name}'"
            )));
        }
        skip_ws(&mut i);
        if b.get(i) != Some(&b':') || b.get(i + 1) == Some(&b'=') {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean '{name}' missing ': <type>'"
            )));
        }
        i += 1;
        let ty_st = i;
        if !scan_balanced_until(&s, &mut i, &name, |s, p, _| {
            s.as_bytes().get(p..p + 2) == Some(b":=")
        })? {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean '{name}' missing ':='"
            )));
        }
        let ty = s[ty_st..i].trim().to_string();
        if has_id(&strip_lean_comments_ex(&ty, true, true)?, "sorry") {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean '{name}' forbids 'sorry' in type"
            )));
        }
        i += 2;
        let bd_st = i;
        let _ = scan_balanced_until(&s, &mut i, &name, |s, p, pid| {
            !pid && ["def", "theorem"].iter().any(|k| {
                s[p..].starts_with(k)
                    && s[p + k.len()..]
                        .chars()
                        .next()
                        .is_some_and(char::is_whitespace)
            })
        })?;
        if decls
            .insert(
                name.clone(),
                (kw.to_string(), ty, s[bd_st..i].trim().to_string()),
            )
            .is_some()
        {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean duplicate declaration '{name}'"
            )));
        }
    }
    if decls.len() != expected.len() {
        return Err(ComparatorError::InvalidInput(format!(
            "Challenge.lean declaration count {} != expected {}",
            decls.len(),
            expected.len()
        )));
    }
    let mut out = BTreeMap::new();
    for &(ek, en) in expected {
        let Some((ak, ty, body)) = decls.remove(en) else {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean missing '{ek} {en}'"
            )));
        };
        if ak != ek {
            return Err(ComparatorError::InvalidInput(format!(
                "Challenge.lean '{en}' must be '{ek}', got '{ak}'"
            )));
        }
        out.insert(en.to_string(), (ty, body));
    }
    Ok(out)
}
fn check_words_cost(
    decls: &BTreeMap<String, (String, String)>,
    wn: &str,
    cn: &str,
    wt: &str,
    ct: &str,
    words: &[u32],
    cost: &CostBound,
) -> Result<(), ComparatorError> {
    let (wl, cl) = (
        format!("[{}]", format_words_lean_list(words)),
        cost.to_lean_literal(),
    );
    if norm_ws(&decls[wn].0) != "List (BitVec 32)"
        || (norm_ws(&decls[wn].1) != "sorry" && norm_ws(&decls[wn].1) != wl)
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Challenge.lean '{wn}' binding mismatch"
        )));
    }
    if norm_ws(&decls[cn].0) != "WrelaCore.Constitution.CostBound"
        || (norm_ws(&decls[cn].1) != "sorry" && norm_ws(&decls[cn].1) != cl)
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Challenge.lean '{cn}' binding mismatch"
        )));
    }
    if norm_ws(&decls[wt].0) != format!("{wn} = {wl}") || !is_sorry_body(&decls[wt].1) {
        return Err(ComparatorError::InvalidInput(format!(
            "Challenge.lean '{wt}' does not bind exact --bin words"
        )));
    }
    if norm_ws(&decls[ct].0) != format!("{cn} = {cl}") || !is_sorry_body(&decls[ct].1) {
        return Err(ComparatorError::InvalidInput(format!(
            "Challenge.lean '{ct}' does not bind exact --cost bound"
        )));
    }
    Ok(())
}
pub fn validate_admit_challenge_source(
    ch_lean: &str,
    words: &[u32],
    cost: &CostBound,
) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(
        ch_lean,
        &[
            ("def", "canonicalBehavior"),
            ("def", "canonicalDeploy"),
            ("def", "candidateWords"),
            ("def", "candidateCostBound"),
            ("theorem", "candidate_words_exact"),
            ("theorem", "candidate_cost_exact"),
            ("theorem", "candidate_total_correct"),
            ("theorem", "candidate_budget_ok"),
            ("theorem", "spec_non_vacuous"),
        ],
    )?;
    if norm_ws(&d["canonicalBehavior"].0) != "WrelaCore.Core.Canonical.CanonBehavior" {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean 'canonicalBehavior' must have type WrelaCore.Core.Canonical.CanonBehavior".into(),
        ));
    }
    if has_id(
        &strip_lean_comments_ex(&d["canonicalBehavior"].1, true, true)?,
        "sorry",
    ) {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean 'canonicalBehavior' forbids 'sorry' in body".into(),
        ));
    }
    if norm_ws(&d["canonicalDeploy"].0) != "WrelaCore.Core.Canonical.CanonDeploy" {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean 'canonicalDeploy' must have type WrelaCore.Core.Canonical.CanonDeploy"
                .into(),
        ));
    }
    if has_id(
        &strip_lean_comments_ex(&d["canonicalDeploy"].1, true, true)?,
        "sorry",
    ) {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean 'canonicalDeploy' forbids 'sorry' in body".into(),
        ));
    }
    check_words_cost(
        &d,
        "candidateWords",
        "candidateCostBound",
        "candidate_words_exact",
        "candidate_cost_exact",
        words,
        cost,
    )?;
    let ((tc_t, tc_b), (bg_t, bg_b), (nv_t, nv_b)) = (
        &d["candidate_total_correct"],
        &d["candidate_budget_ok"],
        &d["spec_non_vacuous"],
    );
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) || !is_sorry_body(nv_b) {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean theorems must have body ':= sorry'".into(),
        ));
    }
    if !starts_pred(tc_t, "WrelaCore.Core.Canonical.TotalCorrectRv64")
        || !has_id(tc_t, "canonicalBehavior")
        || !has_id(tc_t, "candidateWords")
        || !has_id(tc_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean candidate_total_correct must apply WrelaCore.Core.Canonical.TotalCorrectRv64".into(),
        ));
    }
    if !starts_pred(bg_t, "WrelaCore.Core.Canonical.WithinBudgetRv64")
        || !has_id(bg_t, "canonicalBehavior")
        || !has_id(bg_t, "canonicalDeploy")
        || !has_id(bg_t, "candidateWords")
        || !has_id(bg_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean candidate_budget_ok must apply WrelaCore.Core.Canonical.WithinBudgetRv64".into(),
        ));
    }
    if !starts_pred(nv_t, "WrelaCore.Core.Canonical.NonVacuous")
        || !has_id(nv_t, "canonicalBehavior")
    {
        return Err(ComparatorError::InvalidInput(
            "Challenge.lean spec_non_vacuous must apply WrelaCore.Core.Canonical.NonVacuous".into(),
        ));
    }
    Ok(())
}
pub fn validate_wasm_admit_challenge_source(
    ch_lean: &str,
    cost: &CostBound,
) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(
        ch_lean,
        &[
            ("def", "canonicalBehavior"),
            ("def", "canonicalDeploy"),
            ("def", "candidateContract"),
            ("def", "candidateBytes"),
            ("def", "candidateCostBound"),
            ("theorem", "candidate_bytes_exact"),
            ("theorem", "candidate_cost_exact"),
            ("theorem", "candidate_total_correct"),
            ("theorem", "candidate_budget_ok"),
            ("theorem", "spec_non_vacuous"),
        ],
    )?;
    for &(nm, expected_ty) in &[
        (
            "canonicalBehavior",
            "WrelaCore.Core.Canonical.CanonBehavior",
        ),
        ("canonicalDeploy", "WrelaCore.Core.Canonical.CanonDeploy"),
        (
            "candidateContract",
            "WrelaTargets.Isa.WasmTarget.WasmAppContract",
        ),
    ] {
        if norm_ws(&d[nm].0) != expected_ty {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm Challenge.lean '{nm}' must have type {expected_ty}"
            )));
        }
        if has_id(&strip_lean_comments_ex(&d[nm].1, true, true)?, "sorry") {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm Challenge.lean '{nm}' forbids 'sorry' in body"
            )));
        }
    }
    if norm_ws(&d["candidateBytes"].0) != "List UInt8" {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean 'candidateBytes' must have type List UInt8".into(),
        ));
    }
    let cl = cost.to_lean_literal();
    if norm_ws(&d["candidateCostBound"].0) != "WrelaCore.Constitution.CostBound"
        || (norm_ws(&d["candidateCostBound"].1) != "sorry"
            && norm_ws(&d["candidateCostBound"].1) != cl)
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean 'candidateCostBound' binding mismatch".into(),
        ));
    }
    let (be_t, be_b) = &d["candidate_bytes_exact"];
    if !norm_ws(be_t).starts_with("candidateBytes =") || !is_sorry_body(be_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean 'candidate_bytes_exact' must bind candidateBytes := sorry".into(),
        ));
    }
    let (ce_t, ce_b) = &d["candidate_cost_exact"];
    if norm_ws(ce_t) != format!("candidateCostBound = {cl}") || !is_sorry_body(ce_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean 'candidate_cost_exact' does not bind exact --cost bound".into(),
        ));
    }
    let ((tc_t, tc_b), (bg_t, bg_b), (nv_t, nv_b)) = (
        &d["candidate_total_correct"],
        &d["candidate_budget_ok"],
        &d["spec_non_vacuous"],
    );
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) || !is_sorry_body(nv_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean theorems must have body ':= sorry'".into(),
        ));
    }
    let is_seq_canon = starts_pred(
        tc_t,
        "WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon",
    );
    let is_scalar_canon = starts_pred(tc_t, "WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon");
    if (!is_scalar_canon && !is_seq_canon)
        || !has_id(tc_t, "canonicalBehavior")
        || !has_id(tc_t, "canonicalDeploy")
        || !has_id(tc_t, "candidateContract")
        || !has_id(tc_t, "candidateBytes")
        || !has_id(tc_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean candidate_total_correct must apply WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon or WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon to canonicalBehavior, canonicalDeploy, candidateContract, candidateBytes, candidateCostBound".into(),
        ));
    }
    let want_bg = if is_seq_canon {
        "WrelaTargets.Isa.WasmSeqTarget.WithinBudgetWasmSeqCanon"
    } else {
        "WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon"
    };
    if !starts_pred(bg_t, want_bg)
        || !has_id(bg_t, "canonicalBehavior")
        || !has_id(bg_t, "canonicalDeploy")
        || !has_id(bg_t, "candidateContract")
        || !has_id(bg_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm Challenge.lean candidate_budget_ok must apply {want_bg} to canonicalBehavior, canonicalDeploy, candidateContract, candidateCostBound"
        )));
    }
    if !starts_pred(nv_t, "WrelaCore.Core.Canonical.NonVacuous")
        || !has_id(nv_t, "canonicalBehavior")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.lean spec_non_vacuous must apply WrelaCore.Core.Canonical.NonVacuous to canonicalBehavior".into(),
        ));
    }
    Ok(())
}
pub fn validate_wasm_simd_admit_challenge_source(
    ch_lean: &str,
    cost: &CostBound,
) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(
        ch_lean,
        &[
            ("def", "canonicalBehavior"),
            ("def", "canonicalDeploy"),
            ("def", "candidateContract"),
            ("def", "candidateBytes"),
            ("def", "candidateCostBound"),
            ("theorem", "candidate_bytes_exact"),
            ("theorem", "candidate_cost_exact"),
            ("theorem", "candidate_total_correct"),
            ("theorem", "candidate_budget_ok"),
            ("theorem", "spec_non_vacuous"),
        ],
    )?;
    for &(nm, expected_ty) in &[
        (
            "canonicalBehavior",
            "WrelaCore.Core.Canonical.CanonBehavior",
        ),
        ("canonicalDeploy", "WrelaCore.Core.Canonical.CanonDeploy"),
        (
            "candidateContract",
            "WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract",
        ),
    ] {
        if norm_ws(&d[nm].0) != expected_ty {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm SIMD Challenge.lean '{nm}' must have type {expected_ty}"
            )));
        }
        if has_id(&strip_lean_comments_ex(&d[nm].1, true, true)?, "sorry") {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm SIMD Challenge.lean '{nm}' forbids 'sorry' in body"
            )));
        }
    }
    if norm_ws(&d["candidateBytes"].0) != "List UInt8" {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean 'candidateBytes' must have type List UInt8".into(),
        ));
    }
    let cl = cost.to_lean_literal();
    if norm_ws(&d["candidateCostBound"].0) != "WrelaCore.Constitution.CostBound"
        || (norm_ws(&d["candidateCostBound"].1) != "sorry"
            && norm_ws(&d["candidateCostBound"].1) != cl)
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean 'candidateCostBound' binding mismatch".into(),
        ));
    }
    let (be_t, be_b) = &d["candidate_bytes_exact"];
    if !norm_ws(be_t).starts_with("candidateBytes =") || !is_sorry_body(be_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean 'candidate_bytes_exact' must bind candidateBytes := sorry"
                .into(),
        ));
    }
    let (ce_t, ce_b) = &d["candidate_cost_exact"];
    if norm_ws(ce_t) != format!("candidateCostBound = {cl}") || !is_sorry_body(ce_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean 'candidate_cost_exact' does not bind exact --cost bound"
                .into(),
        ));
    }
    let ((tc_t, tc_b), (bg_t, bg_b), (nv_t, nv_b)) = (
        &d["candidate_total_correct"],
        &d["candidate_budget_ok"],
        &d["spec_non_vacuous"],
    );
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) || !is_sorry_body(nv_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean theorems must have body ':= sorry'".into(),
        ));
    }
    if !starts_pred(
        tc_t,
        "WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon",
    ) || !has_id(tc_t, "canonicalBehavior")
        || !has_id(tc_t, "canonicalDeploy")
        || !has_id(tc_t, "candidateContract")
        || !has_id(tc_t, "candidateBytes")
        || !has_id(tc_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean candidate_total_correct must apply WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon".into(),
        ));
    }
    if !starts_pred(
        bg_t,
        "WrelaTargets.Isa.WasmSimdTarget.WithinBudgetWasmSimdCanon",
    ) || !has_id(bg_t, "canonicalBehavior")
        || !has_id(bg_t, "canonicalDeploy")
        || !has_id(bg_t, "candidateContract")
        || !has_id(bg_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean candidate_budget_ok must apply WrelaTargets.Isa.WasmSimdTarget.WithinBudgetWasmSimdCanon".into(),
        ));
    }
    if !starts_pred(nv_t, "WrelaCore.Core.Canonical.NonVacuous")
        || !has_id(nv_t, "canonicalBehavior")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.lean spec_non_vacuous must apply WrelaCore.Core.Canonical.NonVacuous to canonicalBehavior".into(),
        ));
    }
    Ok(())
}
pub fn validate_wasm_shared_regions_admit_challenge_source(
    ch_lean: &str,
    cost: &CostBound,
) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(
        ch_lean,
        &[
            ("def", "canonicalBehavior"),
            ("def", "canonicalDeploy"),
            ("def", "candidateContract"),
            ("def", "candidateBytes"),
            ("def", "candidateCostBound"),
            ("theorem", "candidate_bytes_exact"),
            ("theorem", "candidate_cost_exact"),
            ("theorem", "candidate_total_correct"),
            ("theorem", "candidate_budget_ok"),
            ("theorem", "spec_non_vacuous"),
        ],
    )?;
    for &(nm, expected_ty) in &[
        (
            "canonicalBehavior",
            "WrelaCore.Core.Canonical.CanonBehavior",
        ),
        ("canonicalDeploy", "WrelaCore.Core.Canonical.CanonDeploy"),
        (
            "candidateContract",
            "WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsAppContract",
        ),
    ] {
        if norm_ws(&d[nm].0) != expected_ty {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm shared_regions Challenge.lean '{nm}' must have type {expected_ty}"
            )));
        }
        if has_id(&strip_lean_comments_ex(&d[nm].1, true, true)?, "sorry") {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm shared_regions Challenge.lean '{nm}' forbids 'sorry' in body"
            )));
        }
    }
    if norm_ws(&d["candidateBytes"].0) != "List UInt8" {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean 'candidateBytes' must have type List UInt8".into(),
        ));
    }
    let cl = cost.to_lean_literal();
    if norm_ws(&d["candidateCostBound"].0) != "WrelaCore.Constitution.CostBound"
        || (norm_ws(&d["candidateCostBound"].1) != "sorry"
            && norm_ws(&d["candidateCostBound"].1) != cl)
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean 'candidateCostBound' binding mismatch".into(),
        ));
    }
    let (be_t, be_b) = &d["candidate_bytes_exact"];
    if !norm_ws(be_t).starts_with("candidateBytes =") || !is_sorry_body(be_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean 'candidate_bytes_exact' must bind candidateBytes := sorry"
                .into(),
        ));
    }
    let (ce_t, ce_b) = &d["candidate_cost_exact"];
    if norm_ws(ce_t) != format!("candidateCostBound = {cl}") || !is_sorry_body(ce_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean 'candidate_cost_exact' does not bind exact --cost bound"
                .into(),
        ));
    }
    let ((tc_t, tc_b), (bg_t, bg_b), (nv_t, nv_b)) = (
        &d["candidate_total_correct"],
        &d["candidate_budget_ok"],
        &d["spec_non_vacuous"],
    );
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) || !is_sorry_body(nv_b) {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean theorems must have body ':= sorry'".into(),
        ));
    }
    if !starts_pred(
        tc_t,
        "WrelaTargets.Isa.WasmSharedRegionsTarget.TotalCorrectWasmSharedRegionsCanon",
    ) || !has_id(tc_t, "canonicalBehavior")
        || !has_id(tc_t, "canonicalDeploy")
        || !has_id(tc_t, "candidateContract")
        || !has_id(tc_t, "candidateBytes")
        || !has_id(tc_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean candidate_total_correct must apply WrelaTargets.Isa.WasmSharedRegionsTarget.TotalCorrectWasmSharedRegionsCanon".into(),
        ));
    }
    if !starts_pred(
        bg_t,
        "WrelaTargets.Isa.WasmSharedRegionsTarget.WithinBudgetWasmSharedRegionsCanon",
    ) || !has_id(bg_t, "canonicalBehavior")
        || !has_id(bg_t, "canonicalDeploy")
        || !has_id(bg_t, "candidateContract")
        || !has_id(bg_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean candidate_budget_ok must apply WrelaTargets.Isa.WasmSharedRegionsTarget.WithinBudgetWasmSharedRegionsCanon".into(),
        ));
    }
    if !starts_pred(nv_t, "WrelaCore.Core.Canonical.NonVacuous")
        || !has_id(nv_t, "canonicalBehavior")
    {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.lean spec_non_vacuous must apply WrelaCore.Core.Canonical.NonVacuous to canonicalBehavior".into(),
        ));
    }
    Ok(())
}
#[derive(Clone, Copy)]
pub(crate) struct AuthoredBinding<'a> {
    pub authored_bytes: &'a [u8],
    pub import_pins: &'a [(String, Vec<u8>)],
    pub canon_bytes: &'a [u8],
    pub beh_tlv: &'a [u8],
    pub dep_tlv: &'a [u8],
}
pub fn validate_authored_admit_challenge_source(
    ch_lean: &str,
    words: &[u32],
    cost: &CostBound,
) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(
        ch_lean,
        &[
            ("def", "canonicalBehavior"),
            ("def", "canonicalDeploy"),
            ("def", "authoredBytes"),
            ("def", "importPins"),
            ("def", "canonBytes"),
            ("def", "behTlv"),
            ("def", "depTlv"),
            ("def", "elabWitness"),
            ("def", "candidateWords"),
            ("def", "candidateCostBound"),
            ("theorem", "candidate_words_exact"),
            ("theorem", "candidate_cost_exact"),
            ("theorem", "candidate_total_correct"),
            ("theorem", "candidate_budget_ok"),
            ("theorem", "spec_non_vacuous"),
            ("theorem", "authored_elaboration_sound"),
        ],
    )?;
    for &(nm, expected_ty) in &[
        (
            "canonicalBehavior",
            "WrelaCore.Core.Canonical.CanonBehavior",
        ),
        ("canonicalDeploy", "WrelaCore.Core.Canonical.CanonDeploy"),
        ("authoredBytes", "List UInt8"),
        ("importPins", "List (String × List UInt8)"),
        ("canonBytes", "List UInt8"),
        ("behTlv", "List UInt8"),
        ("depTlv", "List UInt8"),
        (
            "elabWitness",
            "WrelaCore.Core.ElaborationWitness.ElabWitness",
        ),
    ] {
        let got_ty = norm_ws(&d[nm].0);
        let ok_ty = got_ty == expected_ty
            || (nm == "importPins" && got_ty == "List (Prod String (List UInt8))");
        if !ok_ty {
            return Err(ComparatorError::InvalidInput(format!(
                "authored Challenge.lean '{nm}' must have type {expected_ty}, got '{got_ty}'"
            )));
        }
        if has_id(&strip_lean_comments_ex(&d[nm].1, true, true)?, "sorry") {
            return Err(ComparatorError::InvalidInput(format!(
                "authored Challenge.lean '{nm}' forbids 'sorry' in body"
            )));
        }
    }
    check_words_cost(
        &d,
        "candidateWords",
        "candidateCostBound",
        "candidate_words_exact",
        "candidate_cost_exact",
        words,
        cost,
    )?;
    let ((tc_t, tc_b), (bg_t, bg_b), (nv_t, nv_b), (el_t, el_b)) = (
        &d["candidate_total_correct"],
        &d["candidate_budget_ok"],
        &d["spec_non_vacuous"],
        &d["authored_elaboration_sound"],
    );
    if !is_sorry_body(tc_b) || !is_sorry_body(bg_b) || !is_sorry_body(nv_b) || !is_sorry_body(el_b)
    {
        return Err(ComparatorError::InvalidInput(
            "authored Challenge.lean theorems must have body ':= sorry'".into(),
        ));
    }
    if !starts_pred(tc_t, "WrelaCore.Core.Canonical.TotalCorrectRv64")
        || !has_id(tc_t, "canonicalBehavior")
        || !has_id(tc_t, "candidateWords")
        || !has_id(tc_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "authored Challenge.lean candidate_total_correct malformed".into(),
        ));
    }
    if !starts_pred(bg_t, "WrelaCore.Core.Canonical.WithinBudgetRv64")
        || !has_id(bg_t, "canonicalBehavior")
        || !has_id(bg_t, "canonicalDeploy")
        || !has_id(bg_t, "candidateWords")
        || !has_id(bg_t, "candidateCostBound")
    {
        return Err(ComparatorError::InvalidInput(
            "authored Challenge.lean candidate_budget_ok malformed".into(),
        ));
    }
    if !starts_pred(nv_t, "WrelaCore.Core.Canonical.NonVacuous")
        || !has_id(nv_t, "canonicalBehavior")
    {
        return Err(ComparatorError::InvalidInput(
            "authored Challenge.lean spec_non_vacuous malformed".into(),
        ));
    }
    if !starts_pred(
        el_t,
        "WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound",
    ) || !has_id(el_t, "authoredBytes")
        || !has_id(el_t, "importPins")
        || !has_id(el_t, "canonBytes")
        || !has_id(el_t, "behTlv")
        || !has_id(el_t, "depTlv")
        || !has_id(el_t, "elabWitness")
    {
        return Err(ComparatorError::InvalidInput(
            "authored Challenge.lean authored_elaboration_sound must apply WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound to (authoredBytes, importPins, canonBytes, behTlv, depTlv, elabWitness)".into(),
        ));
    }
    Ok(())
}
pub fn validate_refute_challenge_source(ch_lean: &str) -> Result<(), ComparatorError> {
    let d = parse_strict_challenge_decls(
        ch_lean,
        &[("def", "canonicalBehavior"), ("theorem", "spec_impossible")],
    )?;
    if norm_ws(&d["canonicalBehavior"].0) != "WrelaCore.Core.Canonical.CanonBehavior" {
        return Err(ComparatorError::InvalidInput(
            "refute Challenge.lean 'canonicalBehavior' must have type WrelaCore.Core.Canonical.CanonBehavior".into(),
        ));
    }
    if has_id(
        &strip_lean_comments_ex(&d["canonicalBehavior"].1, true, true)?,
        "sorry",
    ) {
        return Err(ComparatorError::InvalidInput(
            "refute Challenge.lean 'canonicalBehavior' forbids 'sorry' in body".into(),
        ));
    }
    let (imp_t, imp_b) = &d["spec_impossible"];
    if !is_sorry_body(imp_b) {
        return Err(ComparatorError::InvalidInput(
            "refute Challenge.lean 'spec_impossible' must have body ':= sorry'".into(),
        ));
    }
    if !starts_pred(imp_t, "WrelaCore.Core.Canonical.SpecImpossibleRv64")
        || !has_id(imp_t, "canonicalBehavior")
    {
        return Err(ComparatorError::InvalidInput(
            "refute Challenge.lean 'spec_impossible' must apply WrelaCore.Core.Canonical.SpecImpossibleRv64 to canonicalBehavior".into(),
        ));
    }
    Ok(())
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
        "import Lean\nopen Lean\nprivate def hasForbiddenTypeRef (e : Expr) : Option Name := e.getUsedConstants.find? fun c => match c.components with | `IO :: _ | `EIO :: _ | `Lean :: `Syntax :: _ | `Lean :: `Macro :: _ | `Lean :: `Elab :: _ | `Lean :: `Meta :: _ => true | _ => false\n",
        "def main (args : List String) : IO Unit := do\n  let modStr := args.head!\n  initSearchPath (← findSysroot)\n  let modName := Syntax.decodeNameLit (\"`\" ++ modStr) |>.get!\n  let env ← importModules #[{ module := modName }] {}\n  let some idx := env.getModuleIdx? modName | throw (IO.userError s!\"module not found: {modStr}\")\n",
        "  if (Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:csimp\"\n  if (Lean.Parser.parserExtension.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:syntax_parser\"\n  if (Lean.Elab.macroAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:macro\"\n  if (Lean.Elab.Command.commandElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:command_elab\"\n  if (Lean.Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:term_elab\"\n  if (Lean.Elab.Tactic.tacticElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:tactic_elab\"\n  if (Lean.regularInitAttr.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:initialize\"\n  if (Lean.builtinInitAttr.ext.getModuleEntries env idx).size > 0 then IO.println \"WRELA_EXT_FORBIDDEN:builtin_initialize\"\n",
        "  let mdata := env.header.moduleData[idx]!\n  for imp in mdata.imports do IO.println s!\"WRELA_IMPORT_JSON:{(Json.mkObj [(\"module\", Json.str imp.module.toString)]).compress}\"\n  for n in mdata.constNames do if let some ci := env.constants.find? n then\n    let (kind, nm) := if (Lean.Compiler.getImplementedBy? env n).isSome then (\"implemented_by\", n.toString) else if Lean.isExtern env n then (\"extern\", n.toString) else if let some badRef := hasForbiddenTypeRef ci.type then (\"forbidden_meta_type\", s!\"{n} (references {badRef})\") else (match ci with | .axiomInfo _ => \"axiom\" | .opaqueInfo _ => \"opaque\" | .quotInfo _ => \"quot\" | .thmInfo _ => \"thm\" | .defnInfo v => if v.safety == DefinitionSafety.safe then \"def\" else \"unsafe_def\" | .inductInfo v => if v.isUnsafe then \"unsafe_induct\" else \"induct\" | .ctorInfo v => if v.isUnsafe then \"unsafe_ctor\" else \"ctor\" | .recInfo v => if v.isUnsafe then \"unsafe_rec\" else \"rec\", n.toString)\n    IO.println s!\"WRELA_CONST_JSON:{(Json.mkObj [(\"kind\", Json.str kind), (\"name\", Json.str nm)]).compress}\"\n",
    );
    fs::write(&script_path, script).map_err(|e| ComparatorError::Io {
        path: Some(script_path.clone()),
        message: e.to_string(),
    })?;
    let args: Vec<&OsStr> = vec![
        env.lean_bin.as_os_str(),
        OsStr::new("--run"),
        script_path.as_os_str(),
        OsStr::new(lib_name),
    ];
    let mut extra_ro = vec![inspect_ws.path().to_path_buf()];
    if let Some(ro) = ro_stdlib_dir {
        extra_ro.push(ro.to_path_buf());
    }
    let eo = env.sandbox_env_vars(ro_stdlib_dir, lib_ws);
    let er: Vec<(&str, &str)> = eo.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox_for_env(
        env,
        lib_ws,
        false,
        &extra_ro,
        &args,
        &er,
        DEFAULT_SANDBOX_TIMEOUT,
        MAX_CAPTURE_BYTES,
    )?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("inspect stdlib {lib_name} (sandboxed)"),
            stderr: combine_process_output(&output),
        });
    }
    let (mut all_consts, mut imports, mut has_td, mut seen, mut seen_i) = (
        Vec::new(),
        Vec::new(),
        false,
        BTreeSet::new(),
        BTreeSet::new(),
    );
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        if let Some(k) = line.strip_prefix("WRELA_EXT_FORBIDDEN:") {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib '{lib_name}' registers forbidden extension '{k}'"
            )));
        }
        if let Some(p) = line.strip_prefix("WRELA_IMPORT_JSON:") {
            let m = parse_json(p)
                .map_err(|e| ComparatorError::MalformedReport(e.to_string()))?
                .req_str("module")
                .map_err(ComparatorError::MalformedReport)?
                .to_string();
            if seen_i.insert(m.clone()) {
                imports.push(m);
            }
            continue;
        }
        let Some(p) = line.strip_prefix("WRELA_CONST_JSON:") else {
            continue;
        };
        let obj = parse_json(p).map_err(|e| ComparatorError::MalformedReport(e.to_string()))?;
        let (kind, name) = (
            obj.req_str("kind")
                .map_err(ComparatorError::MalformedReport)?,
            obj.req_str("name")
                .map_err(ComparatorError::MalformedReport)?
                .to_string(),
        );
        match kind {
            "axiom"
            | "opaque"
            | "quot"
            | "implemented_by"
            | "extern"
            | "forbidden_meta_type"
            | "unsafe_def"
            | "unsafe_induct"
            | "unsafe_ctor"
            | "unsafe_rec" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib '{lib_name}' declares forbidden {kind} '{name}'"
                )));
            }
            "thm" | "def" => {
                has_td = true;
                if seen.insert(name.clone()) {
                    all_consts.push(name);
                }
            }
            "induct" | "ctor" | "rec" => {
                if seen.insert(name.clone()) {
                    all_consts.push(name);
                }
            }
            o => {
                return Err(ComparatorError::MalformedReport(format!(
                    "unexpected kind '{o}' in stdlib '{lib_name}'"
                )));
            }
        }
    }
    if !has_td {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib '{lib_name}' declares zero safe theorems/defs"
        )));
    }
    Ok(InspectedStdlibModule {
        const_names: all_consts,
        imports,
    })
}
fn parse_const_segs(name: &str) -> Vec<String> {
    let (b, mut segs, mut cur, mut i) = (name.as_bytes(), Vec::new(), String::new(), 0usize);
    while i < b.len() {
        if name[i..].starts_with('«') {
            let o = '«'.len_utf8();
            if let Some(r) = name[i + o..].find('»') {
                cur.push_str(&name[i + o..i + o + r]);
                i += o + r + '»'.len_utf8();
                continue;
            }
            cur.push_str(&name[i + o..]);
            break;
        }
        if b[i] == b'.' {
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
#[derive(Default)]
pub(crate) enum ExprKind {
    #[default]
    Other,
    Const(u64),
    App(u64, u64),
    Let(u64, u64),
    Mdata(u64),
    Bvar(u64),
    NatLit(String),
    StrLit(String),
}
#[derive(Default)]
pub(crate) struct ExprNode {
    pub(crate) kind: ExprKind,
    pub(crate) child_exprs: Vec<u64>,
    pub(crate) const_names: Vec<u64>,
}
#[derive(Default)]
struct DeclNode {
    ty_expr: Option<u64>,
    val_expr: Option<u64>,
    exprs: Vec<u64>,
    direct_consts: Vec<u64>,
}
#[derive(Default)]
pub(crate) struct ParsedExportGraph {
    pub(crate) names: BTreeMap<u64, Vec<String>>,
    pub(crate) exprs: BTreeMap<u64, ExprNode>,
    decls: BTreeMap<u64, DeclNode>,
    axiom_ids: BTreeSet<u64>,
}
fn u64_f(v: &JsonValue, k: &str) -> Option<u64> {
    v.get(k).and_then(JsonValue::as_u64)
}
fn parse_export_ndjson_graph(
    export_ndjson: &[u8],
    axioms_only: bool,
) -> Result<ParsedExportGraph, ComparatorError> {
    let text = std::str::from_utf8(export_ndjson)
        .map_err(|e| ComparatorError::MalformedReport(format!("NDJSON export not UTF-8: {e}")))?;
    let mut names = BTreeMap::from([(0u64, Vec::new())]);
    let mut level_ids = BTreeSet::from([0u64]);
    let (mut exprs, mut decls, mut axiom_ids) = (
        BTreeMap::<u64, ExprNode>::new(),
        BTreeMap::<u64, DeclNode>::new(),
        BTreeSet::new(),
    );
    const KINDS: &[&str] = &[
        "in",
        "ie",
        "il",
        "axiom",
        "thm",
        "def",
        "opaque",
        "quot",
        "inductive",
    ];
    for (ln, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty()
            || (axioms_only
                && !line.contains("\\u")
                && !line.contains("\"in\"")
                && !line.contains("\"axiom\""))
        {
            continue;
        }
        let val = parse_json(line).map_err(|e| {
            ComparatorError::MalformedReport(format!("malformed NDJSON line {}: {e}", ln + 1))
        })?;
        if KINDS.iter().filter(|&&k| val.get(k).is_some()).count() > 1 {
            return Err(ComparatorError::MalformedReport(format!(
                "NDJSON line {} combines multiple kinds",
                ln + 1
            )));
        }
        if let Some(nid) = u64_f(&val, "in") {
            if nid == 0 || names.contains_key(&nid) {
                return Err(ComparatorError::MalformedReport(format!(
                    "bad NDJSON name ID {nid} at line {}",
                    ln + 1
                )));
            }
            if let Some(o) = val.get("str")
                && let (Some(pre), Some(seg)) =
                    (u64_f(o, "pre"), o.get("str").and_then(JsonValue::as_str))
            {
                let mut s = names.get(&pre).cloned().unwrap_or_default();
                s.push(seg.into());
                names.insert(nid, s);
            } else if let Some(o) = val.get("num")
                && let (Some(pre), Some(num)) = (u64_f(o, "pre"), u64_f(o, "i"))
            {
                let mut s = names.get(&pre).cloned().unwrap_or_default();
                s.push(num.to_string());
                names.insert(nid, s);
            }
            continue;
        }
        if axioms_only {
            if let Some(nid) = val.get("axiom").and_then(|o| u64_f(o, "name")) {
                axiom_ids.insert(nid);
            }
            continue;
        }
        if let Some(lid) = u64_f(&val, "il") {
            if lid == 0 || !level_ids.insert(lid) {
                return Err(ComparatorError::MalformedReport(format!(
                    "bad NDJSON level ID {lid} at line {}",
                    ln + 1
                )));
            }
            continue;
        }
        if let Some(eid) = u64_f(&val, "ie") {
            if exprs.contains_key(&eid) {
                return Err(ComparatorError::MalformedReport(format!(
                    "duplicate NDJSON expr ID {eid} at line {}",
                    ln + 1
                )));
            }
            let mut n = ExprNode::default();
            if let Some(o) = val.get("const")
                && let Some(nid) = u64_f(o, "name")
            {
                n.kind = ExprKind::Const(nid);
                n.const_names.push(nid);
            } else if let Some(o) = val.get("app") {
                let (f, a) = (u64_f(o, "fn"), u64_f(o, "arg"));
                if let (Some(fv), Some(av)) = (f, a) {
                    n.kind = ExprKind::App(fv, av);
                }
                n.child_exprs.extend([f, a].into_iter().flatten());
            } else if let Some(o) = val.get("forallE") {
                n.child_exprs
                    .extend([u64_f(o, "type"), u64_f(o, "body")].into_iter().flatten());
            } else if let Some(o) = val.get("lam") {
                n.child_exprs
                    .extend([u64_f(o, "type"), u64_f(o, "body")].into_iter().flatten());
            } else if let Some(o) = val.get("letE") {
                let (t, v, b) = (u64_f(o, "type"), u64_f(o, "value"), u64_f(o, "body"));
                if let (Some(vv), Some(bv)) = (v, b) {
                    n.kind = ExprKind::Let(vv, bv);
                }
                n.child_exprs.extend([t, v, b].into_iter().flatten());
            } else if let Some(o) = val.get("proj") {
                let (tn, e) = (
                    u64_f(o, "typeName"),
                    u64_f(o, "struct").or_else(|| u64_f(o, "expr")),
                );
                n.const_names.extend(tn);
                n.child_exprs.extend(e);
            } else if let Some(e) = val.get("mdata").and_then(|o| u64_f(o, "expr")) {
                n.kind = ExprKind::Mdata(e);
                n.child_exprs.push(e);
            } else if let Some(idx) = u64_f(&val, "bvar") {
                n.kind = ExprKind::Bvar(idx);
            } else if let Some(s) = val
                .get("natVal")
                .or_else(|| val.get("lit").and_then(|o| o.get("natVal")))
                .and_then(JsonValue::as_str)
            {
                n.kind = ExprKind::NatLit(s.into());
            } else if let Some(s) = val
                .get("strVal")
                .or_else(|| val.get("lit").and_then(|o| o.get("strVal")))
                .and_then(JsonValue::as_str)
            {
                n.kind = ExprKind::StrLit(s.into());
            }
            exprs.insert(eid, n);
            continue;
        }
        for key in ["thm", "def", "opaque", "axiom"] {
            if let Some(o) = val.get(key)
                && let Some(nid) = u64_f(o, "name")
            {
                let e = decls.entry(nid).or_default();
                if let Some(ty) = u64_f(o, "type") {
                    e.ty_expr = Some(ty);
                    e.exprs.push(ty);
                }
                if let Some(v) = u64_f(o, "value") {
                    e.val_expr = Some(v);
                    e.exprs.push(v);
                }
                if key == "axiom" {
                    axiom_ids.insert(nid);
                }
            }
        }
        if let Some(ind) = val.get("inductive") {
            for ak in ["types", "ctors", "recs"] {
                for item in ind.get(ak).and_then(JsonValue::as_array).unwrap_or(&[]) {
                    if let Some(nid) = u64_f(item, "name") {
                        let e = decls.entry(nid).or_default();
                        e.exprs.extend(u64_f(item, "type"));
                        e.direct_consts.extend(u64_f(item, "induct"));
                        e.direct_consts.extend(
                            item.get("ctors")
                                .and_then(JsonValue::as_array)
                                .unwrap_or(&[])
                                .iter()
                                .filter_map(JsonValue::as_u64),
                        );
                        for r in item
                            .get("rules")
                            .and_then(JsonValue::as_array)
                            .unwrap_or(&[])
                        {
                            e.direct_consts.extend(u64_f(r, "ctor"));
                            e.exprs.extend(u64_f(r, "rhs"));
                        }
                    }
                }
            }
        }
    }
    Ok(ParsedExportGraph {
        names,
        exprs,
        decls,
        axiom_ids,
    })
}
pub(crate) fn unwrap_mdata(g: &ParsedExportGraph, mut eid: u64) -> Option<u64> {
    let mut seen = BTreeSet::new();
    while seen.insert(eid) {
        match g.exprs.get(&eid)?.kind {
            ExprKind::Mdata(x) => eid = x,
            _ => return Some(eid),
        }
    }
    None
}
pub(crate) fn expr_spine(g: &ParsedExportGraph, mut eid: u64) -> Option<(Vec<String>, Vec<u64>)> {
    let (mut args, mut seen) = (Vec::new(), BTreeSet::new());
    while let Some(u) = unwrap_mdata(g, eid) {
        if !seen.insert(u) {
            return None;
        }
        match g.exprs.get(&u)?.kind {
            ExprKind::App(f, a) => {
                args.push(a);
                eid = f;
            }
            ExprKind::Const(n) => {
                args.reverse();
                return Some((g.names.get(&n)?.clone(), args));
            }
            _ => return None,
        }
    }
    None
}
pub(crate) fn expr_is_const(g: &ParsedExportGraph, eid: u64, name: &str) -> bool {
    unwrap_mdata(g, eid)
        .and_then(|u| match g.exprs.get(&u)?.kind {
            ExprKind::Const(n) => Some(g.names.get(&n)? == &parse_const_segs(name)),
            _ => None,
        })
        .unwrap_or(false)
}
fn decl_ty(g: &ParsedExportGraph, name: &str) -> Result<u64, ComparatorError> {
    let want = parse_const_segs(name);
    g.decls
        .iter()
        .find_map(|(id, d)| {
            (g.names.get(id) == Some(&want))
                .then_some(d.ty_expr)
                .flatten()
        })
        .ok_or_else(|| {
            ComparatorError::InvalidInput(format!("exported Challenge missing decl '{name}'"))
        })
}
fn decl_val(g: &ParsedExportGraph, name: &str) -> Result<u64, ComparatorError> {
    let want = parse_const_segs(name);
    g.decls
        .iter()
        .find_map(|(id, d)| {
            (g.names.get(id) == Some(&want))
                .then_some(d.val_expr)
                .flatten()
        })
        .ok_or_else(|| {
            ComparatorError::InvalidInput(format!(
                "exported Challenge missing concrete definition body for '{name}'"
            ))
        })
}
fn expect_spine(
    g: &ParsedExportGraph,
    eid: u64,
    label: &str,
    head: &str,
    arity: usize,
) -> Result<Vec<u64>, ComparatorError> {
    let (segs, args) = expr_spine(g, eid).ok_or_else(|| {
        ComparatorError::InvalidInput(format!(
            "exported Challenge '{label}' has non-constant spine"
        ))
    })?;
    if segs != parse_const_segs(head) || args.len() != arity {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Challenge '{label}' spine mismatch: expected '{head}/{arity}', got '{}/{}'",
            segs.join("."),
            args.len()
        )));
    }
    Ok(args)
}
fn expect_arg_const(
    g: &ParsedExportGraph,
    eid: u64,
    label: &str,
    name: &str,
) -> Result<(), ComparatorError> {
    if !expr_is_const(g, eid, name) {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Challenge '{label}' positional arg must be exact const '{name}'"
        )));
    }
    Ok(())
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_challenge_export(
    ch_export: &[u8],
    beh: &CanonBehavior,
    dep: &CanonDeploy,
    words: &[u32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
    authored: Option<&AuthoredBinding<'_>>,
) -> Result<(), ComparatorError> {
    let g = parse_export_ndjson_graph(ch_export, false)?;
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalBehavior")?,
        "canonicalBehavior(type)",
        "WrelaCore.Core.Canonical.CanonBehavior",
    )?;
    let decoded_beh = lean_canon_behavior(&g, decl_val(&g, "canonicalBehavior")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_beh != beh {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'canonicalBehavior' does not match verified behavior TLV".into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalDeploy")?,
        "canonicalDeploy(type)",
        "WrelaCore.Core.Canonical.CanonDeploy",
    )?;
    let decoded_dep = lean_canon_deploy(&g, decl_val(&g, "canonicalDeploy")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_dep != dep {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'canonicalDeploy' does not match verified deploy TLV".into(),
        ));
    }
    let we = expect_spine(
        &g,
        decl_ty(&g, "candidate_words_exact")?,
        "candidate_words_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, we[1], "candidate_words_exact(lhs)", "candidateWords")?;
    let decoded_words = lean_words_list(&g, we[2]).map_err(ComparatorError::InvalidInput)?;
    if decoded_words != words {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'candidate_words_exact' words do not match --bin".into(),
        ));
    }
    let ce = expect_spine(
        &g,
        decl_ty(&g, "candidate_cost_exact")?,
        "candidate_cost_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, ce[1], "candidate_cost_exact(lhs)", "candidateCostBound")?;
    let decoded_cost = lean_cost_bound(&g, ce[2]).map_err(ComparatorError::InvalidInput)?;
    if &decoded_cost != cost {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'candidate_cost_exact' cost bound does not match --cost".into(),
        ));
    }
    let tc = expect_spine(
        &g,
        decl_ty(&g, "candidate_total_correct")?,
        "candidate_total_correct",
        "WrelaCore.Core.Canonical.TotalCorrectRv64",
        5,
    )?;
    let expected_frame = crate::challenge::rv64_target_frame_const(&dep.target)
        .map_err(ComparatorError::InvalidInput)?;
    expect_arg_const(&g, tc[0], "candidate_total_correct(frame)", expected_frame)?;
    expect_arg_const(
        &g,
        tc[1],
        "candidate_total_correct(beh)",
        "canonicalBehavior",
    )?;
    expect_arg_const(
        &g,
        tc[2],
        "candidate_total_correct(words)",
        "candidateWords",
    )?;
    expect_arg_const(
        &g,
        tc[3],
        "candidate_total_correct(cost)",
        "candidateCostBound",
    )?;
    if !lean_canon_is_empty_list(&g, tc[4]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'candidate_total_correct' must use empty childMap for standalone canonical admission"
                .into(),
        ));
    }
    let bg = expect_spine(
        &g,
        decl_ty(&g, "candidate_budget_ok")?,
        "candidate_budget_ok",
        "WrelaCore.Core.Canonical.WithinBudgetRv64",
        7,
    )?;
    expect_arg_const(&g, bg[0], "candidate_budget_ok(beh)", "canonicalBehavior")?;
    expect_arg_const(&g, bg[1], "candidate_budget_ok(dep)", "canonicalDeploy")?;
    expect_arg_const(&g, bg[2], "candidate_budget_ok(words)", "candidateWords")?;
    expect_arg_const(&g, bg[3], "candidate_budget_ok(cost)", "candidateCostBound")?;
    let (req_min, req_max) = beh.required_size_range();
    if min_n > max_n || min_n > req_min || max_n < req_max {
        return Err(ComparatorError::InvalidInput(format!(
            "canonical size range ({min_n}..={max_n}) does not cover required behavior size range ({req_min}..={req_max})"
        )));
    }
    let bg_min = lean_canon_nat(&g, bg[4]).map_err(ComparatorError::InvalidInput)?;
    let bg_max = lean_canon_nat(&g, bg[5]).map_err(ComparatorError::InvalidInput)?;
    if bg_min != min_n || bg_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Challenge 'candidate_budget_ok' size range ({bg_min}..={bg_max}) != expected ({min_n}..={max_n})"
        )));
    }
    if !lean_canon_is_empty_list(&g, bg[6]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'candidate_budget_ok' must use empty childMap for standalone canonical admission"
                .into(),
        ));
    }
    let nv = expect_spine(
        &g,
        decl_ty(&g, "spec_non_vacuous")?,
        "spec_non_vacuous",
        "WrelaCore.Core.Canonical.NonVacuous",
        2,
    )?;
    expect_arg_const(&g, nv[0], "spec_non_vacuous(beh)", "canonicalBehavior")?;
    if !lean_canon_is_empty_list(&g, nv[1]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported Challenge 'spec_non_vacuous' must use empty childMap for standalone canonical admission"
                .into(),
        ));
    }
    if let Some(auth) = authored {
        let el = expect_spine(
            &g,
            decl_ty(&g, "authored_elaboration_sound")?,
            "authored_elaboration_sound",
            "WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound",
            6,
        )?;
        expect_arg_const(
            &g,
            el[0],
            "authored_elaboration_sound(authoredSrc)",
            "authoredBytes",
        )?;
        expect_arg_const(
            &g,
            el[1],
            "authored_elaboration_sound(importPins)",
            "importPins",
        )?;
        expect_arg_const(
            &g,
            el[2],
            "authored_elaboration_sound(canonSrc)",
            "canonBytes",
        )?;
        expect_arg_const(&g, el[3], "authored_elaboration_sound(behTlv)", "behTlv")?;
        expect_arg_const(&g, el[4], "authored_elaboration_sound(depTlv)", "depTlv")?;
        expect_arg_const(
            &g,
            el[5],
            "authored_elaboration_sound(witness)",
            "elabWitness",
        )?;
        expect_arg_const(
            &g,
            decl_ty(&g, "elabWitness")?,
            "elabWitness(type)",
            "WrelaCore.Core.ElaborationWitness.ElabWitness",
        )?;
        let got_authored = lean_canon_bytes(&g, decl_val(&g, "authoredBytes")?)
            .map_err(ComparatorError::InvalidInput)?;
        if got_authored.as_slice() != auth.authored_bytes {
            return Err(ComparatorError::InvalidInput(
                "exported Challenge 'authoredBytes' does not match exact --authored-spec bytes"
                    .into(),
            ));
        }
        let got_pins = lean_canon_import_pins(&g, decl_val(&g, "importPins")?)
            .map_err(ComparatorError::InvalidInput)?;
        if got_pins.as_slice() != auth.import_pins {
            return Err(ComparatorError::InvalidInput(
                "exported Challenge 'importPins' does not match exact verified --import-src pins"
                    .into(),
            ));
        }
        let got_canon = lean_canon_bytes(&g, decl_val(&g, "canonBytes")?)
            .map_err(ComparatorError::InvalidInput)?;
        if got_canon.as_slice() != auth.canon_bytes {
            return Err(ComparatorError::InvalidInput(
                "exported Challenge 'canonBytes' does not match exact --spec canonical bytes"
                    .into(),
            ));
        }
        let got_beh =
            lean_canon_bytes(&g, decl_val(&g, "behTlv")?).map_err(ComparatorError::InvalidInput)?;
        if got_beh.as_slice() != auth.beh_tlv {
            return Err(ComparatorError::InvalidInput(
                "exported Challenge 'behTlv' does not match exact --behavior-tlv bytes".into(),
            ));
        }
        let got_dep =
            lean_canon_bytes(&g, decl_val(&g, "depTlv")?).map_err(ComparatorError::InvalidInput)?;
        if got_dep.as_slice() != auth.dep_tlv {
            return Err(ComparatorError::InvalidInput(
                "exported Challenge 'depTlv' does not match exact --deploy-tlv bytes".into(),
            ));
        }
    }
    Ok(())
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_wasm_challenge_export(
    ch_export: &[u8],
    beh: &CanonBehavior,
    dep: &CanonDeploy,
    raw_bytes: &[u8],
    artifact_sha256: &[u8; 32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
) -> Result<(), ComparatorError> {
    if dep.target != "wasm_int" {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm Challenge.ndjson requires deploy target 'wasm_int', got '{}'",
            dep.target
        )));
    }
    if dep.memory_mode != wrela_admit::canon_roundtrip::CanonMemoryMode::Private {
        return Err(ComparatorError::InvalidInput(
            "Wasm Challenge.ndjson requires memory_mode 'private' (shared_regions rejected fail-closed)".into(),
        ));
    }
    let g = parse_export_ndjson_graph(ch_export, false)?;
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalBehavior")?,
        "canonicalBehavior(type)",
        "WrelaCore.Core.Canonical.CanonBehavior",
    )?;
    let decoded_beh = lean_canon_behavior(&g, decl_val(&g, "canonicalBehavior")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_beh != beh {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'canonicalBehavior' does not match verified behavior TLV"
                .into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalDeploy")?,
        "canonicalDeploy(type)",
        "WrelaCore.Core.Canonical.CanonDeploy",
    )?;
    let decoded_dep = lean_canon_deploy(&g, decl_val(&g, "canonicalDeploy")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_dep != dep {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'canonicalDeploy' does not match verified deploy TLV".into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "candidateContract")?,
        "candidateContract(type)",
        "WrelaTargets.Isa.WasmTarget.WasmAppContract",
    )?;
    let contract = lean_wasm_app_contract(&g, decl_val(&g, "candidateContract")?)
        .map_err(ComparatorError::InvalidInput)?;
    if !contract.is_private_profile {
        return Err(ComparatorError::InvalidInput(
            "Wasm application Challenge MUST use profile WasmExecProfile.wasm_int_private (wasm_frame_adapter is forbidden for applications)".into(),
        ));
    }
    if contract.layout_mem_bytes > dep.max_mem_bytes {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm contract layout '{}' memory ({} bytes) exceeds deploy max_mem_bytes ({})",
            contract.layout_name, contract.layout_mem_bytes, dep.max_mem_bytes
        )));
    }
    if contract.entry_name != "handle_frame" || !contract.is_i32_pair_to_i32 {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm contract entry must be 'handle_frame : (i32, i32) -> i32', got '{}' (i32PairToI32={})",
            contract.entry_name, contract.is_i32_pair_to_i32
        )));
    }
    if contract.expected_digest.as_deref() != Some(artifact_sha256.as_slice()) {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'candidateContract.expectedDigest' does not match exact --bin SHA-256".into(),
        ));
    }

    let be = expect_spine(
        &g,
        decl_ty(&g, "candidate_bytes_exact")?,
        "candidate_bytes_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, be[1], "candidate_bytes_exact(lhs)", "candidateBytes")?;
    let decoded_bytes = lean_canon_bytes(&g, be[2]).map_err(ComparatorError::InvalidInput)?;
    if decoded_bytes.as_slice() != raw_bytes {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'candidate_bytes_exact' bytes do not match exact --bin file"
                .into(),
        ));
    }

    let ce = expect_spine(
        &g,
        decl_ty(&g, "candidate_cost_exact")?,
        "candidate_cost_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, ce[1], "candidate_cost_exact(lhs)", "candidateCostBound")?;
    let decoded_cost = lean_cost_bound(&g, ce[2]).map_err(ComparatorError::InvalidInput)?;
    if &decoded_cost != cost {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'candidate_cost_exact' cost bound does not match --cost"
                .into(),
        ));
    }

    let (req_min, req_max) = beh.required_size_range();
    if min_n > max_n || min_n > req_min || max_n < req_max {
        return Err(ComparatorError::InvalidInput(format!(
            "canonical size range ({min_n}..={max_n}) does not cover required behavior size range ({req_min}..={req_max})"
        )));
    }
    let dep_axis = wrela_admit::cas::AxisBound {
        lin_num: dep.step_budget.lin_num,
        lin_den: dep.step_budget.lin_den,
        log_mul: dep.step_budget.log_mul,
        quad_mul: dep.step_budget.quad_mul,
        const_val: dep.step_budget.const_val,
    };
    let eff_branch = contract
        .cost_bound
        .branch
        .saturating_add(contract.cost_bound.call);
    let (tc_segs, tc) =
        expr_spine(&g, decl_ty(&g, "candidate_total_correct")?).ok_or_else(|| {
            ComparatorError::InvalidInput(
                "exported Wasm Challenge 'candidate_total_correct' has non-constant spine".into(),
            )
        })?;
    let is_seq_canon =
        tc_segs == parse_const_segs("WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon");
    let is_scalar_canon =
        tc_segs == parse_const_segs("WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon");
    if (!is_scalar_canon && !is_seq_canon) || tc.len() != 8 {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm Challenge 'candidate_total_correct' spine mismatch: got '{}/{}'",
            tc_segs.join("."),
            tc.len()
        )));
    }
    let eval_max = cost.eval(max_n);
    if contract.cost_bound.alu > eval_max.alu
        || contract.cost_bound.mem > eval_max.mem
        || eff_branch > eval_max.branch
        || contract.cost_bound.mul_div > eval_max.mul_div
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm contract costBound ({:?}, branch+call={eff_branch}) exceeds --cost bound ({eval_max:?}) at n={max_n}",
            contract.cost_bound
        )));
    }
    if !is_seq_canon {
        let eval_min = cost.eval(min_n);
        if contract.cost_bound.alu > eval_min.alu
            || contract.cost_bound.mem > eval_min.mem
            || eff_branch > eval_min.branch
            || contract.cost_bound.mul_div > eval_min.mul_div
        {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm contract costBound ({:?}, branch+call={eff_branch}) exceeds --cost bound ({eval_min:?}) at n={min_n}",
                contract.cost_bound
            )));
        }
    }
    for sample_n in [min_n, max_n] {
        let dep_budget = dep_axis.eval_u128(sample_n);
        if cost.total_steps_u128(sample_n) > dep_budget {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm --cost total ({}) exceeds deploy step budget ({dep_budget}) at n={sample_n}",
                cost.total_steps_u128(sample_n)
            )));
        }
        if (!is_seq_canon || sample_n == max_n)
            && (contract.cost_bound.total() as u128) > dep_budget
        {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm contract costBound total ({}) exceeds deploy step budget ({dep_budget}) at n={sample_n}",
                contract.cost_bound.total()
            )));
        }
    }
    expect_arg_const(
        &g,
        tc[0],
        "candidate_total_correct(beh)",
        "canonicalBehavior",
    )?;
    expect_arg_const(&g, tc[1], "candidate_total_correct(dep)", "canonicalDeploy")?;
    expect_arg_const(
        &g,
        tc[2],
        "candidate_total_correct(contract)",
        "candidateContract",
    )?;
    expect_arg_const(
        &g,
        tc[3],
        "candidate_total_correct(bytes)",
        "candidateBytes",
    )?;
    expect_arg_const(
        &g,
        tc[4],
        "candidate_total_correct(cost)",
        "candidateCostBound",
    )?;
    let tc_min = lean_canon_nat(&g, tc[5]).map_err(ComparatorError::InvalidInput)?;
    let tc_max = lean_canon_nat(&g, tc[6]).map_err(ComparatorError::InvalidInput)?;
    if tc_min != min_n || tc_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm Challenge 'candidate_total_correct' size range ({tc_min}..={tc_max}) != expected ({min_n}..={max_n})"
        )));
    }
    let tc_dig = lean_option_bytes(&g, tc[7]).map_err(ComparatorError::InvalidInput)?;
    if tc_dig.as_deref() != Some(artifact_sha256.as_slice()) {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'candidate_total_correct' digest does not match --bin SHA-256"
                .into(),
        ));
    }

    let bg_head = if is_seq_canon {
        "WrelaTargets.Isa.WasmSeqTarget.WithinBudgetWasmSeqCanon"
    } else {
        "WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon"
    };
    let bg = expect_spine(
        &g,
        decl_ty(&g, "candidate_budget_ok")?,
        "candidate_budget_ok",
        bg_head,
        6,
    )?;
    expect_arg_const(&g, bg[0], "candidate_budget_ok(beh)", "canonicalBehavior")?;
    expect_arg_const(&g, bg[1], "candidate_budget_ok(dep)", "canonicalDeploy")?;
    expect_arg_const(
        &g,
        bg[2],
        "candidate_budget_ok(contract)",
        "candidateContract",
    )?;
    expect_arg_const(&g, bg[3], "candidate_budget_ok(cost)", "candidateCostBound")?;
    let bg_min = lean_canon_nat(&g, bg[4]).map_err(ComparatorError::InvalidInput)?;
    let bg_max = lean_canon_nat(&g, bg[5]).map_err(ComparatorError::InvalidInput)?;
    if bg_min != min_n || bg_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm Challenge 'candidate_budget_ok' size range ({bg_min}..={bg_max}) != expected ({min_n}..={max_n})"
        )));
    }

    let nv = expect_spine(
        &g,
        decl_ty(&g, "spec_non_vacuous")?,
        "spec_non_vacuous",
        "WrelaCore.Core.Canonical.NonVacuous",
        2,
    )?;
    expect_arg_const(&g, nv[0], "spec_non_vacuous(beh)", "canonicalBehavior")?;
    if !lean_canon_is_empty_list(&g, nv[1]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm Challenge 'spec_non_vacuous' must use empty childMap for standalone canonical admission"
                .into(),
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_wasm_simd_challenge_export(
    ch_export: &[u8],
    beh: &CanonBehavior,
    dep: &CanonDeploy,
    raw_bytes: &[u8],
    artifact_sha256: &[u8; 32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
) -> Result<(), ComparatorError> {
    if dep.target != "wasm_simd128" {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm SIMD Challenge.ndjson requires deploy target 'wasm_simd128', got '{}'",
            dep.target
        )));
    }
    if dep.memory_mode != wrela_admit::canon_roundtrip::CanonMemoryMode::Private {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge.ndjson requires memory_mode 'private' (shared_regions rejected fail-closed)".into(),
        ));
    }
    let g = parse_export_ndjson_graph(ch_export, false)?;
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalBehavior")?,
        "canonicalBehavior(type)",
        "WrelaCore.Core.Canonical.CanonBehavior",
    )?;
    let decoded_beh = lean_canon_behavior(&g, decl_val(&g, "canonicalBehavior")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_beh != beh {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'canonicalBehavior' does not match verified behavior TLV"
                .into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalDeploy")?,
        "canonicalDeploy(type)",
        "WrelaCore.Core.Canonical.CanonDeploy",
    )?;
    let decoded_dep = lean_canon_deploy(&g, decl_val(&g, "canonicalDeploy")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_dep != dep {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'canonicalDeploy' does not match verified deploy TLV"
                .into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "candidateContract")?,
        "candidateContract(type)",
        "WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract",
    )?;
    let contract = lean_wasm_simd_app_contract(&g, decl_val(&g, "candidateContract")?)
        .map_err(ComparatorError::InvalidInput)?;
    if !contract.is_simd_private_profile {
        return Err(ComparatorError::InvalidInput(
            "Wasm SIMD Challenge MUST use WasmSimdExecProfile.wasm_simd128_private".into(),
        ));
    }
    if contract.layout_mem_bytes > dep.max_mem_bytes {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm SIMD contract layout '{}' memory ({} bytes) exceeds deploy max_mem_bytes ({})",
            contract.layout_name, contract.layout_mem_bytes, dep.max_mem_bytes
        )));
    }
    if contract.entry_name != "handle_frame" || !contract.is_i32_pair_to_i32 {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm SIMD contract entry must be 'handle_frame : (i32, i32) -> i32', got '{}' (i32PairToI32={})",
            contract.entry_name, contract.is_i32_pair_to_i32
        )));
    }
    if contract.expected_digest.as_deref() != Some(artifact_sha256.as_slice()) {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'candidateContract.expectedDigest' does not match exact --bin SHA-256".into(),
        ));
    }

    let be = expect_spine(
        &g,
        decl_ty(&g, "candidate_bytes_exact")?,
        "candidate_bytes_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, be[1], "candidate_bytes_exact(lhs)", "candidateBytes")?;
    let decoded_bytes = lean_canon_bytes(&g, be[2]).map_err(ComparatorError::InvalidInput)?;
    if decoded_bytes.as_slice() != raw_bytes {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'candidate_bytes_exact' bytes do not match exact --bin file".into(),
        ));
    }

    let ce = expect_spine(
        &g,
        decl_ty(&g, "candidate_cost_exact")?,
        "candidate_cost_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, ce[1], "candidate_cost_exact(lhs)", "candidateCostBound")?;
    let decoded_cost = lean_cost_bound(&g, ce[2]).map_err(ComparatorError::InvalidInput)?;
    if &decoded_cost != cost {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'candidate_cost_exact' cost bound does not match --cost"
                .into(),
        ));
    }

    let (req_min, req_max) = beh.required_size_range();
    if min_n > max_n || min_n > req_min || max_n < req_max {
        return Err(ComparatorError::InvalidInput(format!(
            "canonical size range ({min_n}..={max_n}) does not cover required behavior size range ({req_min}..={req_max})"
        )));
    }
    let dep_axis = wrela_admit::cas::AxisBound {
        lin_num: dep.step_budget.lin_num,
        lin_den: dep.step_budget.lin_den,
        log_mul: dep.step_budget.log_mul,
        quad_mul: dep.step_budget.quad_mul,
        const_val: dep.step_budget.const_val,
    };
    let eff_alu = contract
        .cost_bound
        .alu
        .saturating_add(contract.cost_bound.simd);
    let eff_branch = contract
        .cost_bound
        .branch
        .saturating_add(contract.cost_bound.call);
    let eval_max = cost.eval(max_n);
    if eff_alu > eval_max.alu
        || contract.cost_bound.mem > eval_max.mem
        || eff_branch > eval_max.branch
        || contract.cost_bound.mul_div > eval_max.mul_div
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm SIMD contract costBound ({:?}, alu+simd={eff_alu}, branch+call={eff_branch}) exceeds --cost bound ({eval_max:?}) at n={max_n}",
            contract.cost_bound
        )));
    }
    for sample_n in [min_n, max_n] {
        let dep_budget = dep_axis.eval_u128(sample_n);
        if cost.total_steps_u128(sample_n) > dep_budget {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm SIMD --cost total ({}) exceeds deploy step budget ({dep_budget}) at n={sample_n}",
                cost.total_steps_u128(sample_n)
            )));
        }
        if sample_n == max_n && (contract.cost_bound.total() as u128) > dep_budget {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm SIMD contract costBound total ({}) exceeds deploy step budget ({dep_budget}) at n={sample_n}",
                contract.cost_bound.total()
            )));
        }
    }

    let tc = expect_spine(
        &g,
        decl_ty(&g, "candidate_total_correct")?,
        "candidate_total_correct",
        "WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon",
        8,
    )?;
    expect_arg_const(
        &g,
        tc[0],
        "candidate_total_correct(beh)",
        "canonicalBehavior",
    )?;
    expect_arg_const(&g, tc[1], "candidate_total_correct(dep)", "canonicalDeploy")?;
    expect_arg_const(
        &g,
        tc[2],
        "candidate_total_correct(contract)",
        "candidateContract",
    )?;
    expect_arg_const(
        &g,
        tc[3],
        "candidate_total_correct(bytes)",
        "candidateBytes",
    )?;
    expect_arg_const(
        &g,
        tc[4],
        "candidate_total_correct(cost)",
        "candidateCostBound",
    )?;
    let tc_min = lean_canon_nat(&g, tc[5]).map_err(ComparatorError::InvalidInput)?;
    let tc_max = lean_canon_nat(&g, tc[6]).map_err(ComparatorError::InvalidInput)?;
    if tc_min != min_n || tc_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm SIMD Challenge 'candidate_total_correct' size range ({tc_min}..={tc_max}) != expected ({min_n}..={max_n})"
        )));
    }
    let tc_dig = lean_option_bytes(&g, tc[7]).map_err(ComparatorError::InvalidInput)?;
    if tc_dig.as_deref() != Some(artifact_sha256.as_slice()) {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'candidate_total_correct' digest does not match --bin SHA-256".into(),
        ));
    }

    let bg = expect_spine(
        &g,
        decl_ty(&g, "candidate_budget_ok")?,
        "candidate_budget_ok",
        "WrelaTargets.Isa.WasmSimdTarget.WithinBudgetWasmSimdCanon",
        6,
    )?;
    expect_arg_const(&g, bg[0], "candidate_budget_ok(beh)", "canonicalBehavior")?;
    expect_arg_const(&g, bg[1], "candidate_budget_ok(dep)", "canonicalDeploy")?;
    expect_arg_const(
        &g,
        bg[2],
        "candidate_budget_ok(contract)",
        "candidateContract",
    )?;
    expect_arg_const(&g, bg[3], "candidate_budget_ok(cost)", "candidateCostBound")?;
    let bg_min = lean_canon_nat(&g, bg[4]).map_err(ComparatorError::InvalidInput)?;
    let bg_max = lean_canon_nat(&g, bg[5]).map_err(ComparatorError::InvalidInput)?;
    if bg_min != min_n || bg_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm SIMD Challenge 'candidate_budget_ok' size range ({bg_min}..={bg_max}) != expected ({min_n}..={max_n})"
        )));
    }

    let nv = expect_spine(
        &g,
        decl_ty(&g, "spec_non_vacuous")?,
        "spec_non_vacuous",
        "WrelaCore.Core.Canonical.NonVacuous",
        2,
    )?;
    expect_arg_const(&g, nv[0], "spec_non_vacuous(beh)", "canonicalBehavior")?;
    if !lean_canon_is_empty_list(&g, nv[1]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm SIMD Challenge 'spec_non_vacuous' must use empty childMap for standalone canonical admission".into(),
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_wasm_shared_regions_challenge_export(
    ch_export: &[u8],
    beh: &CanonBehavior,
    dep: &CanonDeploy,
    raw_bytes: &[u8],
    artifact_sha256: &[u8; 32],
    cost: &CostBound,
    min_n: u64,
    max_n: u64,
    expected_pages: u32,
    expected_min_workers: u32,
    expected_max_workers: u32,
) -> Result<(u32, u32, u32), ComparatorError> {
    if dep.target != "wasm_shared_regions" && dep.target != "wasm_shared_regions_simd128" {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions Challenge.ndjson requires deploy target 'wasm_shared_regions' or 'wasm_shared_regions_simd128', got '{}'",
            dep.target
        )));
    }
    if dep.memory_mode != wrela_admit::canon_roundtrip::CanonMemoryMode::SharedRegions {
        return Err(ComparatorError::InvalidInput(
            "Wasm shared_regions Challenge.ndjson requires memory_mode 'shared_regions'".into(),
        ));
    }
    let g = parse_export_ndjson_graph(ch_export, false)?;
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalBehavior")?,
        "canonicalBehavior(type)",
        "WrelaCore.Core.Canonical.CanonBehavior",
    )?;
    let decoded_beh = lean_canon_behavior(&g, decl_val(&g, "canonicalBehavior")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_beh != beh {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'canonicalBehavior' does not match verified behavior TLV"
                .into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalDeploy")?,
        "canonicalDeploy(type)",
        "WrelaCore.Core.Canonical.CanonDeploy",
    )?;
    let decoded_dep = lean_canon_deploy(&g, decl_val(&g, "canonicalDeploy")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_dep != dep {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'canonicalDeploy' does not match verified deploy TLV"
                .into(),
        ));
    }
    expect_arg_const(
        &g,
        decl_ty(&g, "candidateContract")?,
        "candidateContract(type)",
        "WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsAppContract",
    )?;
    let contract = lean_wasm_shared_regions_app_contract(&g, decl_val(&g, "candidateContract")?)
        .map_err(ComparatorError::InvalidInput)?;
    if contract.target_name != dep.target {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract profile '{}' != deploy target '{}'",
            contract.target_name, dep.target
        )));
    }
    if contract.pages < 1 || contract.pages > wrela_admit::cas::WASM_SHARED_REGIONS_MAX_PAGES as u64
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract pages ({}) outside 1..={}",
            contract.pages,
            wrela_admit::cas::WASM_SHARED_REGIONS_MAX_PAGES
        )));
    }
    if contract.pages != expected_pages as u64 {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract pages ({}) does not match execution plan --shared-pages ({expected_pages})",
            contract.pages
        )));
    }
    if contract.min_workers != expected_min_workers as u64
        || contract.max_workers != expected_max_workers as u64
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract worker range ({}, {}) does not match execution plan ({expected_min_workers}, {expected_max_workers})",
            contract.min_workers, contract.max_workers
        )));
    }
    if contract.mem_bytes() > dep.max_mem_bytes {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract memory ({} bytes) exceeds deploy max_mem_bytes ({})",
            contract.mem_bytes(),
            dep.max_mem_bytes
        )));
    }
    if contract.entry_name != "run_slice" {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract entry must be 'run_slice', got '{}'",
            contract.entry_name
        )));
    }
    if contract.min_workers < 1 || contract.min_workers > contract.max_workers {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract invalid worker range ({}, {})",
            contract.min_workers, contract.max_workers
        )));
    }
    if contract.expected_digest.as_deref() != Some(artifact_sha256.as_slice()) {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'candidateContract.expectedDigest' does not match exact --bin SHA-256".into(),
        ));
    }

    let be = expect_spine(
        &g,
        decl_ty(&g, "candidate_bytes_exact")?,
        "candidate_bytes_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, be[1], "candidate_bytes_exact(lhs)", "candidateBytes")?;
    let decoded_bytes = lean_canon_bytes(&g, be[2]).map_err(ComparatorError::InvalidInput)?;
    if decoded_bytes.as_slice() != raw_bytes {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'candidate_bytes_exact' bytes do not match exact --bin file".into(),
        ));
    }

    let ce = expect_spine(
        &g,
        decl_ty(&g, "candidate_cost_exact")?,
        "candidate_cost_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, ce[1], "candidate_cost_exact(lhs)", "candidateCostBound")?;
    let decoded_cost = lean_cost_bound(&g, ce[2]).map_err(ComparatorError::InvalidInput)?;
    if &decoded_cost != cost {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'candidate_cost_exact' cost bound does not match --cost".into(),
        ));
    }

    let (req_min, req_max) = beh.required_size_range();
    if min_n > max_n || min_n > req_min || max_n < req_max {
        return Err(ComparatorError::InvalidInput(format!(
            "canonical size range ({min_n}..={max_n}) does not cover required behavior size range ({req_min}..={req_max})"
        )));
    }
    let dep_axis = wrela_admit::cas::AxisBound {
        lin_num: dep.step_budget.lin_num,
        lin_den: dep.step_budget.lin_den,
        log_mul: dep.step_budget.log_mul,
        quad_mul: dep.step_budget.quad_mul,
        const_val: dep.step_budget.const_val,
    };
    let eff_alu = contract
        .cost_bound
        .alu
        .saturating_add(contract.cost_bound.simd);
    let eff_branch = contract
        .cost_bound
        .branch
        .saturating_add(contract.cost_bound.call);
    let eval_max = cost.eval(max_n);
    if eff_alu > eval_max.alu
        || contract.cost_bound.mem > eval_max.mem
        || eff_branch > eval_max.branch
        || contract.cost_bound.mul_div > eval_max.mul_div
    {
        return Err(ComparatorError::InvalidInput(format!(
            "Wasm shared_regions contract costBound ({:?}, alu+simd={eff_alu}, branch+call={eff_branch}) exceeds --cost bound ({eval_max:?}) at n={max_n}",
            contract.cost_bound
        )));
    }
    for sample_n in [min_n, max_n] {
        let dep_budget = dep_axis.eval_u128(sample_n);
        if cost.total_steps_u128(sample_n) > dep_budget {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm shared_regions --cost total ({}) exceeds deploy step budget ({dep_budget}) at n={sample_n}",
                cost.total_steps_u128(sample_n)
            )));
        }
        if sample_n == max_n && (contract.cost_bound.total() as u128) > dep_budget {
            return Err(ComparatorError::InvalidInput(format!(
                "Wasm shared_regions contract costBound total ({}) exceeds deploy step budget ({dep_budget}) at n={sample_n}",
                contract.cost_bound.total()
            )));
        }
    }

    let tc = expect_spine(
        &g,
        decl_ty(&g, "candidate_total_correct")?,
        "candidate_total_correct",
        "WrelaTargets.Isa.WasmSharedRegionsTarget.TotalCorrectWasmSharedRegionsCanon",
        8,
    )?;
    expect_arg_const(
        &g,
        tc[0],
        "candidate_total_correct(beh)",
        "canonicalBehavior",
    )?;
    expect_arg_const(&g, tc[1], "candidate_total_correct(dep)", "canonicalDeploy")?;
    expect_arg_const(
        &g,
        tc[2],
        "candidate_total_correct(contract)",
        "candidateContract",
    )?;
    expect_arg_const(
        &g,
        tc[3],
        "candidate_total_correct(bytes)",
        "candidateBytes",
    )?;
    expect_arg_const(
        &g,
        tc[4],
        "candidate_total_correct(cost)",
        "candidateCostBound",
    )?;
    let tc_min = lean_canon_nat(&g, tc[5]).map_err(ComparatorError::InvalidInput)?;
    let tc_max = lean_canon_nat(&g, tc[6]).map_err(ComparatorError::InvalidInput)?;
    if tc_min != min_n || tc_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm shared_regions Challenge 'candidate_total_correct' size range ({tc_min}..={tc_max}) != expected ({min_n}..={max_n})"
        )));
    }
    let tc_dig = lean_option_bytes(&g, tc[7]).map_err(ComparatorError::InvalidInput)?;
    if tc_dig.as_deref() != Some(artifact_sha256.as_slice()) {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'candidate_total_correct' digest does not match --bin SHA-256".into(),
        ));
    }

    let bg = expect_spine(
        &g,
        decl_ty(&g, "candidate_budget_ok")?,
        "candidate_budget_ok",
        "WrelaTargets.Isa.WasmSharedRegionsTarget.WithinBudgetWasmSharedRegionsCanon",
        6,
    )?;
    expect_arg_const(&g, bg[0], "candidate_budget_ok(beh)", "canonicalBehavior")?;
    expect_arg_const(&g, bg[1], "candidate_budget_ok(dep)", "canonicalDeploy")?;
    expect_arg_const(
        &g,
        bg[2],
        "candidate_budget_ok(contract)",
        "candidateContract",
    )?;
    expect_arg_const(&g, bg[3], "candidate_budget_ok(cost)", "candidateCostBound")?;
    let bg_min = lean_canon_nat(&g, bg[4]).map_err(ComparatorError::InvalidInput)?;
    let bg_max = lean_canon_nat(&g, bg[5]).map_err(ComparatorError::InvalidInput)?;
    if bg_min != min_n || bg_max != max_n {
        return Err(ComparatorError::InvalidInput(format!(
            "exported Wasm shared_regions Challenge 'candidate_budget_ok' size range ({bg_min}..={bg_max}) != expected ({min_n}..={max_n})"
        )));
    }

    let nv = expect_spine(
        &g,
        decl_ty(&g, "spec_non_vacuous")?,
        "spec_non_vacuous",
        "WrelaCore.Core.Canonical.NonVacuous",
        2,
    )?;
    expect_arg_const(&g, nv[0], "spec_non_vacuous(beh)", "canonicalBehavior")?;
    if !lean_canon_is_empty_list(&g, nv[1]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported Wasm shared_regions Challenge 'spec_non_vacuous' must use empty childMap for standalone canonical admission".into(),
        ));
    }
    Ok((
        contract.pages as u32,
        contract.min_workers as u32,
        contract.max_workers as u32,
    ))
}

pub(crate) fn verify_adapter_challenge_export(
    ch_export: &[u8],
    raw_bytes: &[u8],
    artifact_sha256: &[u8; 32],
) -> Result<(), ComparatorError> {
    let g = parse_export_ndjson_graph(ch_export, false)?;
    expect_arg_const(
        &g,
        decl_ty(&g, "adapterProfile")?,
        "adapterProfile(type)",
        "WrelaTargets.Isa.WasmTarget.WasmFrameAdapterProfile",
    )?;
    let (is_adapter_prof, layout_name, pinned_dig) =
        lean_wasm_adapter_profile(&g, decl_val(&g, "adapterProfile")?)
            .map_err(ComparatorError::InvalidInput)?;
    if !is_adapter_prof {
        return Err(ComparatorError::InvalidInput(
            "adapter Challenge 'adapterProfile' must use WasmExecProfile.wasm_frame_adapter".into(),
        ));
    }
    if layout_name != "standardPrivateLayout" {
        return Err(ComparatorError::InvalidInput(format!(
            "adapter Challenge 'adapterProfile' must use standardPrivateLayout, got '{layout_name}'"
        )));
    }
    if pinned_dig.as_slice() != artifact_sha256.as_slice() {
        return Err(ComparatorError::InvalidInput(
            "adapter Challenge 'adapterProfile.pinnedAdapterDigest' does not match --bin SHA-256"
                .into(),
        ));
    }

    expect_arg_const(
        &g,
        decl_ty(&g, "adapterLaunchPolicy")?,
        "adapterLaunchPolicy(type)",
        "WrelaTargets.Isa.WasmTarget.WasmHostLaunchPolicy",
    )?;
    let pol_dig = lean_wasm_launch_policy_digest(&g, decl_val(&g, "adapterLaunchPolicy")?)
        .map_err(ComparatorError::InvalidInput)?;
    if pol_dig.as_slice() != artifact_sha256.as_slice() {
        return Err(ComparatorError::InvalidInput(
            "adapter Challenge 'adapterLaunchPolicy' digest does not match --bin SHA-256".into(),
        ));
    }

    let be = expect_spine(
        &g,
        decl_ty(&g, "adapter_bytes_exact")?,
        "adapter_bytes_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, be[1], "adapter_bytes_exact(lhs)", "adapterBytes")?;
    let decoded_bytes = lean_canon_bytes(&g, be[2]).map_err(ComparatorError::InvalidInput)?;
    if decoded_bytes.as_slice() != raw_bytes {
        return Err(ComparatorError::InvalidInput(
            "adapter Challenge 'adapter_bytes_exact' bytes do not match --bin".into(),
        ));
    }

    let de = expect_spine(
        &g,
        decl_ty(&g, "adapter_digest_exact")?,
        "adapter_digest_exact",
        "Eq",
        3,
    )?;
    expect_arg_const(&g, de[1], "adapter_digest_exact(lhs)", "adapterDigest")?;
    let decoded_dig = lean_canon_bytes(&g, de[2]).map_err(ComparatorError::InvalidInput)?;
    if decoded_dig.as_slice() != artifact_sha256.as_slice() {
        return Err(ComparatorError::InvalidInput(
            "adapter Challenge 'adapter_digest_exact' does not match --bin SHA-256".into(),
        ));
    }

    let vo = expect_spine(
        &g,
        decl_ty(&g, "adapter_validate_ok")?,
        "adapter_validate_ok",
        "Eq",
        3,
    )?;
    let is_ok_args = expect_spine(&g, vo[1], "adapter_validate_ok(lhs)", "Except.isOk", 3)?;
    let vfa_args = expect_spine(
        &g,
        is_ok_args[2],
        "adapter_validate_ok(validateFixedAdapter)",
        "WrelaTargets.Isa.WasmTarget.validateFixedAdapter",
        3,
    )?;
    expect_arg_const(
        &g,
        vfa_args[0],
        "validateFixedAdapter(prof)",
        "adapterProfile",
    )?;
    expect_arg_const(
        &g,
        vfa_args[1],
        "validateFixedAdapter(bytes)",
        "adapterBytes",
    )?;
    let opt_dig = expect_spine(
        &g,
        vfa_args[2],
        "validateFixedAdapter(digest)",
        "Option.some",
        2,
    )?;
    expect_arg_const(
        &g,
        opt_dig[1],
        "validateFixedAdapter(some digest)",
        "adapterDigest",
    )?;
    expect_arg_const(&g, vo[2], "adapter_validate_ok(rhs)", "Bool.true")?;

    let lp = expect_spine(
        &g,
        decl_ty(&g, "adapter_launch_policy_valid")?,
        "adapter_launch_policy_valid",
        "WrelaTargets.Isa.WasmTarget.WasmHostLaunchPolicy.Valid",
        1,
    )?;
    expect_arg_const(
        &g,
        lp[0],
        "adapter_launch_policy_valid(policy)",
        "adapterLaunchPolicy",
    )?;
    Ok(())
}
pub(crate) fn verify_refute_challenge_export(
    ch_export: &[u8],
    beh: &CanonBehavior,
) -> Result<(), ComparatorError> {
    let g = parse_export_ndjson_graph(ch_export, false)?;
    expect_arg_const(
        &g,
        decl_ty(&g, "canonicalBehavior")?,
        "canonicalBehavior(type)",
        "WrelaCore.Core.Canonical.CanonBehavior",
    )?;
    let decoded_beh = lean_canon_behavior(&g, decl_val(&g, "canonicalBehavior")?)
        .map_err(ComparatorError::InvalidInput)?;
    if &decoded_beh != beh {
        return Err(ComparatorError::InvalidInput(
            "exported refute Challenge 'canonicalBehavior' does not match verified behavior TLV"
                .into(),
        ));
    }
    let sp = expect_spine(
        &g,
        decl_ty(&g, "spec_impossible")?,
        "spec_impossible",
        "WrelaCore.Core.Canonical.SpecImpossibleRv64",
        3,
    )?;
    expect_arg_const(
        &g,
        sp[0],
        "spec_impossible(frame)",
        "WrelaCore.Constitution.standardFrame",
    )?;
    expect_arg_const(&g, sp[1], "spec_impossible(beh)", "canonicalBehavior")?;
    if !lean_canon_is_empty_list(&g, sp[2]).map_err(ComparatorError::InvalidInput)? {
        return Err(ComparatorError::InvalidInput(
            "exported refute Challenge 'spec_impossible' must use empty childMap for standalone canonical refutation"
                .into(),
        ));
    }
    Ok(())
}
pub fn export_references_any_const_from_roots(
    export_ndjson: &[u8],
    root_decl_names: &[&str],
    lib_consts: &[String],
) -> bool {
    if lib_consts.is_empty() || root_decl_names.is_empty() {
        return false;
    }
    let Ok(g) = parse_export_ndjson_graph(export_ndjson, false) else {
        return false;
    };
    let targets: BTreeSet<Vec<String>> = lib_consts
        .iter()
        .map(|c| parse_const_segs(c))
        .filter(|s| !s.is_empty())
        .collect();
    let root_sets: BTreeSet<Vec<String>> = root_decl_names
        .iter()
        .map(|r| parse_const_segs(r))
        .filter(|s| !s.is_empty())
        .collect();
    if targets.is_empty() {
        return false;
    }
    let (mut vd, mut ve, mut dq, mut eq) = (
        BTreeSet::new(),
        BTreeSet::new(),
        VecDeque::new(),
        VecDeque::new(),
    );
    for &id in g.decls.keys() {
        if g.names.get(&id).is_some_and(|s| root_sets.contains(s)) && vd.insert(id) {
            dq.push_back(id);
        }
    }
    loop {
        if let Some(did) = dq.pop_front() {
            if g.names.get(&did).is_some_and(|s| targets.contains(s)) {
                return true;
            }
            if let Some(n) = g.decls.get(&did) {
                for &eid in &n.exprs {
                    if ve.insert(eid) {
                        eq.push_back(eid);
                    }
                }
                for &cid in &n.direct_consts {
                    if vd.insert(cid) {
                        dq.push_back(cid);
                    }
                }
            }
        } else if let Some(eid) = eq.pop_front() {
            if let Some(n) = g.exprs.get(&eid) {
                for &cid in &n.const_names {
                    if g.names.get(&cid).is_some_and(|s| targets.contains(s)) {
                        return true;
                    } else if vd.insert(cid) {
                        dq.push_back(cid);
                    }
                }
                for &c in &n.child_exprs {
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
pub fn verify_export_axioms_permitted(export_ndjson: &[u8]) -> Result<(), ComparatorError> {
    let parsed = parse_export_ndjson_graph(export_ndjson, true)?;
    let allowed: BTreeSet<Vec<String>> = PERMITTED_AXIOMS
        .iter()
        .map(|&a| parse_const_segs(a))
        .collect();
    for id in parsed.axiom_ids {
        let segs = parsed.names.get(&id).cloned().unwrap_or_default();
        if !allowed.contains(&segs) {
            return Err(ComparatorError::InvalidInput(format!(
                "exported module contains forbidden axiom '{}'",
                segs.join(".")
            )));
        }
    }
    Ok(())
}

/// Extracts all `WrelaTargets.*` module names referenced anywhere in an exported Lean kernel
/// NDJSON graph by matching name prefixes against `lean/targets/WrelaTargets/**/*.lean`.
pub fn extract_referenced_target_modules(
    repo_root: &Path,
    export_ndjson: &[u8],
) -> Result<Vec<String>, ComparatorError> {
    let parsed = parse_export_ndjson_graph(export_ndjson, false)?;
    let mut found = BTreeSet::new();
    for segs in parsed.names.values() {
        if segs.first().map(String::as_str) != Some("WrelaTargets") || segs.len() < 2 {
            continue;
        }
        for len in (2..=segs.len()).rev() {
            let candidate = segs[..len].join(".");
            if let Ok(rel) = wrela_admit::kernel_id::validate_target_module_name(&candidate)
                && repo_root.join(&rel).is_file()
            {
                found.insert(candidate);
                break;
            }
        }
    }
    Ok(found.into_iter().collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_admit::canon_roundtrip::{
        CANON_CHECKER_VERSION, CanonBehavior, CanonBinOp, CanonDeploy, CanonExpr, CanonMemoryMode,
        CanonParam, CanonPure, CanonStepBudget, CanonTiePolicy, CanonType,
    };
    use wrela_admit::cas::{AxisBound, CostBound};

    struct NdjsonBuilder {
        lines: Vec<String>,
        names: BTreeMap<Vec<String>, u64>,
        next_name: u64,
        next_expr: u64,
    }

    impl NdjsonBuilder {
        fn new() -> Self {
            Self {
                lines: Vec::new(),
                names: BTreeMap::new(),
                next_name: 1,
                next_expr: 1,
            }
        }

        fn name(&mut self, full: &str) -> u64 {
            let segs: Vec<String> = full.split('.').map(str::to_string).collect();
            let mut cur = Vec::new();
            let mut pre = 0u64;
            for seg in segs {
                cur.push(seg.clone());
                if let Some(&id) = self.names.get(&cur) {
                    pre = id;
                } else {
                    let id = self.next_name;
                    self.next_name += 1;
                    let esc = seg.replace('\\', "\\\\").replace('"', "\\\"");
                    self.lines.push(format!(
                        "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":\"{esc}\"}}}}"
                    ));
                    self.names.insert(cur.clone(), id);
                    pre = id;
                }
            }
            pre
        }

        fn c(&mut self, full: &str) -> u64 {
            let nid = self.name(full);
            let eid = self.next_expr;
            self.next_expr += 1;
            self.lines
                .push(format!("{{\"ie\":{eid},\"const\":{{\"name\":{nid}}}}}"));
            eid
        }

        fn app(&mut self, f: u64, a: u64) -> u64 {
            let eid = self.next_expr;
            self.next_expr += 1;
            self.lines.push(format!(
                "{{\"ie\":{eid},\"app\":{{\"fn\":{f},\"arg\":{a}}}}}"
            ));
            eid
        }

        fn apps(&mut self, head: &str, args: &[u64]) -> u64 {
            let mut cur = self.c(head);
            for &a in args {
                cur = self.app(cur, a);
            }
            cur
        }

        fn nat(&mut self, n: u64) -> u64 {
            let eid = self.next_expr;
            self.next_expr += 1;
            self.lines
                .push(format!("{{\"ie\":{eid},\"natVal\":\"{n}\"}}"));
            eid
        }

        fn str_lit(&mut self, s: &str) -> u64 {
            let eid = self.next_expr;
            self.next_expr += 1;
            let esc = s.replace('\\', "\\\\").replace('"', "\\\"");
            self.lines
                .push(format!("{{\"ie\":{eid},\"strVal\":\"{esc}\"}}"));
            eid
        }

        fn list(&mut self, elem_ty: u64, items: &[u64]) -> u64 {
            let mut cur = self.apps("List.nil", &[elem_ty]);
            for &it in items.iter().rev() {
                cur = self.apps("List.cons", &[elem_ty, it, cur]);
            }
            cur
        }

        fn def_decl(&mut self, name: &str, ty: u64, val: u64) {
            let nid = self.name(name);
            self.lines.push(format!(
                "{{\"def\":{{\"name\":{nid},\"type\":{ty},\"value\":{val}}}}}"
            ));
        }

        fn thm_decl(&mut self, name: &str, ty: u64, val: u64) {
            let nid = self.name(name);
            self.lines.push(format!(
                "{{\"thm\":{{\"name\":{nid},\"type\":{ty},\"value\":{val}}}}}"
            ));
        }

        fn build_bytes(self) -> Vec<u8> {
            self.lines.join("\n").into_bytes()
        }
    }

    fn build_synthetic_challenge_ndjson(
        target: &str,
        frame_const: &str,
        max_mem_bytes: u64,
        words: &[u32],
        cost: &CostBound,
    ) -> (Vec<u8>, CanonBehavior, CanonDeploy) {
        let beh = CanonBehavior::Pure(CanonPure {
            name: "id_u64".into(),
            params: vec![CanonParam {
                name: "x".into(),
                ty: CanonType::U64,
            }],
            ret_ty: CanonType::U64,
            dom: CanonExpr::BoolLit(true),
            accept: CanonExpr::BoolLit(true),
            ensure: CanonExpr::BinOp {
                op: CanonBinOp::Eq,
                lhs: Box::new(CanonExpr::Var("result".into())),
                rhs: Box::new(CanonExpr::Var("x".into())),
            },
            tie: CanonTiePolicy::Any,
        });
        let dep = CanonDeploy {
            checker_version: CANON_CHECKER_VERSION,
            target: target.into(),
            step_budget: CanonStepBudget {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 100,
            },
            max_effects: 0,
            max_mem_bytes,
            memory_mode: CanonMemoryMode::Private,
            extra_constraints: Vec::new(),
        };

        let mut b = NdjsonBuilder::new();
        let dummy = b.c("Unit.unit");

        // canonicalBehavior
        let beh_ty = b.c("WrelaCore.Core.Canonical.CanonBehavior");
        let p_ty = b.c("WrelaCore.Core.Canonical.CanonParam");
        let x_s = b.str_lit("x");
        let u64_t = b.c("WrelaCore.Core.Canonical.CanonType.u64");
        let param_x = b.apps("WrelaCore.Core.Canonical.CanonParam.mk", &[x_s, u64_t]);
        let params = b.list(p_ty, &[param_x]);
        let b_true = b.c("Bool.true");
        let lit_true = b.apps("WrelaCore.Core.Canonical.CanonExpr.boolLit", &[b_true]);
        let res_s = b.str_lit("result");
        let var_res = b.apps("WrelaCore.Core.Canonical.CanonExpr.var", &[res_s]);
        let var_x = b.apps("WrelaCore.Core.Canonical.CanonExpr.var", &[x_s]);
        let op_eq = b.c("WrelaCore.Core.Canonical.CanonBinOp.eq");
        let ensure_e = b.apps(
            "WrelaCore.Core.Canonical.CanonExpr.binOp",
            &[op_eq, var_res, var_x],
        );
        let tie_any = b.c("WrelaCore.Core.Canonical.CanonTiePolicy.any");
        let id_s = b.str_lit("id_u64");
        let pure_mk = b.apps(
            "WrelaCore.Core.Canonical.CanonPure.mk",
            &[id_s, params, u64_t, lit_true, lit_true, ensure_e, tie_any],
        );
        let beh_val = b.apps("WrelaCore.Core.Canonical.CanonBehavior.pure", &[pure_mk]);
        b.def_decl("canonicalBehavior", beh_ty, beh_val);

        // canonicalDeploy
        let dep_ty = b.c("WrelaCore.Core.Canonical.CanonDeploy");
        let n0 = b.nat(0);
        let n1 = b.nat(1);
        let n100 = b.nat(100);
        let sb_val = b.apps(
            "WrelaCore.Core.Canonical.CanonStepBudget.mk",
            &[n0, n1, n0, n0, n100],
        );
        let tgt_s = b.str_lit(target);
        let mem_n = b.nat(max_mem_bytes);
        let mem_mode = b.c("WrelaCore.Core.Canonical.CanonMemoryMode.privateMem");
        let kv_ty = b.c("Prod");
        let empty_extra = b.list(kv_ty, &[]);
        let dep_val = b.apps(
            "WrelaCore.Core.Canonical.CanonDeploy.mk",
            &[n1, tgt_s, sb_val, n0, mem_n, mem_mode, empty_extra],
        );
        b.def_decl("canonicalDeploy", dep_ty, dep_val);

        // candidate_words_exact
        let n32 = b.nat(32);
        let bv32_ty = b.apps("BitVec", &[n32]);
        let word_exprs: Vec<u64> = words
            .iter()
            .map(|&w| {
                let wn = b.nat(w as u64);
                b.apps("BitVec.ofNat", &[n32, wn])
            })
            .collect();
        let words_list = b.list(bv32_ty, &word_exprs);
        let words_ty = b.apps("List", &[bv32_ty]);
        let cand_words_c = b.c("candidateWords");
        b.def_decl("candidateWords", words_ty, words_list);
        let words_eq_ty = b.apps("Eq", &[words_ty, cand_words_c, words_list]);
        b.thm_decl("candidate_words_exact", words_eq_ty, dummy);

        // candidate_cost_exact
        let mk_axis = |b: &mut NdjsonBuilder, a: AxisBound| -> u64 {
            let ln = b.nat(a.lin_num);
            let ld = b.nat(a.lin_den);
            let lm = b.nat(a.log_mul);
            let qm = b.nat(a.quad_mul);
            let cv = b.nat(a.const_val);
            b.apps("WrelaCore.Constitution.AxisBound.mk", &[ln, ld, lm, qm, cv])
        };
        let a_alu = mk_axis(&mut b, cost.alu);
        let a_mem = mk_axis(&mut b, cost.mem);
        let a_br = mk_axis(&mut b, cost.branch);
        let a_md = mk_axis(&mut b, cost.mul_div);
        let cost_val = b.apps(
            "WrelaCore.Constitution.CostBound.mk",
            &[a_alu, a_mem, a_br, a_md],
        );
        let cost_ty = b.c("WrelaCore.Constitution.CostBound");
        let cand_cost_c = b.c("candidateCostBound");
        b.def_decl("candidateCostBound", cost_ty, cost_val);
        let cost_eq_ty = b.apps("Eq", &[cost_ty, cand_cost_c, cost_val]);
        b.thm_decl("candidate_cost_exact", cost_eq_ty, dummy);

        // candidate_total_correct
        let frame_c = b.c(frame_const);
        let beh_c = b.c("canonicalBehavior");
        let dep_c = b.c("canonicalDeploy");
        let empty_child = b.list(kv_ty, &[]);
        let tc_ty = b.apps(
            "WrelaCore.Core.Canonical.TotalCorrectRv64",
            &[frame_c, beh_c, cand_words_c, cand_cost_c, empty_child],
        );
        b.thm_decl("candidate_total_correct", tc_ty, dummy);

        // candidate_budget_ok
        let bg_ty = b.apps(
            "WrelaCore.Core.Canonical.WithinBudgetRv64",
            &[beh_c, dep_c, cand_words_c, cand_cost_c, n1, n1, empty_child],
        );
        b.thm_decl("candidate_budget_ok", bg_ty, dummy);

        // spec_non_vacuous
        let nv_ty = b.apps("WrelaCore.Core.Canonical.NonVacuous", &[beh_c, empty_child]);
        b.thm_decl("spec_non_vacuous", nv_ty, dummy);

        (b.build_bytes(), beh, dep)
    }

    #[test]
    fn verify_challenge_export_accepts_matching_frames_and_rejects_cross_frame_spoofing() {
        let words = [0x0000_8067u32];
        let cost = CostBound {
            alu: AxisBound {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 10,
            },
            mem: AxisBound {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 0,
            },
            branch: AxisBound {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 1,
            },
            mul_div: AxisBound {
                lin_num: 0,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 0,
            },
        };

        // Positive controls: exact target <-> frame matches pass every check.
        for (target, frame, mem) in [
            ("rv64im", "WrelaCore.Constitution.standardFrame", 65_536u64),
            (
                "rv64im_standard_16m",
                "WrelaCore.TargetMachine.rv64Standard16mFrame",
                16_777_216u64,
            ),
            (
                "rv64im_bulk_64m",
                "WrelaCore.TargetMachine.rv64Bulk64mFrame",
                67_108_864u64,
            ),
        ] {
            let (ndjson, beh, dep) =
                build_synthetic_challenge_ndjson(target, frame, mem, &words, &cost);
            verify_challenge_export(&ndjson, &beh, &dep, &words, &cost, 1, 1, None)
                .unwrap_or_else(|e| panic!("expected matching ({target}, {frame}) to pass: {e}"));
        }

        // Cross-frame spoofing: MUST fail closed!
        for (target, spoofed_frame, expected_frame, mem) in [
            (
                "rv64im_standard_16m",
                "WrelaCore.TargetMachine.rv64Bulk64mFrame",
                "WrelaCore.TargetMachine.rv64Standard16mFrame",
                16_777_216u64,
            ),
            (
                "rv64im_bulk_64m",
                "WrelaCore.TargetMachine.rv64Standard16mFrame",
                "WrelaCore.TargetMachine.rv64Bulk64mFrame",
                67_108_864u64,
            ),
            (
                "rv64im_standard_16m",
                "WrelaCore.Constitution.standardFrame",
                "WrelaCore.TargetMachine.rv64Standard16mFrame",
                16_777_216u64,
            ),
            (
                "rv64im",
                "WrelaCore.TargetMachine.rv64Standard16mFrame",
                "WrelaCore.Constitution.standardFrame",
                65_536u64,
            ),
        ] {
            let (ndjson, beh, dep) =
                build_synthetic_challenge_ndjson(target, spoofed_frame, mem, &words, &cost);
            let err = verify_challenge_export(&ndjson, &beh, &dep, &words, &cost, 1, 1, None)
                .expect_err(&format!(
                    "cross-frame spoof ({target} with {spoofed_frame}) MUST be rejected"
                ));
            let msg = err.to_string();
            assert!(
                msg.contains("candidate_total_correct(frame)") && msg.contains(expected_frame),
                "unexpected cross-frame error for ({target}, {spoofed_frame}): {msg}"
            );
        }
    }
}
