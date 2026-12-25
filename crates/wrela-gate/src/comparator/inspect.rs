//! Untrusted stdlib validation: reserved module name checks, guillemet-aware Trojan
//! source scanning, sandboxed `.olean` `Environment` inspection, and NDJSON export
//! axiom & semantic constant verification.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::Path;

use wrela_spec::PERMITTED_AXIOMS;

use crate::json::{JsonValue, parse_json};

use super::{
    ComparatorError, TempWorkspace, TrustedLeanEnv, combine_process_output, run_in_bwrap_sandbox,
};

/// Reserved Lean top-level module names that untrusted stdlib modules may NEVER shadow.
pub const RESERVED_STDLIB_MODULES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Wrela",
    "Challenge",
    "Solution",
    "Core",
    "Lake",
];

/// Validates that an untrusted distilled stdlib module name is a clean single-segment ASCII
/// Lean identifier and does NOT collide (exact or top-level segment) with any reserved module.
pub fn validate_stdlib_module_name(name: &str) -> Result<(), ComparatorError> {
    if name.is_empty() {
        return Err(ComparatorError::InvalidInput(
            "stdlib module name must be non-empty".to_string(),
        ));
    }
    let top = name.split('.').next().unwrap_or("");
    if RESERVED_STDLIB_MODULES.contains(&top) || RESERVED_STDLIB_MODULES.contains(&name) {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module name '{name}' collides with reserved module '{top}'"
        )));
    }
    let mut chars = name.chars();
    let first = chars.next().unwrap();
    if !first.is_ascii_alphabetic() {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module name '{name}' must start with an ASCII letter"
        )));
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module name '{name}' must be a valid single-segment ASCII Lean identifier"
        )));
    }
    Ok(())
}

/// If `s` starts with a Lean 4 French guillemet identifier (`«...»`), returns its exact byte length.
fn match_lean_guillemet_ident_for_tcb(s: &str) -> Option<usize> {
    if !s.starts_with('«') {
        return None;
    }
    let open_len = '«'.len_utf8();
    match s[open_len..].find('»') {
        Some(rel) => Some(open_len + rel + '»'.len_utf8()),
        None => Some(s.len()),
    }
}

/// Strips Lean comments (`--`, nested `/- -/`), string literals (`"..."`), raw string literals
/// (`r#*"..."#*`), and char literals (`'a'`) from untrusted stdlib source while preserving
/// French guillemet identifiers (`«...»`) verbatim for defense-in-depth keyword/attribute
/// scanning inside the TCB (`comparator.rs`).
fn strip_lean_comments_and_strings_for_tcb(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut prev_ident = false;

    while i < len {
        if block_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
                if block_depth == 0 {
                    out.push(' ');
                    prev_ident = false;
                }
            } else {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
            }
            continue;
        }

        // Line comment
        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push('\n');
            prev_ident = false;
            continue;
        }

        // Nested block comment
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }

        // French guillemet identifier `«...»`: quotes and comment markers inside do NOT start strings/comments.
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&src[i..]) {
            out.push_str(&src[i..i + glen]);
            prev_ident = true;
            i += glen;
            continue;
        }

        // Raw string literal r#*"..."#*
        if !prev_ident && bytes[i] == b'r' {
            let mut hashes = 0usize;
            while i + 1 + hashes < len && bytes[i + 1 + hashes] == b'#' {
                hashes += 1;
            }
            if i + 1 + hashes < len && bytes[i + 1 + hashes] == b'"' {
                i += 1 + hashes + 1;
                while i < len {
                    if bytes[i] == b'"'
                        && i + 1 + hashes <= len
                        && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
                    {
                        i += 1 + hashes;
                        break;
                    }
                    i += 1;
                }
                out.push_str(" \"\" ");
                prev_ident = false;
                continue;
            }
        }

        // Standard string literal
        if bytes[i] == b'"' {
            i += 1;
            let mut esc = false;
            while i < len {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if esc {
                    esc = false;
                } else if ch == '\\' {
                    esc = true;
                } else if ch == '"' {
                    break;
                }
            }
            out.push_str(" \"\" ");
            prev_ident = false;
            continue;
        }

        // Character literal (only when not trailing an identifier like `x'`)
        if bytes[i] == b'\'' && !prev_ident && i + 2 < len {
            if bytes[i + 1] == b'\\' && i + 3 < len {
                let next_ch = src[i + 2..].chars().next().unwrap_or(' ');
                if next_ch == 'x'
                    && i + 5 < len
                    && bytes[i + 3..i + 5].iter().all(u8::is_ascii_hexdigit)
                    && bytes[i + 5] == b'\''
                {
                    out.push_str(" '' ");
                    i += 6;
                    prev_ident = false;
                    continue;
                }
                if next_ch == 'u'
                    && i + 7 < len
                    && bytes[i + 3..i + 7].iter().all(u8::is_ascii_hexdigit)
                    && bytes[i + 7] == b'\''
                {
                    out.push_str(" '' ");
                    i += 8;
                    prev_ident = false;
                    continue;
                }
                let end_idx = i + 2 + next_ch.len_utf8();
                if bytes.get(end_idx) == Some(&b'\'') {
                    out.push_str(" '' ");
                    i = end_idx + 1;
                    prev_ident = false;
                    continue;
                }
            } else if bytes[i + 1] != b'\'' && bytes[i + 1] != b'\n' && bytes[i + 1] != b'\r' {
                let ch = src[i + 1..].chars().next().unwrap();
                let end_idx = i + 1 + ch.len_utf8();
                if bytes.get(end_idx) == Some(&b'\'') {
                    out.push_str(" '' ");
                    i = end_idx + 1;
                    prev_ident = false;
                    continue;
                }
            }
        }

        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        prev_ident = ch.is_alphanumeric() || ch == '_' || ch == '\'';
        i += ch.len_utf8();
    }
    out
}

/// Defense-in-depth source check rejecting untrusted stdlib modules that attempt to register
/// macros, custom syntax/elaborators, initializers, or compiler FFI/override attributes.
pub fn check_stdlib_source_forbidden_constructs(
    lib_name: &str,
    lib_src: &str,
) -> Result<(), ComparatorError> {
    const FORBIDDEN_KEYWORDS: &[&str] = &[
        "macro",
        "macro_rules",
        "syntax",
        "declare_syntax_cat",
        "elab",
        "elab_rules",
        "initialize",
        "builtin_initialize",
    ];
    const FORBIDDEN_ATTRS: &[&str] = &[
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

    let stripped = strip_lean_comments_and_strings_for_tcb(lib_src);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Skip French guillemet identifiers `«...»` as atomic identifier tokens.
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&stripped[i..]) {
            i += glen;
            continue;
        }

        // Inspect `@[...]` attribute blocks for forbidden compiler/meta attributes.
        if bytes[i] == b'@' && bytes.get(i + 1) == Some(&b'[') {
            i += 2;
            let start = i;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'[' {
                    depth += 1;
                } else if bytes[i] == b']' {
                    depth -= 1;
                }
                i += 1;
            }
            let block = &stripped[start..i.saturating_sub(1)];
            for word in block.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                if FORBIDDEN_ATTRS.contains(&word) {
                    return Err(ComparatorError::InvalidInput(format!(
                        "stdlib module '{lib_name}' uses forbidden attribute '@[{word}]'"
                    )));
                }
            }
            continue;
        }

        let ch = stripped[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < len {
                let c2 = stripped[i..].chars().next().unwrap();
                if c2.is_ascii_alphanumeric() || c2 == '_' || c2 == '\'' {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let ident = &stripped[start..i];
            if FORBIDDEN_KEYWORDS.contains(&ident) {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden metaprogramming/initializer construct '{ident}'"
                )));
            }
            if ident == "attribute" {
                let rest = stripped[i..].trim_start();
                if let Some(after_lbrack) = rest.strip_prefix('[')
                    && let Some(end_rbrack) = after_lbrack.find(']')
                {
                    let block = &after_lbrack[..end_rbrack];
                    for word in block.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                        if FORBIDDEN_ATTRS.contains(&word) {
                            return Err(ComparatorError::InvalidInput(format!(
                                "stdlib module '{lib_name}' uses forbidden attribute 'attribute [{word}]'"
                            )));
                        }
                    }
                }
            }
            continue;
        }

        i += ch.len_utf8();
    }

    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InspectedStdlibModule {
    pub const_names: Vec<String>,
    pub imports: Vec<String>,
}

/// Inspects a compiled stdlib `.olean` inside the read-only `bwrap` sandbox using Lean's own
/// `Environment` (`env.header.moduleData[idx]!.constNames`, `mdata.imports`, and module
/// extension tables).
///
/// Immediately rejects:
/// - any custom `axiom`, `opaque`, `quot`, `partial`, or `unsafe` declarations,
/// - any `@[implemented_by]`, `@[extern]`, or `@[csimp]` entries,
/// - any `macro`, `macro_rules`, `syntax`, `elab`, or `initialize` extension entries,
/// - any constant whose type references `Lean.Syntax`, `Lean.Macro`, `Lean.Elab`, `Lean.Meta`, `IO`, or `EIO`,
/// - empty libraries declaring neither safe theorems nor safe definitions.
pub fn inspect_stdlib_module_sandboxed(
    env: &TrustedLeanEnv,
    lib_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    lib_name: &str,
) -> Result<InspectedStdlibModule, ComparatorError> {
    let inspect_ws = TempWorkspace::create("stdlib_inspect")?;
    let script_path = inspect_ws.path().join("Inspect.lean");
    let script = concat!(
        "import Lean\n",
        "open Lean\n",
        "private def hasForbiddenTypeRef (e : Expr) : Option Name :=\n",
        "  e.getUsedConstants.find? fun c =>\n",
        "    match c.components with\n",
        "    | `IO :: _ => true\n",
        "    | `EIO :: _ => true\n",
        "    | `Lean :: `Syntax :: _ => true\n",
        "    | `Lean :: `Macro :: _ => true\n",
        "    | `Lean :: `Elab :: _ => true\n",
        "    | `Lean :: `Meta :: _ => true\n",
        "    | _ => false\n",
        "def main (args : List String) : IO Unit := do\n",
        "  let modStr := args.head!\n",
        "  initSearchPath (← findSysroot)\n",
        "  let modName := Syntax.decodeNameLit (\"`\" ++ modStr) |>.get!\n",
        "  let env ← importModules #[{ module := modName }] {}\n",
        "  let some idx := env.getModuleIdx? modName\n",
        "    | throw (IO.userError s!\"module not found: {modStr}\")\n",
        "  if (Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:csimp\"\n",
        "  if (Lean.Parser.parserExtension.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:syntax_parser\"\n",
        "  if (Lean.Elab.macroAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:macro\"\n",
        "  if (Lean.Elab.Command.commandElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:command_elab\"\n",
        "  if (Lean.Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:term_elab\"\n",
        "  if (Lean.Elab.Tactic.tacticElabAttribute.ext.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:tactic_elab\"\n",
        "  if (Lean.regularInitAttr.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:initialize\"\n",
        "  if (Lean.builtinInitAttr.ext.getModuleEntries env idx).size > 0 then\n",
        "    IO.println \"WRELA_EXT_FORBIDDEN:builtin_initialize\"\n",
        "  let mdata := env.header.moduleData[idx]!\n",
        "  for imp in mdata.imports do\n",
        "    let obj := Json.mkObj [(\"module\", Json.str imp.module.toString)]\n",
        "    IO.println s!\"WRELA_IMPORT_JSON:{obj.compress}\"\n",
        "  for n in mdata.constNames do\n",
        "    if let some ci := env.constants.find? n then\n",
        "      if (Lean.Compiler.getImplementedBy? env n).isSome then\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str \"implemented_by\"), (\"name\", Json.str n.toString)]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
        "      else if Lean.isExtern env n then\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str \"extern\"), (\"name\", Json.str n.toString)]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
        "      else if let some badRef := hasForbiddenTypeRef ci.type then\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str \"forbidden_meta_type\"), (\"name\", Json.str s!\"{n} (references {badRef})\")]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
        "      else\n",
        "        let kind := match ci with\n",
        "          | .axiomInfo _ => \"axiom\"\n",
        "          | .opaqueInfo _ => \"opaque\"\n",
        "          | .quotInfo _ => \"quot\"\n",
        "          | .thmInfo _ => \"thm\"\n",
        "          | .defnInfo v => if v.safety == DefinitionSafety.safe then \"def\" else \"unsafe_def\"\n",
        "          | .inductInfo v => if v.isUnsafe then \"unsafe_induct\" else \"induct\"\n",
        "          | .ctorInfo v => if v.isUnsafe then \"unsafe_ctor\" else \"ctor\"\n",
        "          | .recInfo v => if v.isUnsafe then \"unsafe_rec\" else \"rec\"\n",
        "        let obj := Json.mkObj [(\"kind\", Json.str kind), (\"name\", Json.str n.toString)]\n",
        "        IO.println s!\"WRELA_CONST_JSON:{obj.compress}\"\n",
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
    let readable = env.sandbox_readable_paths(&extra_ro);
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, lib_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox(lib_ws, false, &readable, &args, &env_refs)?;
    if !output.status.success() {
        return Err(ComparatorError::LeanBuildFailed {
            stage: format!("inspect stdlib {lib_name} (sandboxed)"),
            stderr: combine_process_output(&output),
        });
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut all_consts = Vec::new();
    let mut imports = Vec::new();
    let mut has_thm_or_def = false;
    let mut seen = BTreeSet::new();
    let mut seen_imports = BTreeSet::new();

    for line in stdout.lines() {
        if let Some(ext_kind) = line.strip_prefix("WRELA_EXT_FORBIDDEN:") {
            return Err(ComparatorError::InvalidInput(format!(
                "stdlib module '{lib_name}' registers forbidden Lean environment extension '{ext_kind}'"
            )));
        }
        if let Some(imp_payload) = line.strip_prefix("WRELA_IMPORT_JSON:") {
            let obj = parse_json(imp_payload).map_err(|e| {
                ComparatorError::MalformedReport(format!(
                    "invalid inspector import JSON line for stdlib '{lib_name}': {e}"
                ))
            })?;
            let mod_name = obj
                .req_str("module")
                .map_err(ComparatorError::MalformedReport)?
                .to_string();
            if seen_imports.insert(mod_name.clone()) {
                imports.push(mod_name);
            }
            continue;
        }
        let Some(payload) = line.strip_prefix("WRELA_CONST_JSON:") else {
            continue;
        };
        let obj = parse_json(payload).map_err(|e| {
            ComparatorError::MalformedReport(format!(
                "invalid inspector JSON line for stdlib '{lib_name}': {e}"
            ))
        })?;
        let kind = obj
            .req_str("kind")
            .map_err(ComparatorError::MalformedReport)?;
        let name = obj
            .req_str("name")
            .map_err(ComparatorError::MalformedReport)?
            .to_string();

        match kind {
            "axiom" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden custom axiom '{name}'"
                )));
            }
            "opaque" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden opaque/partial constant '{name}'"
                )));
            }
            "quot" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden quotient constant '{name}'"
                )));
            }
            "implemented_by" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden @[implemented_by] override on '{name}'"
                )));
            }
            "extern" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden @[extern] binding on '{name}'"
                )));
            }
            "forbidden_meta_type" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden metaprogramming/IO constant '{name}'"
                )));
            }
            "unsafe_def" | "unsafe_induct" | "unsafe_ctor" | "unsafe_rec" => {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' declares forbidden unsafe/partial constant '{name}' ({kind})"
                )));
            }
            "thm" | "def" => {
                has_thm_or_def = true;
                if seen.insert(name.clone()) {
                    all_consts.push(name);
                }
            }
            "induct" | "ctor" | "rec" => {
                if seen.insert(name.clone()) {
                    all_consts.push(name);
                }
            }
            other => {
                return Err(ComparatorError::MalformedReport(format!(
                    "unexpected constant kind '{other}' in stdlib '{lib_name}'"
                )));
            }
        }
    }

    if !has_thm_or_def {
        return Err(ComparatorError::InvalidInput(format!(
            "stdlib module '{lib_name}' declares zero safe theorems or definitions"
        )));
    }

    Ok(InspectedStdlibModule {
        const_names: all_consts,
        imports,
    })
}

/// Splits a Lean dotted constant name into exact hierarchical segments, stripping French
/// guillemet delimiters (`«...»`) around individual segments while preserving dots inside them.
fn parse_lean_const_name_segments(name: &str) -> Vec<String> {
    let bytes = name.as_bytes();
    let len = bytes.len();
    let mut segs = Vec::new();
    let mut cur = String::new();
    let mut i = 0usize;

    while i < len {
        if name[i..].starts_with('«') {
            let open_len = '«'.len_utf8();
            let rest = &name[i + open_len..];
            if let Some(rel) = rest.find('»') {
                cur.push_str(&rest[..rel]);
                i += open_len + rel + '»'.len_utf8();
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

struct ParsedExportConsts {
    names: BTreeMap<u64, Vec<String>>,
    referenced_or_declared_ids: BTreeSet<u64>,
    axiom_ids: BTreeSet<u64>,
}

fn parse_export_ndjson_consts(
    export_ndjson: &[u8],
    axioms_only: bool,
) -> Result<ParsedExportConsts, ComparatorError> {
    let text = std::str::from_utf8(export_ndjson).map_err(|e| {
        ComparatorError::MalformedReport(format!("NDJSON export is not valid UTF-8: {e}"))
    })?;
    let mut names: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    names.insert(0, Vec::new());
    let mut referenced_or_declared_ids = BTreeSet::new();
    let mut axiom_ids = BTreeSet::new();

    for (line_no, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        // Fast pre-filter: skip pure expression/level lines that cannot contain relevant
        // keys (falling back to full JSON parse whenever any `\u` escape appears).
        let needs_parse = if line.contains("\\u") {
            true
        } else if axioms_only {
            line.contains("\"in\"") || line.contains("\"axiom\"")
        } else {
            line.contains("\"in\"")
                || line.contains("\"const\"")
                || line.contains("\"thm\"")
                || line.contains("\"def\"")
                || line.contains("\"opaque\"")
                || line.contains("\"axiom\"")
                || line.contains("\"inductive\"")
        };
        if !needs_parse {
            continue;
        }
        let val = parse_json(line).map_err(|e| {
            ComparatorError::MalformedReport(format!(
                "malformed NDJSON line {} in leanexport output: {e}",
                line_no + 1
            ))
        })?;

        if let Some(name_id) = val.get("in").and_then(JsonValue::as_u64) {
            if let Some(str_obj) = val.get("str")
                && let (Some(pre), Some(seg)) = (
                    str_obj.get("pre").and_then(JsonValue::as_u64),
                    str_obj.get("str").and_then(JsonValue::as_str),
                )
            {
                let mut segs = names.get(&pre).cloned().unwrap_or_default();
                segs.push(seg.to_string());
                names.insert(name_id, segs);
            } else if let Some(num_obj) = val.get("num")
                && let (Some(pre), Some(num)) = (
                    num_obj.get("pre").and_then(JsonValue::as_u64),
                    num_obj.get("i").and_then(JsonValue::as_u64),
                )
            {
                let mut segs = names.get(&pre).cloned().unwrap_or_default();
                segs.push(num.to_string());
                names.insert(name_id, segs);
            }
            continue;
        }

        // Kernel `Expr.const` reference inside any exported proof term / type.
        if let Some(const_obj) = val.get("const")
            && let Some(name_id) = const_obj.get("name").and_then(JsonValue::as_u64)
        {
            referenced_or_declared_ids.insert(name_id);
        }

        // Exported declarations in the transitive dependency cone.
        for key in ["thm", "def", "opaque"] {
            if let Some(decl_obj) = val.get(key)
                && let Some(name_id) = decl_obj.get("name").and_then(JsonValue::as_u64)
            {
                referenced_or_declared_ids.insert(name_id);
            }
        }
        if let Some(ax_obj) = val.get("axiom")
            && let Some(name_id) = ax_obj.get("name").and_then(JsonValue::as_u64)
        {
            referenced_or_declared_ids.insert(name_id);
            axiom_ids.insert(name_id);
        }
        if let Some(ind_obj) = val.get("inductive") {
            for arr_key in ["types", "ctors", "recs"] {
                if let Some(items) = ind_obj.get(arr_key).and_then(JsonValue::as_array) {
                    for item in items {
                        if let Some(name_id) = item.get("name").and_then(JsonValue::as_u64) {
                            referenced_or_declared_ids.insert(name_id);
                        }
                    }
                }
            }
        }
    }

    Ok(ParsedExportConsts {
        names,
        referenced_or_declared_ids,
        axiom_ids,
    })
}

/// Checks **semantically** whether a cone-filtered `leanexport` NDJSON payload references or
/// depends on at least one constant listed in `lib_consts` (matching exact hierarchical Lean
/// `Name` segments from `Expr.const` / exported declarations — immune to comments, strings,
/// unused `import`/`open`, or binder-name spoofing).
pub fn export_references_any_const(export_ndjson: &[u8], lib_consts: &[String]) -> bool {
    if lib_consts.is_empty() {
        return false;
    }
    let Ok(parsed) = parse_export_ndjson_consts(export_ndjson, false) else {
        return false;
    };
    let target_sets: BTreeSet<Vec<String>> = lib_consts
        .iter()
        .map(|c| parse_lean_const_name_segments(c))
        .filter(|s| !s.is_empty())
        .collect();
    if target_sets.is_empty() {
        return false;
    }
    parsed.referenced_or_declared_ids.iter().any(|id| {
        parsed
            .names
            .get(id)
            .is_some_and(|segs| target_sets.contains(segs))
    })
}

/// Defense-in-depth NDJSON axiom check: verifies that EVERY `"axiom"` record present anywhere
/// in `export_ndjson` (used or unused) is in `PERMITTED_AXIOMS`.
pub fn verify_export_axioms_permitted(export_ndjson: &[u8]) -> Result<(), ComparatorError> {
    let parsed = parse_export_ndjson_consts(export_ndjson, true)?;
    let allowed: BTreeSet<Vec<String>> = PERMITTED_AXIOMS
        .iter()
        .map(|&a| parse_lean_const_name_segments(a))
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
