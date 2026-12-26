//! Untrusted stdlib validation: reserved module name checks, guillemet-aware Trojan
//! source scanning, sandboxed `.olean` `Environment` inspection, and NDJSON export
//! axiom & graph-reachable semantic constant verification.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::path::Path;

use wrela_spec::{CHALLENGE_THEOREM_NAMES, PERMITTED_AXIOMS};

use crate::json::{JsonValue, parse_json};

use super::{
    CHECKER_THEOREM_NAMES, COMPILER_THEOREM_NAMES, ComparatorError, DEFAULT_SANDBOX_TIMEOUT,
    LIFT_THEOREM_NAMES, MAX_CAPTURE_BYTES, REFUTE_THEOREM_NAMES, TempWorkspace, TrustedLeanEnv,
    combine_process_output, run_in_bwrap_sandbox_for_env,
};

/// Reserved Lean top-level module names that untrusted stdlib modules may NEVER shadow.
pub const RESERVED_STDLIB_MODULES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Wrela",
    "WrelaCore",
    "WrelaTargets",
    "WrelaCI",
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
/// scanning inside the TCB.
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

/// Scans an attribute bracket block starting right AFTER `[`, skipping French guillemet
/// identifiers (`«...»`) and handling arbitrarily nested `[...]` brackets so neither
/// `@[foo «]», extern]` nor `attribute [foo [bar], extern]` can terminate scanning early.
/// Returns `(inner_slice, new_pos_after_closing_bracket)`.
fn scan_balanced_attr_block(stripped: &str, start_after_lbrack: usize) -> (&str, usize) {
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = start_after_lbrack;
    let mut depth = 1usize;

    while i < len && depth > 0 {
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&stripped[i..]) {
            i += glen;
            continue;
        }
        if bytes[i] == b'[' {
            depth += 1;
            i += 1;
        } else if bytes[i] == b']' {
            depth -= 1;
            i += 1;
        } else {
            let ch = stripped[i..].chars().next().unwrap();
            i += ch.len_utf8();
        }
    }

    let end = if depth == 0 {
        i.saturating_sub(1)
    } else {
        i
    };
    (&stripped[start_after_lbrack..end], i)
}

fn check_attr_block_forbidden(
    lib_name: &str,
    prefix: &str,
    block: &str,
    forbidden_attrs: &[&str],
) -> Result<(), ComparatorError> {
    let bytes = block.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        // Inspect guillemet-wrapped tokens inside attribute blocks too (e.g. `@[«extern»]`).
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&block[i..]) {
            let open_len = '«'.len_utf8();
            let raw = &block[i..i + glen];
            let inner = raw
                .strip_prefix('«')
                .and_then(|s| s.strip_suffix('»'))
                .unwrap_or(&raw[open_len..]);
            if forbidden_attrs.contains(&inner) {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' uses forbidden attribute '{prefix}[{inner}]'"
                )));
            }
            i += glen;
            continue;
        }
        let ch = block[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < len {
                let c2 = block[i..].chars().next().unwrap();
                if c2.is_ascii_alphanumeric() || c2 == '_' {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let word = &block[start..i];
            if forbidden_attrs.contains(&word) {
                return Err(ComparatorError::InvalidInput(format!(
                    "stdlib module '{lib_name}' uses forbidden attribute '{prefix}[{word}]'"
                )));
            }
        } else {
            i += ch.len_utf8();
        }
    }
    Ok(())
}

/// Defense-in-depth source check rejecting untrusted stdlib modules that attempt to register
/// macros, custom syntax/elaborators, initializers, compile-time IO (`#eval`, `run_cmd`),
/// or compiler FFI/override attributes (including nested-bracket & guillemet-bypass attempts).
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
        "run_cmd",
        "run_elab",
        "run_meta",
    ];
    const FORBIDDEN_HASH_CMDS: &[&str] = &["eval", "reduce", "guard_msgs"];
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

        // Inspect `#eval` / `# eval` compile-time evaluation commands.
        if bytes[i] == b'#' {
            let mut j = i + 1;
            while j < len && matches!(bytes[j], b' ' | b'\t') {
                j += 1;
            }
            if j < len {
                let c = stripped[j..].chars().next().unwrap();
                if c.is_ascii_alphabetic() || c == '_' {
                    let cmd_start = j;
                    j += c.len_utf8();
                    while j < len {
                        let c2 = stripped[j..].chars().next().unwrap();
                        if c2.is_ascii_alphanumeric() || c2 == '_' {
                            j += c2.len_utf8();
                        } else {
                            break;
                        }
                    }
                    let hash_cmd = &stripped[cmd_start..j];
                    if FORBIDDEN_HASH_CMDS.contains(&hash_cmd) {
                        return Err(ComparatorError::InvalidInput(format!(
                            "stdlib module '{lib_name}' uses forbidden compile-time command '#{hash_cmd}'"
                        )));
                    }
                }
            }
            i += 1;
            continue;
        }

        // Inspect `@[...]` attribute blocks with guillemet-safe balanced bracket scanning.
        if bytes[i] == b'@' && bytes.get(i + 1) == Some(&b'[') {
            let (block, next_i) = scan_balanced_attr_block(&stripped, i + 2);
            check_attr_block_forbidden(lib_name, "@", block, FORBIDDEN_ATTRS)?;
            i = next_i;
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
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if bytes.get(j) == Some(&b'[') {
                    let (block, next_i) = scan_balanced_attr_block(&stripped, j + 1);
                    check_attr_block_forbidden(lib_name, "attribute ", block, FORBIDDEN_ATTRS)?;
                    i = next_i;
                }
            }
            continue;
        }

        i += ch.len_utf8();
    }

    Ok(())
}

/// Defense-in-depth source check rejecting untrusted `Solution.lean` files in `run_try_proof`
/// that attempt to register macros, custom syntax/elaborators (e.g., spoofing `#print axioms`),
/// initializers, compile-time IO (`#eval`, `run_cmd`), `opaque`/`partial`/`unsafe` declarations,
/// compiler override attributes (`@[implemented_by]`, `@[extern]`, `@[csimp]`), or unverified
/// decision procedures (`ofReduceBool`, `native_decide`, `bv_decide`).
pub fn check_solution_source_forbidden_constructs(
    solution_src: &str,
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
        "run_cmd",
        "run_elab",
        "run_meta",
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
    const FORBIDDEN_GUILLEMET_IDENTS: &[&str] = &[
        "ofReduceBool",
        "native_decide",
        "bv_decide",
        "implemented_by",
        "extern",
        "csimp",
    ];
    const FORBIDDEN_HASH_CMDS: &[&str] = &["eval", "reduce", "guard_msgs"];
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

    let stripped = strip_lean_comments_and_strings_for_tcb(solution_src);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Inspect French guillemet identifiers `«...»` as atomic identifier tokens.
        if let Some(glen) = match_lean_guillemet_ident_for_tcb(&stripped[i..]) {
            let raw = &stripped[i..i + glen];
            let open_len = '«'.len_utf8();
            let inner = raw
                .strip_prefix('«')
                .and_then(|s| s.strip_suffix('»'))
                .unwrap_or(&raw[open_len..]);
            if FORBIDDEN_GUILLEMET_IDENTS.contains(&inner) {
                return Err(ComparatorError::InvalidInput(format!(
                    "Solution.lean uses forbidden identifier '«{inner}»'"
                )));
            }
            i += glen;
            continue;
        }

        // Inspect `#eval` / `# reduce` / `# guard_msgs` compile-time commands.
        if bytes[i] == b'#' {
            let mut j = i + 1;
            while j < len && matches!(bytes[j], b' ' | b'\t') {
                j += 1;
            }
            if j < len {
                let c = stripped[j..].chars().next().unwrap();
                if c.is_ascii_alphabetic() || c == '_' {
                    let cmd_start = j;
                    j += c.len_utf8();
                    while j < len {
                        let c2 = stripped[j..].chars().next().unwrap();
                        if c2.is_ascii_alphanumeric() || c2 == '_' {
                            j += c2.len_utf8();
                        } else {
                            break;
                        }
                    }
                    let hash_cmd = &stripped[cmd_start..j];
                    if FORBIDDEN_HASH_CMDS.contains(&hash_cmd) {
                        return Err(ComparatorError::InvalidInput(format!(
                            "Solution.lean uses forbidden compile-time command '#{hash_cmd}'"
                        )));
                    }
                }
            }
            i += 1;
            continue;
        }

        // Inspect `@[...]` attribute blocks with guillemet-safe balanced bracket scanning.
        if bytes[i] == b'@' && bytes.get(i + 1) == Some(&b'[') {
            let (block, next_i) = scan_balanced_attr_block(&stripped, i + 2);
            check_attr_block_forbidden("Solution", "@", block, FORBIDDEN_ATTRS)?;
            i = next_i;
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
                    "Solution.lean uses forbidden construct '{ident}'"
                )));
            }
            if ident == "attribute" {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if bytes.get(j) == Some(&b'[') {
                    let (block, next_i) = scan_balanced_attr_block(&stripped, j + 1);
                    check_attr_block_forbidden("Solution", "attribute ", block, FORBIDDEN_ATTRS)?;
                    i = next_i;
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
pub fn inspect_stdlib_module_sandboxed(
    env: &TrustedLeanEnv,
    lib_ws: &Path,
    ro_stdlib_dir: Option<&Path>,
    lib_name: &str,
) -> Result<InspectedStdlibModule, ComparatorError> {
    super::ensure_regular_non_symlink(&lib_ws.join(format!("{lib_name}.olean")))?;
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
    let env_owned = env.sandbox_env_vars(ro_stdlib_dir, lib_ws);
    let env_refs: Vec<(&str, &str)> = env_owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let output = run_in_bwrap_sandbox_for_env(
        env,
        lib_ws,
        false,
        &extra_ro,
        &args,
        &env_refs,
        DEFAULT_SANDBOX_TIMEOUT,
        MAX_CAPTURE_BYTES,
    )?;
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

#[derive(Default)]
struct ExprNode {
    child_exprs: Vec<u64>,
    const_names: Vec<u64>,
}

#[derive(Default)]
struct DeclNode {
    exprs: Vec<u64>,
    direct_consts: Vec<u64>,
}

struct ParsedExportGraph {
    names: BTreeMap<u64, Vec<String>>,
    exprs: BTreeMap<u64, ExprNode>,
    decls: BTreeMap<u64, DeclNode>,
    thm_or_def_ids: Vec<u64>,
    axiom_ids: BTreeSet<u64>,
}

fn parse_export_ndjson_graph(
    export_ndjson: &[u8],
    axioms_only: bool,
) -> Result<ParsedExportGraph, ComparatorError> {
    let text = std::str::from_utf8(export_ndjson).map_err(|e| {
        ComparatorError::MalformedReport(format!("NDJSON export is not valid UTF-8: {e}"))
    })?;
    let mut names: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    names.insert(0, Vec::new());
    let mut exprs: BTreeMap<u64, ExprNode> = BTreeMap::new();
    let mut decls: BTreeMap<u64, DeclNode> = BTreeMap::new();
    let mut thm_or_def_ids = Vec::new();
    let mut axiom_ids = BTreeSet::new();

    for (line_no, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if axioms_only && !line.contains("\\u") && !line.contains("\"in\"") && !line.contains("\"axiom\"")
        {
            continue;
        }
        let val = parse_json(line).map_err(|e| {
            ComparatorError::MalformedReport(format!(
                "malformed NDJSON line {} in leanexport output: {e}",
                line_no + 1
            ))
        })?;

        // L-1: Reject NDJSON lines combining multiple record kinds (e.g. `"in"`/`"ie"` + `"axiom"`/`"thm"`/`"def"`),
        // closing the bypass where early `continue` on `"in"`/`"ie"` silently skipped `"axiom"` checks!
        const RECORD_KINDS: &[&str] = &[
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
        let mut present_kinds: Vec<&str> = Vec::new();
        for &k in RECORD_KINDS {
            if val.get(k).is_some() {
                present_kinds.push(k);
            }
        }
        if present_kinds.len() > 1 {
            return Err(ComparatorError::MalformedReport(format!(
                "NDJSON line {} combines multiple record kinds [{}] (expected exactly one record kind per line)",
                line_no + 1,
                present_kinds.join(", ")
            )));
        }

        // Name table record: reject duplicate `"in"` IDs (closes axiom-shadowing bypass!).
        if let Some(name_id) = val.get("in").and_then(JsonValue::as_u64) {
            if name_id == 0 || names.contains_key(&name_id) {
                return Err(ComparatorError::MalformedReport(format!(
                    "duplicate or reserved NDJSON name ID {name_id} at line {}",
                    line_no + 1
                )));
            }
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

        if axioms_only {
            if let Some(ax_obj) = val.get("axiom")
                && let Some(name_id) = ax_obj.get("name").and_then(JsonValue::as_u64)
            {
                axiom_ids.insert(name_id);
            }
            continue;
        }

        // Expression table record (`"ie"`): build true expression DAG and reject duplicate IDs.
        if let Some(expr_id) = val.get("ie").and_then(JsonValue::as_u64) {
            if exprs.contains_key(&expr_id) {
                return Err(ComparatorError::MalformedReport(format!(
                    "duplicate NDJSON expression ID {expr_id} at line {}",
                    line_no + 1
                )));
            }
            let mut node = ExprNode::default();
            if let Some(const_obj) = val.get("const")
                && let Some(name_id) = const_obj.get("name").and_then(JsonValue::as_u64)
            {
                node.const_names.push(name_id);
            } else if let Some(app_obj) = val.get("app") {
                if let Some(fn_id) = app_obj.get("fn").and_then(JsonValue::as_u64) {
                    node.child_exprs.push(fn_id);
                }
                if let Some(arg_id) = app_obj.get("arg").and_then(JsonValue::as_u64) {
                    node.child_exprs.push(arg_id);
                }
            } else if let Some(binder) = val.get("lam").or_else(|| val.get("forallE")) {
                if let Some(ty_id) = binder.get("type").and_then(JsonValue::as_u64) {
                    node.child_exprs.push(ty_id);
                }
                if let Some(body_id) = binder.get("body").and_then(JsonValue::as_u64) {
                    node.child_exprs.push(body_id);
                }
            } else if let Some(let_obj) = val.get("letE") {
                for k in ["type", "value", "body"] {
                    if let Some(id) = let_obj.get(k).and_then(JsonValue::as_u64) {
                        node.child_exprs.push(id);
                    }
                }
            } else if let Some(proj_obj) = val.get("proj") {
                if let Some(tn) = proj_obj.get("typeName").and_then(JsonValue::as_u64) {
                    node.const_names.push(tn);
                }
                if let Some(e) = proj_obj
                    .get("struct")
                    .or_else(|| proj_obj.get("expr"))
                    .and_then(JsonValue::as_u64)
                {
                    node.child_exprs.push(e);
                }
            } else if let Some(mdata_obj) = val.get("mdata")
                && let Some(e) = mdata_obj.get("expr").and_then(JsonValue::as_u64)
            {
                node.child_exprs.push(e);
            }
            exprs.insert(expr_id, node);
            continue;
        }

        // Exported declarations (`thm`, `def`, `opaque`, `axiom`, `inductive`).
        for key in ["thm", "def", "opaque"] {
            if let Some(decl_obj) = val.get(key)
                && let Some(name_id) = decl_obj.get("name").and_then(JsonValue::as_u64)
            {
                let entry = decls.entry(name_id).or_default();
                if let Some(ty) = decl_obj.get("type").and_then(JsonValue::as_u64) {
                    entry.exprs.push(ty);
                }
                if let Some(v) = decl_obj.get("value").and_then(JsonValue::as_u64) {
                    entry.exprs.push(v);
                }
                if key == "thm" || key == "def" {
                    thm_or_def_ids.push(name_id);
                }
            }
        }
        if let Some(ax_obj) = val.get("axiom")
            && let Some(name_id) = ax_obj.get("name").and_then(JsonValue::as_u64)
        {
            let entry = decls.entry(name_id).or_default();
            if let Some(ty) = ax_obj.get("type").and_then(JsonValue::as_u64) {
                entry.exprs.push(ty);
            }
            axiom_ids.insert(name_id);
        }
        if let Some(ind_obj) = val.get("inductive") {
            for arr_key in ["types", "ctors", "recs"] {
                if let Some(items) = ind_obj.get(arr_key).and_then(JsonValue::as_array) {
                    for item in items {
                        if let Some(name_id) = item.get("name").and_then(JsonValue::as_u64) {
                            let entry = decls.entry(name_id).or_default();
                            if let Some(ty) = item.get("type").and_then(JsonValue::as_u64) {
                                entry.exprs.push(ty);
                            }
                            if let Some(ind) = item.get("induct").and_then(JsonValue::as_u64) {
                                entry.direct_consts.push(ind);
                            }
                            if let Some(ctors) = item.get("ctors").and_then(JsonValue::as_array) {
                                for c in ctors {
                                    if let Some(cid) = c.as_u64() {
                                        entry.direct_consts.push(cid);
                                    }
                                }
                            }
                            if let Some(rules) = item.get("rules").and_then(JsonValue::as_array) {
                                for rule in rules {
                                    if let Some(cid) = rule.get("ctor").and_then(JsonValue::as_u64) {
                                        entry.direct_consts.push(cid);
                                    }
                                    if let Some(rhs) = rule.get("rhs").and_then(JsonValue::as_u64) {
                                        entry.exprs.push(rhs);
                                    }
                                }
                            }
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
        thm_or_def_ids,
        axiom_ids,
    })
}

fn graph_reaches_any_target(
    graph: &ParsedExportGraph,
    root_decl_ids: &[u64],
    target_sets: &BTreeSet<Vec<String>>,
) -> bool {
    let mut visited_decls = BTreeSet::new();
    let mut visited_exprs = BTreeSet::new();
    let mut decl_queue = VecDeque::new();
    let mut expr_queue = VecDeque::new();

    for &root_id in root_decl_ids {
        if visited_decls.insert(root_id) {
            decl_queue.push_back(root_id);
        }
    }

    loop {
        if let Some(decl_id) = decl_queue.pop_front() {
            if graph
                .names
                .get(&decl_id)
                .is_some_and(|segs| target_sets.contains(segs))
            {
                return true;
            }
            if let Some(node) = graph.decls.get(&decl_id) {
                for &expr_id in &node.exprs {
                    if visited_exprs.insert(expr_id) {
                        expr_queue.push_back(expr_id);
                    }
                }
                for &cid in &node.direct_consts {
                    if visited_decls.insert(cid) {
                        decl_queue.push_back(cid);
                    }
                }
            }
            continue;
        }
        if let Some(expr_id) = expr_queue.pop_front() {
            if let Some(node) = graph.exprs.get(&expr_id) {
                for &cid in &node.const_names {
                    if graph
                        .names
                        .get(&cid)
                        .is_some_and(|segs| target_sets.contains(segs))
                    {
                        return true;
                    }
                    if visited_decls.insert(cid) {
                        decl_queue.push_back(cid);
                    }
                }
                for &child in &node.child_exprs {
                    if visited_exprs.insert(child) {
                        expr_queue.push_back(child);
                    }
                }
            }
            continue;
        }
        break;
    }

    false
}

/// Checks **by true dependency-graph reachability** from `root_decl_names` whether
/// `export_ndjson` transitively depends on at least one constant in `lib_consts`
/// (tracing `thm`/`def`/`opaque`/`inductive` -> `type`/`value` `ie` expression DAG ->
/// `Expr.const` -> referenced declarations). Unreachable NDJSON lines, dead helper theorems,
/// comments, strings, and binder names are completely ignored.
pub fn export_references_any_const_from_roots(
    export_ndjson: &[u8],
    root_decl_names: &[&str],
    lib_consts: &[String],
) -> bool {
    if lib_consts.is_empty() || root_decl_names.is_empty() {
        return false;
    }
    let Ok(graph) = parse_export_ndjson_graph(export_ndjson, false) else {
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
    let root_sets: BTreeSet<Vec<String>> = root_decl_names
        .iter()
        .map(|r| parse_lean_const_name_segments(r))
        .filter(|s| !s.is_empty())
        .collect();
    let root_ids: Vec<u64> = graph
        .decls
        .keys()
        .copied()
        .filter(|id| {
            graph
                .names
                .get(id)
                .is_some_and(|segs| root_sets.contains(segs))
        })
        .collect();
    if root_ids.is_empty() {
        return false;
    }
    graph_reaches_any_target(&graph, &root_ids, &target_sets)
}

/// Checks **by dependency-graph reachability** whether a cone-filtered `leanexport` NDJSON
/// payload references or depends on at least one constant listed in `lib_consts`.
///
/// When standard Wrela challenge theorem roots (`CHALLENGE_THEOREM_NAMES`, `CHECKER_THEOREM_NAMES`,
/// `COMPILER_THEOREM_NAMES`, `REFUTE_THEOREM_NAMES`, `LIFT_THEOREM_NAMES`) are present in the
/// export, traces strictly from those roots (ignoring dead helper lemmas); otherwise traces from
/// exported `thm`/`def` declarations (ignoring unreferenced floating `ie` / `in` records).
pub fn export_references_any_const(export_ndjson: &[u8], lib_consts: &[String]) -> bool {
    if lib_consts.is_empty() {
        return false;
    }
    let Ok(graph) = parse_export_ndjson_graph(export_ndjson, false) else {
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

    let known_root_groups: [&[&str]; 5] = [
        CHALLENGE_THEOREM_NAMES,
        CHECKER_THEOREM_NAMES,
        COMPILER_THEOREM_NAMES,
        REFUTE_THEOREM_NAMES,
        LIFT_THEOREM_NAMES,
    ];
    for group in known_root_groups {
        let group_sets: BTreeSet<Vec<String>> = group
            .iter()
            .map(|r| parse_lean_const_name_segments(r))
            .collect();
        let matched: Vec<u64> = graph
            .decls
            .keys()
            .copied()
            .filter(|id| {
                graph
                    .names
                    .get(id)
                    .is_some_and(|segs| group_sets.contains(segs))
            })
            .collect();
        if !matched.is_empty() {
            return graph_reaches_any_target(&graph, &matched, &target_sets);
        }
    }

    if graph.thm_or_def_ids.is_empty() {
        return false;
    }
    graph_reaches_any_target(&graph, &graph.thm_or_def_ids, &target_sets)
}

/// Defense-in-depth NDJSON axiom check: rejects duplicate `"in"` IDs and verifies that EVERY
/// `"axiom"` record present anywhere in `export_ndjson` (used or unused) is in `PERMITTED_AXIOMS`.
pub fn verify_export_axioms_permitted(export_ndjson: &[u8]) -> Result<(), ComparatorError> {
    let parsed = parse_export_ndjson_graph(export_ndjson, true)?;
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
