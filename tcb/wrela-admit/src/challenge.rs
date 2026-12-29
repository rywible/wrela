//! Private Tier 0A constitutional declaration names, Stage-2 `Challenge.lean` emitters,
//! canonical wire-format validators (`Bridge.lean`), and Stage-2 cost bound ceilings.

use wrela_admit::cas::{AxisBound, CostBound};
use wrela_admit::elf::{
    MAX_INPUT_WORDS, MAX_PROGRAM_WORDS, decode_program_bytes, encode_program_bytes,
};
pub const CHALLENGE_DEF_NAMES: &[&str] = &["candidateWords", "candidateCostBound"];
pub const CHALLENGE_THEOREM_NAMES: &[&str] = &[
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
];
pub const AUTHORED_V4_DEF_NAMES: &[&str] = &["candidateWords", "candidateCostBound"];
pub const AUTHORED_V4_THEOREM_NAMES: &[&str] = &[
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
    "authored_elaboration_sound",
];
pub const CHECKER_DEF_NAMES: &[&str] = &["checkerWords", "checkerCostBound"];
pub const CHECKER_THEOREM_NAMES: &[&str] =
    &["checker_words_exact", "checker_cost_exact", "checker_sound"];
pub const COMPILER_DEF_NAMES: &[&str] = &["compilerWords", "compilerCostBound"];
pub const COMPILER_THEOREM_NAMES: &[&str] = &[
    "compiler_words_exact",
    "compiler_cost_exact",
    "compiler_sound",
];
pub const REFUTE_DEF_NAMES: &[&str] = &[];
pub const REFUTE_THEOREM_NAMES: &[&str] = &["spec_impossible"];
pub const LIFT_DEF_NAMES: &[&str] = &["liftedWords", "liftedCostBound"];
pub const LIFT_THEOREM_NAMES: &[&str] = &[
    "lifted_words_exact",
    "lifted_cost_exact",
    "lifted_total_correct_v2_to_v3",
    "lifted_within_budget_v2_to_v3",
];
pub const ALLOWED_REFUTE_CONSTS: &[&str] = &[
    "WrelaCore.Constitution.Lift.SpecImpossible",
    "WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt",
];
pub const PERMITTED_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];
pub const LEAN_SPECIAL_CONSTS: &[&str] = &[
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.gcd",
    "Nat.div",
    "Nat.mod",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "String.ofList",
    "Char.ofNat",
    "List",
    "eagerReduce",
    "Nat",
    "String",
    "String.mk",
    "Char",
    "optParam",
    "autoParam",
    "semiOutParam",
    "outParam",
    "propext",
    "Quot.sound",
    "Classical.choice",
];
const MAX_STAGE2_BOUND: u64 = 10_000_000;
pub fn validate_stage2_cost_ceiling(cost: &CostBound, label: &str) -> Result<(), String> {
    if !cost.is_valid() {
        return Err(format!("{label} cost bound has zero denominator"));
    }
    let max_n = MAX_INPUT_WORDS as u64;
    let max_total = (MAX_STAGE2_BOUND as u128)
        .saturating_mul(max_n as u128)
        .saturating_add(MAX_STAGE2_BOUND as u128);
    if cost.total_steps_u128(max_n) > max_total
        || cost.total_steps_u128(0) > MAX_STAGE2_BOUND as u128
    {
        return Err(format!(
            "{label} cost bound '{}' exceeds ceiling (total_steps(0) <= {MAX_STAGE2_BOUND}, total_steps({max_n}) <= {max_total})",
            cost.to_csv()
        ));
    }
    Ok(())
}
pub fn format_words_lean_list(words: &[u32]) -> String {
    words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ")
}
fn emit_stage2_challenge_lean(
    words: &[u32],
    cost: &CostBound,
    label: &str,
    pfx: &str,
    sound_c: &str,
) -> Result<String, String> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(format!(
            "{label} binary length ({} words) outside 1..={MAX_PROGRAM_WORDS}",
            words.len()
        ));
    }
    if !cost.is_valid() {
        return Err(format!(
            "{label} CostBound must have linear denominator >= 1 on every axis"
        ));
    }
    let (wl, cl) = (format_words_lean_list(words), cost.to_lean_literal());
    Ok(format!(
        "import WrelaCore.Constitution.Bridge\n\ndef {pfx}Words : List (BitVec 32) := sorry\n\ndef {pfx}CostBound : WrelaCore.Constitution.CostBound := sorry\n\ntheorem {pfx}_words_exact :\n    {pfx}Words = [{wl}] := sorry\n\ntheorem {pfx}_cost_exact :\n    {pfx}CostBound = {cl} := sorry\n\ntheorem {pfx}_sound :\n    WrelaCore.Constitution.{sound_c} {pfx}Words {pfx}CostBound := sorry\n"
    ))
}
pub fn emit_checker_challenge_lean(k1_words: &[u32], cost: &CostBound) -> Result<String, String> {
    emit_stage2_challenge_lean(k1_words, cost, "checker", "checker", "CheckerSound")
}
pub fn emit_compiler_challenge_lean(
    compiler_words: &[u32],
    cost: &CostBound,
) -> Result<String, String> {
    emit_stage2_challenge_lean(
        compiler_words,
        cost,
        "compiler",
        "compiler",
        "CompilerSound",
    )
}
// Canonical `WrelaCore.Constitution.decodeSpecWirePrefix` parser matching `Bridge.lean` bit-for-bit.
fn take_w(w: &[u64], i: &mut usize) -> Option<u64> {
    let v = *w.get(*i)?;
    *i += 1;
    Some(v)
}
fn skip_n(w: &[u64], i: &mut usize, n: usize) -> Option<()> {
    let e = i.checked_add(n)?;
    (e <= w.len()).then(|| *i = e)
}
fn skip_budget(w: &[u64], i: &mut usize) -> Option<()> {
    let _ = take_w(w, i)?;
    if take_w(w, i)? == 0 {
        return None;
    }
    skip_n(w, i, 3)
}
fn skip_cnt(
    w: &[u64],
    i: &mut usize,
    mut f: impl FnMut(&[u64], &mut usize) -> Option<()>,
) -> Option<()> {
    let n = usize::try_from(take_w(w, i)?).ok()?;
    if n > w.len() - *i {
        return None;
    }
    for _ in 0..n {
        f(w, i)?;
    }
    Some(())
}
fn skip_expr(w: &[u64], i: &mut usize, fuel: usize) -> Option<()> {
    let f = fuel.checked_sub(1)?;
    match take_w(w, i)? {
        0 | 1 | 2 | 4 | 7 => skip_n(w, i, 1),
        3 | 5 | 6 => {
            skip_n(w, i, 1)?;
            skip_expr(w, i, f)
        }
        8 => {
            if take_w(w, i)? > 11 {
                return None;
            }
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)
        }
        9 | 10 | 11 | 14 => {
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)
        }
        12 => skip_expr(w, i, f),
        13 => {
            skip_pred(w, i, f)?;
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)
        }
        15 => {
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)
        }
        16 => {
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)?;
            skip_pred(w, i, f)
        }
        _ => None,
    }
}
fn skip_pred(w: &[u64], i: &mut usize, fuel: usize) -> Option<()> {
    let f = fuel.checked_sub(1)?;
    match take_w(w, i)? {
        0 | 1 => Some(()),
        2 => {
            if take_w(w, i)? > 5 {
                return None;
            }
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)
        }
        3 => skip_pred(w, i, f),
        4..=7 => {
            skip_pred(w, i, f)?;
            skip_pred(w, i, f)
        }
        8 | 9 => {
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)?;
            skip_pred(w, i, f)
        }
        10 => {
            skip_expr(w, i, f)?;
            skip_pred(w, i, f)
        }
        _ => None,
    }
}
fn skip_machine(w: &[u64], i: &mut usize, f: usize) -> Option<()> {
    skip_cnt(w, i, |w, i| {
        let (_, dur, hi) = (take_w(w, i)?, take_w(w, i)?, take_w(w, i)?);
        if dur > 1 {
            return None;
        }
        match hi {
            0 => Some(()),
            1 => skip_cnt(w, i, |w, i| skip_n(w, i, 1)),
            _ => None,
        }
    })?;
    skip_cnt(w, i, |w, i| skip_pred(w, i, f))?;
    skip_cnt(w, i, |w, i| skip_n(w, i, 2))?;
    skip_cnt(w, i, |w, i| {
        skip_n(w, i, 2)?;
        skip_cnt(w, i, |w, i| skip_pred(w, i, f))?;
        match take_w(w, i)? {
            0 => {}
            1 => {
                skip_expr(w, i, f)?;
                skip_expr(w, i, f)?;
                skip_pred(w, i, f)?;
                if take_w(w, i)? > 2 {
                    return None;
                }
            }
            _ => return None,
        }
        skip_cnt(w, i, |w, i| skip_pred(w, i, f))?;
        skip_cnt(w, i, |w, i| {
            skip_n(w, i, 1)?;
            skip_expr(w, i, f)?;
            skip_expr(w, i, f)
        })?;
        skip_cnt(w, i, |w, i| {
            skip_n(w, i, 1)?;
            skip_cnt(w, i, |w, i| skip_expr(w, i, f))
        })?;
        skip_expr(w, i, f)
    })?;
    skip_n(w, i, 1)?;
    skip_budget(w, i)
}
pub fn skip_spec_wire_prefix(wire: &[u64]) -> Option<usize> {
    let (mut i, f) = (0usize, wire.len());
    match take_w(wire, &mut i)? {
        0 => {
            skip_cnt(wire, &mut i, |w, i| skip_n(w, i, 2))?;
            skip_n(wire, &mut i, 2)?;
            if take_w(wire, &mut i)? > 1 {
                return None;
            }
            skip_cnt(wire, &mut i, |w, i| skip_pred(w, i, f))?;
            skip_cnt(wire, &mut i, |w, i| skip_pred(w, i, f))?;
            if take_w(wire, &mut i)? > 2 {
                return None;
            }
            skip_budget(wire, &mut i)?;
        }
        1 => skip_machine(wire, &mut i, f)?,
        2 => {
            skip_cnt(wire, &mut i, |w, i| skip_machine(w, i, f))?;
            skip_cnt(wire, &mut i, |w, i| {
                skip_n(w, i, 4)?;
                skip_cnt(w, i, |w, i| skip_n(w, i, 1))
            })?;
            skip_cnt(wire, &mut i, |w, i| {
                skip_n(w, i, 4)?;
                skip_cnt(w, i, |w, i| skip_n(w, i, 1))
            })?;
            skip_cnt(wire, &mut i, |w, i| skip_n(w, i, 3))?;
            skip_cnt(wire, &mut i, |w, i| skip_pred(w, i, f))?;
            skip_n(wire, &mut i, 2)?;
            skip_budget(wire, &mut i)?;
        }
        _ => return None,
    }
    Some(i)
}
pub fn validate_k1_checker_wire(
    wire: &[u64],
    expected_spec_wire: &[u64],
    words: &[u32],
    cost: &CostBound,
) -> Result<(), String> {
    if wire.is_empty() || wire.len() > MAX_INPUT_WORDS {
        return Err(format!(
            "K1 checker wire length {} outside 1..={MAX_INPUT_WORDS}",
            wire.len()
        ));
    }
    let pos = skip_spec_wire_prefix(wire)
        .ok_or_else(|| "K1 checker wire has invalid or truncated WrelaSpec prefix".to_string())?;
    if &wire[..pos] != expected_spec_wire {
        return Err("K1 checker wire WrelaSpec prefix does not match verified --spec / --behavior-tlv / --deploy-tlv".into());
    }
    let packed_len = words.len().div_ceil(2);
    if pos + 21 + packed_len > wire.len() {
        return Err(format!(
            "K1 checker wire truncated: need >= {} words after spec prefix, got {}",
            pos + 21 + packed_len,
            wire.len()
        ));
    }
    if wire[pos..pos + 20] != cost.to_wire_words() {
        return Err("K1 checker wire CostBound does not match --cost".into());
    }
    if wire[pos + 20] != words.len() as u64 {
        return Err(format!(
            "K1 checker wire word_count {} != --bin word count {}",
            wire[pos + 20],
            words.len()
        ));
    }
    for (idx, chunk) in words.chunks(2).enumerate() {
        let exp = (chunk[0] as u64) | ((chunk.get(1).copied().unwrap_or(0) as u64) << 32);
        if wire[pos + 21 + idx] != exp {
            return Err(format!(
                "K1 checker wire packed instruction word {idx} mismatches --bin"
            ));
        }
    }
    Ok(())
}
pub fn decode_compiler_out_wire(out_wire: &[u64]) -> Result<(Vec<u32>, CostBound), String> {
    if out_wire.len() < 21 {
        return Err(format!(
            "Stage-2 compiler output wire too short: {} words",
            out_wire.len()
        ));
    }
    let ax = |s: &[u64], nm: &str| {
        if s[1] == 0 {
            Err(format!("Stage-2 compiler emitted {nm}.lin_den == 0"))
        } else {
            Ok(AxisBound {
                lin_num: s[0],
                lin_den: s[1],
                log_mul: s[2],
                quad_mul: s[3],
                const_val: s[4],
            })
        }
    };
    let cost = CostBound {
        alu: ax(&out_wire[0..5], "alu")?,
        mem: ax(&out_wire[5..10], "mem")?,
        branch: ax(&out_wire[10..15], "branch")?,
        mul_div: ax(&out_wire[15..20], "mul_div")?,
    };
    let wc = usize::try_from(out_wire[20]).map_err(|_| "Stage-2 compiler word_count overflow")?;
    if wc == 0 || wc > MAX_PROGRAM_WORDS {
        return Err(format!(
            "Stage-2 compiler word_count {wc} outside 1..={MAX_PROGRAM_WORDS}"
        ));
    }
    let packed = &out_wire[21..];
    if packed.len() != wc.div_ceil(2) {
        return Err(format!(
            "Stage-2 compiler packed length {} != expected {}",
            packed.len(),
            wc.div_ceil(2)
        ));
    }
    let mut words = Vec::with_capacity(wc);
    for &pw in &packed[..wc / 2] {
        words.push((pw & 0xffff_ffff) as u32);
        words.push((pw >> 32) as u32);
    }
    if wc % 2 == 1 {
        let last = packed[wc / 2];
        if (last >> 32) != 0 {
            return Err("Stage-2 compiler odd final packed word has non-zero upper 32 bits".into());
        }
        words.push((last & 0xffff_ffff) as u32);
    }
    Ok((
        decode_program_bytes(&encode_program_bytes(&words))
            .map_err(|e| format!("Stage-2 compiler emitted invalid RV64 binary: {e}"))?,
        cost,
    ))
}
