//! Private Tier 0A constitutional declaration names and Stage-2 `Challenge.lean` emitters.

use wrela_admit::cas::CostBound;
use wrela_admit::elf::MAX_PROGRAM_WORDS;

pub const CHALLENGE_DEF_NAMES: &[&str] = &["candidateWords", "candidateCostBound"];
pub const CHALLENGE_THEOREM_NAMES: &[&str] = &[
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
];

pub const CHECKER_DEF_NAMES: &[&str] = &["checkerWords", "checkerCostBound"];
pub const CHECKER_THEOREM_NAMES: &[&str] = &[
    "checker_words_exact",
    "checker_cost_exact",
    "checker_sound",
];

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

pub const PERMITTED_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];

pub const LEAN_SPECIAL_CONSTS: &[&str] = &[
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
    "propext", "Quot.sound", "Classical.choice",
];

pub fn format_words_lean_list(words: &[u32]) -> String {
    words.iter().map(|w| format!("0x{w:08x}#32")).collect::<Vec<_>>().join(", ")
}

fn emit_stage2_challenge_lean(
    words: &[u32],
    cost: &CostBound,
    label: &str,
    prefix: &str,
    sound_const: &str,
) -> Result<String, String> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(format!("{label} binary length ({} words) outside valid ABI range 1..={MAX_PROGRAM_WORDS}", words.len()));
    }
    if !cost.is_valid() {
        return Err(format!("{label} CostBound must have linear denominator >= 1 on every axis"));
    }
    let words_list = format_words_lean_list(words);
    let cost_literal = cost.to_lean_literal();
    Ok(format!(
        "import WrelaCore.Constitution.Bridge\n\n\
def {prefix}Words : List (BitVec 32) := sorry\n\n\
def {prefix}CostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem {prefix}_words_exact :\n    {prefix}Words = [{words_list}] := sorry\n\n\
theorem {prefix}_cost_exact :\n    {prefix}CostBound = {cost_literal} := sorry\n\n\
theorem {prefix}_sound :\n    WrelaCore.Constitution.{sound_const} {prefix}Words {prefix}CostBound := sorry\n"
    ))
}

pub fn emit_checker_challenge_lean(k1_words: &[u32], cost: &CostBound) -> Result<String, String> {
    emit_stage2_challenge_lean(k1_words, cost, "checker", "checker", "CheckerSound")
}

pub fn emit_compiler_challenge_lean(compiler_words: &[u32], cost: &CostBound) -> Result<String, String> {
    emit_stage2_challenge_lean(compiler_words, cost, "compiler", "compiler", "CompilerSound")
}
