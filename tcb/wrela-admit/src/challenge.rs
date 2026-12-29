//! Private Tier 0A constitutional declaration names and Stage-2 `Challenge.lean` emitters.

use wrela_admit::cas::CostBound;
use wrela_admit::elf::{MAX_INPUT_WORDS, MAX_PROGRAM_WORDS};

pub const CHALLENGE_DEF_NAMES: &[&str] = &["candidateWords", "candidateCostBound"];
pub const CHALLENGE_THEOREM_NAMES: &[&str] = &[
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
];
pub const WASM_CHALLENGE_DEF_NAMES: &[&str] = &["candidateBytes", "candidateCostBound"];
pub const WASM_CHALLENGE_THEOREM_NAMES: &[&str] = &[
    "candidate_bytes_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
];
pub const ADAPTER_DEF_NAMES: &[&str] = &["adapterBytes", "adapterDigest"];
pub const ADAPTER_THEOREM_NAMES: &[&str] = &[
    "adapter_bytes_exact",
    "adapter_digest_exact",
    "adapter_validate_ok",
    "adapter_launch_policy_valid",
];
pub const AUTHORED_DEF_NAMES: &[&str] = &["candidateWords", "candidateCostBound"];
pub const AUTHORED_THEOREM_NAMES: &[&str] = &[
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

pub fn rv64_target_frame_const(target: &str) -> Result<&'static str, String> {
    match target {
        "rv64im" | "rv64im_zbb" | "rv64imv" | "rv64ima_zkr" => {
            Ok("WrelaCore.Constitution.standardFrame")
        }
        "rv64im_standard_16m" => Ok("WrelaCore.TargetMachine.rv64Standard16mFrame"),
        "rv64im_bulk_64m" => Ok("WrelaCore.TargetMachine.rv64Bulk64mFrame"),
        other => Err(format!(
            "unsupported canonical RV64 target profile '{other}'; expected rv64im, rv64im_standard_16m, rv64im_bulk_64m, rv64im_zbb, rv64imv, or rv64ima_zkr"
        )),
    }
}

pub fn format_words_lean_list(words: &[u32]) -> String {
    words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn format_bytes_lean_list(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn emit_adapter_challenge_lean(
    raw_bytes: &[u8],
    sha256_bytes: &[u8; 32],
) -> Result<String, String> {
    if raw_bytes.is_empty()
        || (raw_bytes.len() as u64) > wrela_admit::cas::WASM_ADAPTER_MAX_CODE_BYTES
    {
        return Err(format!(
            "adapter module length ({} bytes) outside 1..={}",
            raw_bytes.len(),
            wrela_admit::cas::WASM_ADAPTER_MAX_CODE_BYTES
        ));
    }
    let bl = format_bytes_lean_list(raw_bytes);
    let dl = format_bytes_lean_list(sha256_bytes);
    Ok(format!(
        "import WrelaTargets.Isa.WasmTarget\n\n\
def adapterBytes : List UInt8 := sorry\n\n\
def adapterDigest : List UInt8 := sorry\n\n\
def adapterProfile : WrelaTargets.Isa.WasmTarget.WasmFrameAdapterProfile :=\n\
  {{ profile := .wasm_frame_adapter, layout := WrelaTargets.Isa.WasmTarget.standardPrivateLayout, pinnedAdapterDigest := [{dl}] }}\n\n\
def adapterLaunchPolicy : WrelaTargets.Isa.WasmTarget.WasmHostLaunchPolicy :=\n\
  WrelaTargets.Isa.WasmTarget.defaultWasmtimeLaunchPolicy [{dl}]\n\n\
theorem adapter_bytes_exact :\n\
    adapterBytes = [{bl}] := sorry\n\n\
theorem adapter_digest_exact :\n\
    adapterDigest = [{dl}] := sorry\n\n\
theorem adapter_validate_ok :\n\
    (WrelaTargets.Isa.WasmTarget.validateFixedAdapter adapterProfile adapterBytes (some adapterDigest)).isOk = true := sorry\n\n\
theorem adapter_launch_policy_valid :\n\
    adapterLaunchPolicy.Valid := sorry\n"
    ))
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
