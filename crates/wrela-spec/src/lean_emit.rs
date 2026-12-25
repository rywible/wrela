use std::fmt;

use crate::ast::SpecError;
use crate::checker::{BudgetSpec, CmpOp, LoweredSpec, MachineTask, PureTask, TiePolicy};

/// Maximum RV64IM instruction count between `CODE_BASE` (`0x80000000`) and `START_ADDR` (`0x80000ff0`).
pub const MAX_PROGRAM_WORDS: usize = 1020;

/// Single-source-of-truth definition holes expected in `Challenge.lean` by `lake comparator`.
pub const CHALLENGE_DEF_NAMES: &[&str] = &["candidateWords", "candidateCostBound"];

/// Single-source-of-truth theorems expected in `Challenge.lean` by `lake comparator`.
pub const CHALLENGE_THEOREM_NAMES: &[&str] = &[
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
];

/// Single-source-of-truth axioms permitted by the Wrela trusted computing base.
pub const PERMITTED_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];

/// Exact 29 Lean 4 kernel-special constants and standard axioms required for cone-filtered
/// `leanexport` outputs consumed by `lake comparator --paranoid --from-export`
/// (26 kernel `primitiveTargets` + 3 standard axioms, which transitively export `Nat.zero`,
/// `Nat.succ`, `Eq`, `Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind`).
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

/// Four-axis monotone RV64IM instruction cost vector matching `Wrela.Isa.Rv64.CostVec`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct CostVec {
    pub alu: u64,
    pub mem: u64,
    pub branch: u64,
    pub mul_div: u64,
}

impl CostVec {
    /// Returns the total step count across all four disjoint hardware classes.
    pub const fn total(&self) -> u64 {
        self.alu
            .saturating_add(self.mem)
            .saturating_add(self.branch)
            .saturating_add(self.mul_div)
    }

    /// Returns `true` if `self <= other` on every axis and strictly `<` on at least one axis.
    pub const fn dominates(&self, other: &Self) -> bool {
        let le_all = self.alu <= other.alu
            && self.mem <= other.mem
            && self.branch <= other.branch
            && self.mul_div <= other.mul_div;
        let lt_any = self.alu < other.alu
            || self.mem < other.mem
            || self.branch < other.branch
            || self.mul_div < other.mul_div;
        le_all && lt_any
    }
}

/// Linear upper bound over the four-axis RV64IM `CostVec` matching `Wrela.Constitution.LinearCostBound`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct LinearCostBound {
    pub alu_per_n: u64,
    pub alu_const: u64,
    pub mem_per_n: u64,
    pub mem_const: u64,
    pub branch_per_n: u64,
    pub branch_const: u64,
    pub mul_div_per_n: u64,
    pub mul_div_const: u64,
}

impl LinearCostBound {
    /// Evaluates the four-axis cost vector at input size `n`.
    pub const fn eval(&self, n: u64) -> CostVec {
        CostVec {
            alu: self.alu_per_n.saturating_mul(n).saturating_add(self.alu_const),
            mem: self.mem_per_n.saturating_mul(n).saturating_add(self.mem_const),
            branch: self
                .branch_per_n
                .saturating_mul(n)
                .saturating_add(self.branch_const),
            mul_div: self
                .mul_div_per_n
                .saturating_mul(n)
                .saturating_add(self.mul_div_const),
        }
    }

    /// Returns the sum of per-`n` slope coefficients across all four axes.
    pub const fn total_per_n(&self) -> u64 {
        self.alu_per_n
            .saturating_add(self.mem_per_n)
            .saturating_add(self.branch_per_n)
            .saturating_add(self.mul_div_per_n)
    }

    /// Returns the sum of constant intercept coefficients across all four axes.
    pub const fn total_const(&self) -> u64 {
        self.alu_const
            .saturating_add(self.mem_const)
            .saturating_add(self.branch_const)
            .saturating_add(self.mul_div_const)
    }

    /// Parses 8 comma-separated unsigned 64-bit integers:
    /// `alu_per_n,alu_const,mem_per_n,mem_const,branch_per_n,branch_const,mul_div_per_n,mul_div_const`.
    pub fn parse_csv(csv: &str) -> Result<Self, SpecError> {
        let fields: Vec<&str> = csv.trim().split(',').map(str::trim).collect();
        if fields.len() != 8 {
            return Err(SpecError::InvalidCostBound {
                message: format!(
                    "expected 8 comma-separated U64 coefficients, found {}",
                    fields.len()
                ),
            });
        }
        let mut vals = [0u64; 8];
        for (i, field) in fields.iter().enumerate() {
            vals[i] = field.parse::<u64>().map_err(|e| SpecError::InvalidCostBound {
                message: format!("invalid U64 coefficient at field {}: '{}' ({e})", i, field),
            })?;
        }
        Ok(Self {
            alu_per_n: vals[0],
            alu_const: vals[1],
            mem_per_n: vals[2],
            mem_const: vals[3],
            branch_per_n: vals[4],
            branch_const: vals[5],
            mul_div_per_n: vals[6],
            mul_div_const: vals[7],
        })
    }

    /// Formats the 8 coefficients as comma-separated decimal values.
    pub fn to_csv(&self) -> String {
        format!(
            "{},{},{},{},{},{},{},{}",
            self.alu_per_n,
            self.alu_const,
            self.mem_per_n,
            self.mem_const,
            self.branch_per_n,
            self.branch_const,
            self.mul_div_per_n,
            self.mul_div_const
        )
    }

    /// Renders this bound as a Lean 4 structure literal for `Wrela.Constitution.LinearCostBound`.
    pub fn to_lean_literal(&self) -> String {
        format!(
            "{{ aluPerN := {}, aluConst := {}, memPerN := {}, memConst := {}, branchPerN := {}, branchConst := {}, mulDivPerN := {}, mulDivConst := {} }}",
            self.alu_per_n,
            self.alu_const,
            self.mem_per_n,
            self.mem_const,
            self.branch_per_n,
            self.branch_const,
            self.mul_div_per_n,
            self.mul_div_const
        )
    }
}

impl fmt::Display for LinearCostBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_csv())
    }
}

fn cmp_op_lean(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "Wrela.Semantics.CmpOp.eq",
        CmpOp::Ne => "Wrela.Semantics.CmpOp.ne",
        CmpOp::Lt => "Wrela.Semantics.CmpOp.lt",
        CmpOp::Le => "Wrela.Semantics.CmpOp.le",
        CmpOp::Gt => "Wrela.Semantics.CmpOp.gt",
        CmpOp::Ge => "Wrela.Semantics.CmpOp.ge",
    }
}

fn tie_policy_lean(tie: TiePolicy) -> &'static str {
    match tie {
        TiePolicy::Any => "Wrela.Semantics.TiePolicy.any",
        TiePolicy::Smallest => "Wrela.Semantics.TiePolicy.smallest",
        TiePolicy::Largest => "Wrela.Semantics.TiePolicy.largest",
    }
}

fn pure_task_lean(task: PureTask) -> String {
    match task {
        PureTask::Argmin(tie) => format!("(Wrela.Semantics.PureTask.argmin {})", tie_policy_lean(tie)),
        PureTask::Argmax(tie) => format!("(Wrela.Semantics.PureTask.argmax {})", tie_policy_lean(tie)),
        PureTask::Contains(op) => format!("(Wrela.Semantics.PureTask.contains {})", cmp_op_lean(op)),
        PureTask::FirstIndex(op) => {
            format!("(Wrela.Semantics.PureTask.firstIndex {})", cmp_op_lean(op))
        }
        PureTask::CountPred(op) => {
            format!("(Wrela.Semantics.PureTask.countPred {})", cmp_op_lean(op))
        }
        PureTask::SumMod64 => "Wrela.Semantics.PureTask.sumMod64".to_string(),
    }
}

fn machine_task_lean(task: MachineTask) -> String {
    match task {
        MachineTask::Seats { cap } => format!("(Wrela.Semantics.MachineTask.seats {cap})"),
        MachineTask::Ledger { accounts } => {
            format!("(Wrela.Semantics.MachineTask.ledger {accounts})")
        }
    }
}

fn budget_spec_lean(budget: BudgetSpec) -> String {
    format!(
        "{{ maxStepsPerN := {}, maxStepsConst := {} }}",
        budget.max_steps_per_n, budget.max_steps_const
    )
}

/// Emits the canonical parenthesized `Wrela.Semantics.WrelaSpec` constructor term matching `wrela/GRAMMAR.md`.
pub fn emit_wrela_spec_lean(spec: &LoweredSpec) -> String {
    match spec {
        LoweredSpec::Pure {
            min_len,
            max_len,
            task,
            budget,
            ..
        } => format!(
            "(Wrela.Semantics.WrelaSpec.pureSpec {} {} {} {})",
            min_len,
            max_len,
            pure_task_lean(*task),
            budget_spec_lean(*budget)
        ),
        LoweredSpec::Machine { task, budget, .. } => format!(
            "(Wrela.Semantics.WrelaSpec.machineSpec {} {})",
            machine_task_lean(*task),
            budget_spec_lean(*budget)
        ),
    }
}

/// Emits a `Challenge.lean` file binding `words` and `cost` against `spec` for `lake comparator`.
pub fn emit_challenge_lean(
    spec: &LoweredSpec,
    words: &[u32],
    cost: &LinearCostBound,
) -> Result<String, SpecError> {
    if words.is_empty() {
        return Err(SpecError::InvalidProgram {
            message: "candidate program must contain at least one 32-bit RV64IM word".to_string(),
        });
    }
    if words.len() > MAX_PROGRAM_WORDS {
        return Err(SpecError::InvalidProgram {
            message: format!(
                "candidate program length ({} words) exceeds ABI limit ({MAX_PROGRAM_WORDS} words)",
                words.len()
            ),
        });
    }

    let spec_term = emit_wrela_spec_lean(spec);
    let words_list = words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();

    Ok(format!(
        "import Wrela.Constitution.Bridge\n\n\
def candidateWords : List (BitVec 32) := sorry\n\n\
def candidateCostBound : Wrela.Constitution.LinearCostBound := sorry\n\n\
theorem candidate_words_exact :\n\
    candidateWords = [{words_list}] := sorry\n\n\
theorem candidate_cost_exact :\n\
    candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n\
    Wrela.Constitution.TotalCorrect {spec_term} candidateWords candidateCostBound := sorry\n\n\
theorem candidate_budget_ok :\n\
    Wrela.Constitution.WithinBudget {spec_term} candidateCostBound := sorry\n\n\
theorem spec_non_vacuous :\n\
    Wrela.Constitution.NonVacuous {spec_term} := sorry\n"
    ))
}
