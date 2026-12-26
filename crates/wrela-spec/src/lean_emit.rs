use std::fmt;
use std::fmt::Write;

use crate::ast::SpecError;
use crate::checker::{
    ArithOp, BudgetExpr, CmpOp, DeployBudgetV3Spec, LoweredComposeSpec, LoweredEmitDef,
    LoweredExposedEffect, LoweredExposedHandler, LoweredHandlerDef, LoweredMachineSpec,
    LoweredPickDef, LoweredPureSpec, LoweredRouteEdge, LoweredSpec, LoweredSpecV3,
    LoweredStateUpdate, LoweredV3BinOp, LoweredV3ComposeSpec, LoweredV3CrnRule, LoweredV3CrnSpec,
    LoweredV3DefDecl, LoweredV3Durability, LoweredV3EffectDecl, LoweredV3EnumDecl,
    LoweredV3ExposedHandler, LoweredV3Expr, LoweredV3ExternPort, LoweredV3HandlerDef,
    LoweredV3HyperClause, LoweredV3LValue, LoweredV3MachineSpec, LoweredV3ParamDecl,
    LoweredV3ProtocolSpec, LoweredV3PureSpec, LoweredV3RecoverClause, LoweredV3RelateSpec,
    LoweredV3Roundtrip, LoweredV3RouteEdge, LoweredV3Secrecy, LoweredV3StateDecl, LoweredV3Stmt,
    LoweredV3StreamSpec, LoweredV3StructDecl, LoweredV3Type, LoweredV3UnOp, LoweredV3VarDecl,
    StateFieldMeta, TiePolicy, WExpr, WPred, ceil_div_u128_exact, gcd_u128, nat_log2,
};

/// Maximum RV64IM instruction count between `CODE_BASE` (`0x80000000`) and `START_ADDR` (`0x80000ff0`).
pub const MAX_PROGRAM_WORDS: usize = 1020;

/// Extended v3/v4/v5 maximum RV64IM instruction count matching `Wrela.Constitution.SpecBridge.MAX_V3_CODE_WORDS`.
pub const MAX_V3_PROGRAM_WORDS: usize = MAX_PROGRAM_WORDS;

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

    /// Returns `true` if `self <= other` component-wise on every hardware axis.
    pub const fn le(&self, other: &Self) -> bool {
        self.alu <= other.alu
            && self.mem <= other.mem
            && self.branch <= other.branch
            && self.mul_div <= other.mul_div
    }

    /// Returns `true` if `self <= other` on every axis and strictly `<` on at least one axis.
    pub const fn dominates(&self, other: &Self) -> bool {
        let lt_any = self.alu < other.alu
            || self.mem < other.mem
            || self.branch < other.branch
            || self.mul_div < other.mul_div;
        self.le(other) && lt_any
    }
}

/// Rational / logarithmic / quadratic upper bound on a single RV64IM cost axis,
/// matching `Wrela.Constitution.AxisBound`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AxisBound {
    pub lin_num: u64,
    pub lin_den: u64,
    pub log_mul: u64,
    pub quad_mul: u64,
    pub const_val: u64,
}

impl Default for AxisBound {
    fn default() -> Self {
        Self::zero()
    }
}

impl AxisBound {
    pub const fn zero() -> Self {
        Self {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 0,
        }
    }

    pub const fn linear(per_n: u64, const_val: u64) -> Self {
        Self {
            lin_num: per_n,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val,
        }
    }

    pub const fn constant(const_val: u64) -> Self {
        Self::linear(0, const_val)
    }

    pub const fn is_valid(&self) -> bool {
        self.lin_den >= 1
    }

    /// Evaluates `ceil(lin_num * n / lin_den) + log_mul * natLog2(n) + quad_mul * n^2 + const_val`
    /// exactly in `u128` (never saturating for any valid `n <= MAX_ARRAY_LEN`).
    pub const fn eval_u128(&self, n: u64) -> u128 {
        let lin_part =
            ceil_div_u128_exact((self.lin_num as u128) * (n as u128), self.lin_den as u128);
        let log_part = (self.log_mul as u128).saturating_mul(nat_log2(n) as u128);
        let quad_part = (self.quad_mul as u128)
            .saturating_mul((n as u128).saturating_mul(n as u128));
        lin_part
            .saturating_add(log_part)
            .saturating_add(quad_part)
            .saturating_add(self.const_val as u128)
    }

    /// Evaluates `ceil(lin_num * n / lin_den) + log_mul * natLog2(n) + quad_mul * n^2 + const_val`
    /// using `u128` intermediates and saturating to `u64::MAX`.
    pub const fn eval(&self, n: u64) -> u64 {
        let total = self.eval_u128(n);
        if total > u64::MAX as u128 {
            u64::MAX
        } else {
            total as u64
        }
    }

    /// Reduces `lin_num / lin_den` to lowest terms (with `0 / d -> 0 / 1`).
    pub const fn normalize(self) -> Self {
        if self.lin_num == 0 {
            Self {
                lin_num: 0,
                lin_den: 1,
                log_mul: self.log_mul,
                quad_mul: self.quad_mul,
                const_val: self.const_val,
            }
        } else {
            let den = if self.lin_den == 0 { 1 } else { self.lin_den };
            let g = gcd_u128(self.lin_num as u128, den as u128) as u64;
            Self {
                lin_num: self.lin_num / g,
                lin_den: den / g,
                log_mul: self.log_mul,
                quad_mul: self.quad_mul,
                const_val: self.const_val,
            }
        }
    }

    pub fn to_lean_literal(&self) -> String {
        format!(
            "{{ linNum := {}, linDen := {}, logMul := {}, quadMul := {}, constVal := {} }}",
            self.lin_num, self.lin_den, self.log_mul, self.quad_mul, self.const_val
        )
    }

    pub fn to_named_expr(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if self.quad_mul > 0 {
            parts.push(format!("{}*n^2", self.quad_mul));
        }
        if self.lin_num > 0 {
            if self.lin_den == 1 {
                parts.push(format!("{}*n", self.lin_num));
            } else {
                parts.push(format!("{}/{}*n", self.lin_num, self.lin_den));
            }
        }
        if self.log_mul > 0 {
            parts.push(format!("{}*log2(n)", self.log_mul));
        }
        if self.const_val > 0 || parts.is_empty() {
            parts.push(self.const_val.to_string());
        }
        parts.join("+")
    }
}

/// Unified four-axis monotone RV64IM cost bound matching `Wrela.Constitution.CostBound`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct CostBound {
    pub alu: AxisBound,
    pub mem: AxisBound,
    pub branch: AxisBound,
    pub mul_div: AxisBound,
}

impl CostBound {
    pub const fn zero() -> Self {
        Self {
            alu: AxisBound::zero(),
            mem: AxisBound::zero(),
            branch: AxisBound::zero(),
            mul_div: AxisBound::zero(),
        }
    }

    /// Constructs a purely linear `CostBound` (`lin_den = 1, log_mul = 0, quad_mul = 0`).
    #[allow(clippy::too_many_arguments)]
    pub const fn from_linear(
        alu_per_n: u64,
        alu_const: u64,
        mem_per_n: u64,
        mem_const: u64,
        branch_per_n: u64,
        branch_const: u64,
        mul_div_per_n: u64,
        mul_div_const: u64,
    ) -> Self {
        Self {
            alu: AxisBound::linear(alu_per_n, alu_const),
            mem: AxisBound::linear(mem_per_n, mem_const),
            branch: AxisBound::linear(branch_per_n, branch_const),
            mul_div: AxisBound::linear(mul_div_per_n, mul_div_const),
        }
    }

    pub const fn is_valid(&self) -> bool {
        self.alu.is_valid()
            && self.mem.is_valid()
            && self.branch.is_valid()
            && self.mul_div.is_valid()
    }

    /// Evaluates the four-axis `CostVec` at size parameter `n`.
    pub const fn eval(&self, n: u64) -> CostVec {
        CostVec {
            alu: self.alu.eval(n),
            mem: self.mem.eval(n),
            branch: self.branch.eval(n),
            mul_div: self.mul_div.eval(n),
        }
    }

    /// Exact `u128` total step upper bound across all four hardware classes at size `n`.
    pub const fn total_steps_u128(&self, n: u64) -> u128 {
        self.alu
            .eval_u128(n)
            .saturating_add(self.mem.eval_u128(n))
            .saturating_add(self.branch.eval_u128(n))
            .saturating_add(self.mul_div.eval_u128(n))
    }

    /// Total step upper bound across all four hardware classes at size `n` (saturating to `u64::MAX`).
    pub const fn total_steps(&self, n: u64) -> u64 {
        let total = self.total_steps_u128(n);
        if total > u64::MAX as u128 {
            u64::MAX
        } else {
            total as u64
        }
    }

    const fn le_at_u128(&self, n: u64, other: &Self) -> bool {
        self.alu.eval_u128(n) <= other.alu.eval_u128(n)
            && self.mem.eval_u128(n) <= other.mem.eval_u128(n)
            && self.branch.eval_u128(n) <= other.branch.eval_u128(n)
            && self.mul_div.eval_u128(n) <= other.mul_div.eval_u128(n)
    }

    /// Returns `true` if `self` strictly Pareto-dominates `other` at input size `n`
    /// using exact `u128` arithmetic matching Lean's unbounded `Nat`.
    pub const fn dominates_at(&self, n: u64, other: &Self) -> bool {
        let a_alu = self.alu.eval_u128(n);
        let a_mem = self.mem.eval_u128(n);
        let a_br = self.branch.eval_u128(n);
        let a_md = self.mul_div.eval_u128(n);

        let b_alu = other.alu.eval_u128(n);
        let b_mem = other.mem.eval_u128(n);
        let b_br = other.branch.eval_u128(n);
        let b_md = other.mul_div.eval_u128(n);

        let le_all = a_alu <= b_alu && a_mem <= b_mem && a_br <= b_br && a_md <= b_md;
        let lt_any = a_alu < b_alu || a_mem < b_mem || a_br < b_br || a_md < b_md;
        le_all && lt_any
    }

    /// Returns `true` if `self.eval_u128(n) <= other.eval_u128(n)` for EVERY `n in min_n..=max_n`,
    /// and strictly Pareto-dominates `other` at least at one point in `min_n..=max_n`.
    pub fn dominates_range(&self, min_n: u64, max_n: u64, other: &Self) -> bool {
        if min_n > max_n {
            return false;
        }
        let mut strict = false;
        for n in min_n..=max_n {
            if !self.le_at_u128(n, other) {
                return false;
            }
            if self.dominates_at(n, other) {
                strict = true;
            }
        }
        strict
    }

    /// Returns `true` if `self.eval_u128(n) <= other.eval_u128(n)` for EVERY `n in min_n..=max_n`
    /// AND `self` strictly Pareto-dominates `other` at `rep_n`.
    pub fn dominates_range_with_rep(
        &self,
        min_n: u64,
        max_n: u64,
        rep_n: u64,
        other: &Self,
    ) -> bool {
        if min_n > max_n {
            return false;
        }
        for n in min_n..=max_n {
            if !self.le_at_u128(n, other) {
                return false;
            }
        }
        self.dominates_at(rep_n, other)
    }

    /// Checks whether this `CostBound` is valid and stays within `spec.budget_expr()` across `spec.size_range()`
    /// using exact `u128` arithmetic matching Lean's unbounded `Nat`.
    pub fn within_budget(&self, spec: &LoweredSpec) -> bool {
        if !self.is_valid() {
            return false;
        }
        let budget = spec.budget_expr();
        if !budget.is_valid() || budget.is_zero() {
            return false;
        }
        let (min_n, max_n) = spec.size_range();
        for n in min_n..=max_n {
            if self.total_steps_u128(n) > budget.eval_u128(n) {
                return false;
            }
        }
        true
    }

    /// Parses a `CostBound` from any of the three `wrela/GRAMMAR.md` formats:
    /// 1. 8-field linear shorthand CSV (`a1,a0,m1,m0,b1,b0,md1,md0`).
    /// 2. 20-field full CSV (`alu_num,alu_den,alu_log,alu_quad,alu_const,...`).
    /// 3. Named syntax (`alu=3/2*n+4,mem=1*n+0,branch=12*log2(n)+4,mul_div=0`).
    pub fn parse(input: &str) -> Result<Self, SpecError> {
        let trimmed = input.trim();
        if trimmed.is_empty() {
            return Err(SpecError::InvalidCostBound {
                message: "empty cost bound string".to_string(),
            });
        }
        if trimmed.contains('=') {
            Self::parse_named(trimmed)
        } else {
            Self::parse_csv(trimmed)
        }
    }

    fn parse_csv(csv: &str) -> Result<Self, SpecError> {
        let fields: Vec<&str> = csv.split(',').map(str::trim).collect();
        match fields.len() {
            8 => {
                let mut vals = [0u64; 8];
                for (i, field) in fields.iter().enumerate() {
                    vals[i] = parse_u64_coeff(field, &format!("CSV field {i}"))?;
                }
                Ok(Self::from_linear(
                    vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7],
                ))
            }
            20 => {
                let mut vals = [0u64; 20];
                for (i, field) in fields.iter().enumerate() {
                    vals[i] = parse_u64_coeff(field, &format!("CSV field {i}"))?;
                }
                let make_axis = |base: usize, name: &str| -> Result<AxisBound, SpecError> {
                    if vals[base + 1] == 0 {
                        return Err(SpecError::InvalidCostBound {
                            message: format!("axis '{name}' linear denominator must be >= 1"),
                        });
                    }
                    Ok(AxisBound {
                        lin_num: vals[base],
                        lin_den: vals[base + 1],
                        log_mul: vals[base + 2],
                        quad_mul: vals[base + 3],
                        const_val: vals[base + 4],
                    })
                };
                Ok(Self {
                    alu: make_axis(0, "alu")?,
                    mem: make_axis(5, "mem")?,
                    branch: make_axis(10, "branch")?,
                    mul_div: make_axis(15, "mul_div")?,
                })
            }
            other => Err(SpecError::InvalidCostBound {
                message: format!(
                    "expected 8-field linear CSV, 20-field full CSV, or named syntax (alu=...,mem=...), found {other} comma-separated fields"
                ),
            }),
        }
    }

    fn parse_named(input: &str) -> Result<Self, SpecError> {
        let mut alu: Option<AxisBound> = None;
        let mut mem: Option<AxisBound> = None;
        let mut branch: Option<AxisBound> = None;
        let mut mul_div: Option<AxisBound> = None;

        for entry in input.split(',') {
            let entry = entry.trim();
            if entry.is_empty() {
                return Err(SpecError::InvalidCostBound {
                    message: "empty entry in named cost bound".to_string(),
                });
            }
            let Some((key, expr)) = entry.split_once('=') else {
                return Err(SpecError::InvalidCostBound {
                    message: format!("expected 'axis=expr', found '{entry}'"),
                });
            };
            let key = key.trim();
            let axis_val = parse_named_axis_expr(expr.trim())?;
            let slot = match key {
                "alu" => &mut alu,
                "mem" => &mut mem,
                "branch" => &mut branch,
                "mul_div" | "mulDiv" => &mut mul_div,
                _ => {
                    return Err(SpecError::InvalidCostBound {
                        message: format!(
                            "unknown cost axis '{key}'; expected 'alu', 'mem', 'branch', or 'mul_div'"
                        ),
                    });
                }
            };
            if slot.is_some() {
                return Err(SpecError::InvalidCostBound {
                    message: format!("duplicate cost axis '{key}'"),
                });
            }
            *slot = Some(axis_val);
        }

        Ok(Self {
            alu: alu.unwrap_or_else(AxisBound::zero),
            mem: mem.unwrap_or_else(AxisBound::zero),
            branch: branch.unwrap_or_else(AxisBound::zero),
            mul_div: mul_div.unwrap_or_else(AxisBound::zero),
        })
    }

    /// Formats all 20 coefficients as canonical comma-separated decimal values:
    /// `alu_num,alu_den,alu_log,alu_quad,alu_const,mem_...,branch_...,mul_div_...`.
    pub fn to_csv(&self) -> String {
        format!(
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            self.alu.lin_num,
            self.alu.lin_den,
            self.alu.log_mul,
            self.alu.quad_mul,
            self.alu.const_val,
            self.mem.lin_num,
            self.mem.lin_den,
            self.mem.log_mul,
            self.mem.quad_mul,
            self.mem.const_val,
            self.branch.lin_num,
            self.branch.lin_den,
            self.branch.log_mul,
            self.branch.quad_mul,
            self.branch.const_val,
            self.mul_div.lin_num,
            self.mul_div.lin_den,
            self.mul_div.log_mul,
            self.mul_div.quad_mul,
            self.mul_div.const_val,
        )
    }

    /// Formats this bound in human-readable named syntax (which round-trips through `CostBound::parse`).
    pub fn to_named_string(&self) -> String {
        format!(
            "alu={},mem={},branch={},mul_div={}",
            self.alu.to_named_expr(),
            self.mem.to_named_expr(),
            self.branch.to_named_expr(),
            self.mul_div.to_named_expr(),
        )
    }

    /// Renders this bound as a Lean 4 structure literal for `Wrela.Constitution.CostBound`.
    pub fn to_lean_literal(&self) -> String {
        format!(
            "{{ alu := {}, mem := {}, branch := {}, mulDiv := {} }}",
            self.alu.to_lean_literal(),
            self.mem.to_lean_literal(),
            self.branch.to_lean_literal(),
            self.mul_div.to_lean_literal(),
        )
    }
}

impl fmt::Display for CostBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_csv())
    }
}

fn is_log2_n_token(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("log2") else {
        return false;
    };
    let rest = rest.trim_start();
    let Some(inner) = rest.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
        return false;
    };
    inner.trim() == "n"
}

fn parse_named_axis_expr(expr: &str) -> Result<AxisBound, SpecError> {
    if expr.is_empty() {
        return Err(SpecError::InvalidCostBound {
            message: "empty axis cost expression".to_string(),
        });
    }
    let mut lin_num: u128 = 0;
    let mut lin_den: u128 = 1;
    let mut log_mul: u64 = 0;
    let mut quad_mul: u64 = 0;
    let mut const_val: u64 = 0;

    for raw_term in expr.split('+') {
        let term = raw_term.trim();
        if term.is_empty() {
            return Err(SpecError::InvalidCostBound {
                message: format!("empty term in axis expression '{expr}'"),
            });
        }
        let factors: Vec<&str> = term.split('*').map(str::trim).collect();
        if factors.iter().any(|f| f.is_empty()) {
            return Err(SpecError::InvalidCostBound {
                message: format!("empty factor in axis term '{term}'"),
            });
        }
        match factors.as_slice() {
            [f0] => {
                if *f0 == "n" {
                    add_rational_linear(&mut lin_num, &mut lin_den, 1, 1)?;
                } else if *f0 == "n^2" {
                    quad_mul = quad_mul.checked_add(1).ok_or_else(|| SpecError::InvalidCostBound {
                        message: "quadratic cost coefficient overflow".to_string(),
                    })?;
                } else if is_log2_n_token(f0) {
                    log_mul = log_mul.checked_add(1).ok_or_else(|| SpecError::InvalidCostBound {
                        message: "logarithmic cost coefficient overflow".to_string(),
                    })?;
                } else {
                    let c = parse_u64_coeff(f0, "constant")?;
                    const_val = const_val.checked_add(c).ok_or_else(|| {
                        SpecError::InvalidCostBound {
                            message: "constant cost term overflow".to_string(),
                        }
                    })?;
                }
            }
            ["n", "n"] => {
                quad_mul = quad_mul.checked_add(1).ok_or_else(|| SpecError::InvalidCostBound {
                    message: "quadratic cost coefficient overflow".to_string(),
                })?;
            }
            [coeff_s, "n^2"] => {
                let c = parse_u64_coeff(coeff_s, "quadratic")?;
                quad_mul = quad_mul.checked_add(c).ok_or_else(|| SpecError::InvalidCostBound {
                    message: "quadratic cost coefficient overflow".to_string(),
                })?;
            }
            [coeff_s, rhs] if is_log2_n_token(rhs) => {
                let c = parse_u64_coeff(coeff_s, "logarithmic")?;
                log_mul = log_mul.checked_add(c).ok_or_else(|| SpecError::InvalidCostBound {
                    message: "logarithmic cost coefficient overflow".to_string(),
                })?;
            }
            [coeff_s, "n"] => {
                if let Some((num_s, den_s)) = coeff_s.split_once('/') {
                    let num = parse_u64_coeff(num_s.trim(), "linear numerator")?;
                    let den = parse_u64_coeff(den_s.trim(), "linear denominator")?;
                    if den == 0 {
                        return Err(SpecError::InvalidCostBound {
                            message: "linear denominator must be >= 1".to_string(),
                        });
                    }
                    add_rational_linear(&mut lin_num, &mut lin_den, num, den)?;
                } else {
                    let num = parse_u64_coeff(coeff_s, "linear")?;
                    add_rational_linear(&mut lin_num, &mut lin_den, num, 1)?;
                }
            }
            [coeff_s, "n", "n"] => {
                let c = parse_u64_coeff(coeff_s, "quadratic")?;
                quad_mul = quad_mul.checked_add(c).ok_or_else(|| SpecError::InvalidCostBound {
                    message: "quadratic cost coefficient overflow".to_string(),
                })?;
            }
            _ => {
                return Err(SpecError::InvalidCostBound {
                    message: format!("invalid axis cost term '{term}'"),
                });
            }
        }
    }

    if lin_num > u64::MAX as u128 || lin_den > u64::MAX as u128 {
        return Err(SpecError::InvalidCostBound {
            message: "normalized rational linear cost coefficient exceeds U64".to_string(),
        });
    }

    Ok(AxisBound {
        lin_num: lin_num as u64,
        lin_den: lin_den as u64,
        log_mul,
        quad_mul,
        const_val,
    }
    .normalize())
}

fn parse_u64_coeff(s: &str, label: &str) -> Result<u64, SpecError> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(SpecError::InvalidCostBound {
            message: format!("invalid {label} coefficient '{s}': expected unsigned decimal digits"),
        });
    }
    s.parse::<u64>().map_err(|e| SpecError::InvalidCostBound {
        message: format!("invalid {label} coefficient '{s}': {e}"),
    })
}

fn add_rational_linear(
    lin_num: &mut u128,
    lin_den: &mut u128,
    num: u64,
    den: u64,
) -> Result<(), SpecError> {
    if num == 0 {
        return Ok(());
    }
    let a = lin_num
        .checked_mul(den as u128)
        .ok_or_else(|| SpecError::InvalidCostBound {
            message: "linear rational numerator overflow".to_string(),
        })?;
    let b = (num as u128)
        .checked_mul(*lin_den)
        .ok_or_else(|| SpecError::InvalidCostBound {
            message: "linear rational numerator overflow".to_string(),
        })?;
    let new_num = a.checked_add(b).ok_or_else(|| SpecError::InvalidCostBound {
        message: "linear rational numerator overflow".to_string(),
    })?;
    let new_den = lin_den
        .checked_mul(den as u128)
        .ok_or_else(|| SpecError::InvalidCostBound {
            message: "linear rational denominator overflow".to_string(),
        })?;
    let g = gcd_u128(new_num, new_den);
    *lin_num = new_num / g;
    *lin_den = new_den / g;
    Ok(())
}

// ---------------------------------------------------------------------------
// Unified Open-World Lean 4.37.1 Emitter (`Wrela.Semantics.WrelaSpec`)
// ---------------------------------------------------------------------------

fn arith_op_lean(op: ArithOp) -> &'static str {
    match op {
        ArithOp::Add => "Wrela.Semantics.ArithOp.add",
        ArithOp::Sub => "Wrela.Semantics.ArithOp.sub",
        ArithOp::Mul => "Wrela.Semantics.ArithOp.mul",
        ArithOp::Div => "Wrela.Semantics.ArithOp.div",
        ArithOp::Mod => "Wrela.Semantics.ArithOp.mod",
        ArithOp::BitAnd => "Wrela.Semantics.ArithOp.bitAnd",
        ArithOp::BitOr => "Wrela.Semantics.ArithOp.bitOr",
        ArithOp::BitXor => "Wrela.Semantics.ArithOp.bitXor",
        ArithOp::Shl => "Wrela.Semantics.ArithOp.shl",
        ArithOp::Shr => "Wrela.Semantics.ArithOp.shr",
        ArithOp::Min => "Wrela.Semantics.ArithOp.min",
        ArithOp::Max => "Wrela.Semantics.ArithOp.max",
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

fn emit_u64_lit(out: &mut String, v: u64) {
    let _ = write!(out, "{v}#64");
}

fn emit_wexpr(out: &mut String, expr: &WExpr) {
    match expr {
        WExpr::Lit(v) => {
            out.push_str("(Wrela.Semantics.WExpr.lit ");
            emit_u64_lit(out, *v);
            out.push(')');
        }
        WExpr::Scalar(idx) => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.scalar {idx})");
        }
        WExpr::ArrLen(idx) => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.arrLen {idx})");
        }
        WExpr::ArrElem { arr_idx, idx } => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.arrElem {arr_idx} ");
            emit_wexpr(out, idx);
            out.push(')');
        }
        WExpr::OutWord(idx) => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.outWord {idx})");
        }
        WExpr::State { field_idx, idx } => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.state {field_idx} ");
            emit_wexpr(out, idx);
            out.push(')');
        }
        WExpr::OldState { field_idx, idx } => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.oldState {field_idx} ");
            emit_wexpr(out, idx);
            out.push(')');
        }
        WExpr::BVar(depth) => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.bvar {depth})");
        }
        WExpr::BinOp { op, lhs, rhs } => {
            let _ = write!(out, "(Wrela.Semantics.WExpr.binOp {} ", arith_op_lean(*op));
            emit_wexpr(out, lhs);
            out.push(' ');
            emit_wexpr(out, rhs);
            out.push(')');
        }
        WExpr::Bit { word, bit_idx } => {
            out.push_str("(Wrela.Semantics.WExpr.bit ");
            emit_wexpr(out, word);
            out.push(' ');
            emit_wexpr(out, bit_idx);
            out.push(')');
        }
        WExpr::SetBit { word, bit_idx } => {
            out.push_str("(Wrela.Semantics.WExpr.setBit ");
            emit_wexpr(out, word);
            out.push(' ');
            emit_wexpr(out, bit_idx);
            out.push(')');
        }
        WExpr::ClearBit { word, bit_idx } => {
            out.push_str("(Wrela.Semantics.WExpr.clearBit ");
            emit_wexpr(out, word);
            out.push(' ');
            emit_wexpr(out, bit_idx);
            out.push(')');
        }
        WExpr::Popcount(word) => {
            out.push_str("(Wrela.Semantics.WExpr.popcount ");
            emit_wexpr(out, word);
            out.push(')');
        }
        WExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            out.push_str("(Wrela.Semantics.WExpr.ite ");
            emit_wpred(out, cond);
            out.push(' ');
            emit_wexpr(out, then_expr);
            out.push(' ');
            emit_wexpr(out, else_expr);
            out.push(')');
        }
        WExpr::LetIn { val, body } => {
            out.push_str("(Wrela.Semantics.WExpr.letIn ");
            emit_wexpr(out, val);
            out.push(' ');
            emit_wexpr(out, body);
            out.push(')');
        }
        WExpr::SumRange { lo, hi, body } => {
            out.push_str("(Wrela.Semantics.WExpr.sumRange ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wexpr(out, body);
            out.push(')');
        }
        WExpr::CountRange { lo, hi, body } => {
            out.push_str("(Wrela.Semantics.WExpr.countRange ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wpred(out, body);
            out.push(')');
        }
    }
}

fn emit_wpred(out: &mut String, pred: &WPred) {
    match pred {
        WPred::Tt => out.push_str("Wrela.Semantics.WPred.tt"),
        WPred::Ff => out.push_str("Wrela.Semantics.WPred.ff"),
        WPred::Cmp { op, lhs, rhs } => {
            let _ = write!(out, "(Wrela.Semantics.WPred.cmp {} ", cmp_op_lean(*op));
            emit_wexpr(out, lhs);
            out.push(' ');
            emit_wexpr(out, rhs);
            out.push(')');
        }
        WPred::Not(p) => {
            out.push_str("(Wrela.Semantics.WPred.not ");
            emit_wpred(out, p);
            out.push(')');
        }
        WPred::And(p, q) => {
            out.push_str("(Wrela.Semantics.WPred.and ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::Or(p, q) => {
            out.push_str("(Wrela.Semantics.WPred.or ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::Imp(p, q) => {
            out.push_str("(Wrela.Semantics.WPred.imp ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::Iff(p, q) => {
            out.push_str("(Wrela.Semantics.WPred.iff ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::ForallR { lo, hi, body } => {
            out.push_str("(Wrela.Semantics.WPred.forallR ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wpred(out, body);
            out.push(')');
        }
        WPred::ExistsR { lo, hi, body } => {
            out.push_str("(Wrela.Semantics.WPred.existsR ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wpred(out, body);
            out.push(')');
        }
        WPred::LetIn { val, body } => {
            out.push_str("(Wrela.Semantics.WPred.letIn ");
            emit_wexpr(out, val);
            out.push(' ');
            emit_wpred(out, body);
            out.push(')');
        }
    }
}

fn emit_list<T>(out: &mut String, items: &[T], mut f: impl FnMut(&mut String, &T)) {
    out.push('[');
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        f(out, item);
    }
    out.push(']');
}

fn emit_budget_expr(out: &mut String, budget: BudgetExpr) {
    let _ = write!(
        out,
        "{{ linNum := {}, linDen := {}, logMul := {}, quadMul := {}, constVal := {} }}",
        budget.lin_num, budget.lin_den, budget.log_mul, budget.quad_mul, budget.const_val
    );
}

fn emit_pure_def(out: &mut String, spec: &LoweredPureSpec) {
    out.push_str("{ arrayBounds := ");
    emit_list(out, &spec.array_bounds, |o, &(min_len, max_len)| {
        let _ = write!(o, "{{ minLen := {min_len}, maxLen := {max_len} }}");
    });
    let _ = write!(
        out,
        ", scalarCount := {}, outWords := {}, outIsArray := {}, requires := ",
        spec.scalar_count,
        spec.out_words,
        if spec.out_is_array { "true" } else { "false" }
    );
    emit_list(out, &spec.requires, emit_wpred);
    out.push_str(", ensures := ");
    emit_list(out, &spec.ensures, emit_wpred);
    let _ = write!(out, ", tie := {}, budget := ", tie_policy_lean(spec.tie));
    emit_budget_expr(out, spec.budget);
    out.push_str(" }");
}

fn emit_state_field_spec(out: &mut String, f: &StateFieldMeta) {
    let durable_str = if f.durability == crate::ast::Durability::Durable {
        "true"
    } else {
        "false"
    };
    let _ = write!(
        out,
        "{{ wordCount := {}, durable := {durable_str}, initWords := ",
        f.word_count
    );
    if let Some(words) = f.explicit_init_words() {
        out.push_str("some ");
        emit_list(out, words, |o, &w| emit_u64_lit(o, w));
    } else {
        out.push_str("none");
    }
    out.push_str(" }");
}

fn emit_pick_def(out: &mut String, pk: &LoweredPickDef) {
    out.push_str("{ lo := ");
    emit_wexpr(out, &pk.lo);
    out.push_str(", hi := ");
    emit_wexpr(out, &pk.hi);
    out.push_str(", pred := ");
    emit_wpred(out, &pk.pred);
    let _ = write!(out, ", tie := {} }}", tie_policy_lean(pk.tie));
}

fn emit_state_update(out: &mut String, u: &LoweredStateUpdate) {
    let _ = write!(out, "{{ fieldIdx := {}, elemIdx := ", u.field_idx);
    emit_wexpr(out, &u.elem_idx);
    out.push_str(", value := ");
    emit_wexpr(out, &u.value);
    out.push_str(" }");
}

fn emit_emit_def(out: &mut String, e: &LoweredEmitDef) {
    let _ = write!(out, "{{ tag := {}, args := ", e.tag);
    emit_list(out, &e.args, emit_wexpr);
    out.push_str(" }");
}

fn emit_handler_def(out: &mut String, h: &LoweredHandlerDef) {
    let _ = write!(
        out,
        "{{ cmdId := {}, argCount := {}, requires := ",
        h.cmd_id, h.arg_count
    );
    emit_list(out, &h.requires, emit_wpred);
    out.push_str(", pick := ");
    if let Some(ref pk) = h.pick {
        out.push_str("some ");
        emit_pick_def(out, pk);
    } else {
        out.push_str("none");
    }
    out.push_str(", postReqs := ");
    emit_list(out, &h.post_reqs, emit_wpred);
    out.push_str(", updates := ");
    emit_list(out, &h.updates, emit_state_update);
    out.push_str(", emits := ");
    emit_list(out, &h.emits, emit_emit_def);
    out.push_str(", reply := ");
    emit_wexpr(out, &h.reply);
    out.push_str(" }");
}

fn emit_machine_def(out: &mut String, spec: &LoweredMachineSpec) {
    out.push_str("{ fields := ");
    emit_list(out, &spec.fields, emit_state_field_spec);
    out.push_str(", invariants := ");
    emit_list(out, &spec.invariants, emit_wpred);
    out.push_str(", effects := ");
    emit_list(out, &spec.effects, |o, e| {
        let _ = write!(o, "{{ tag := {}, arity := {} }}", e.tag, e.arity);
    });
    out.push_str(", handlers := ");
    emit_list(out, &spec.handlers, emit_handler_def);
    let _ = write!(out, ", maxEffects := {}, budget := ", spec.max_effects);
    emit_budget_expr(out, spec.budget);
    out.push_str(" }");
}

fn emit_route_edge(out: &mut String, r: &LoweredRouteEdge) {
    let _ = write!(
        out,
        "{{ srcChild := {}, srcEffTag := {}, dstChild := {}, dstCmdId := {}, argMap := ",
        r.src_child, r.src_eff_tag, r.dst_child, r.dst_cmd_id
    );
    emit_list(out, &r.arg_map, |o, &idx| {
        let _ = write!(o, "{idx}");
    });
    out.push_str(" }");
}

fn emit_exposed_handler(out: &mut String, h: &LoweredExposedHandler) {
    let _ = write!(
        out,
        "{{ cmdId := {}, argCount := {}, dstChild := {}, dstCmdId := {}, argMap := ",
        h.cmd_id, h.arg_count, h.dst_child, h.dst_cmd_id
    );
    emit_list(out, &h.arg_map, |o, &idx| {
        let _ = write!(o, "{idx}");
    });
    out.push_str(" }");
}

fn emit_exposed_effect(out: &mut String, e: &LoweredExposedEffect) {
    let _ = write!(
        out,
        "{{ srcChild := {}, srcEffTag := {}, extTag := {} }}",
        e.src_child, e.src_eff_tag, e.ext_tag
    );
}

fn emit_compose_def(out: &mut String, spec: &LoweredComposeSpec) {
    out.push_str("{ children := ");
    emit_list(out, &spec.children, emit_machine_def);
    out.push_str(", routes := ");
    emit_list(out, &spec.routes, emit_route_edge);
    out.push_str(", exposedHandlers := ");
    emit_list(out, &spec.exposed_handlers, emit_exposed_handler);
    out.push_str(", exposedEffects := ");
    emit_list(out, &spec.exposed_effects, emit_exposed_effect);
    out.push_str(", invariants := ");
    emit_list(out, &spec.invariants, emit_wpred);
    let _ = write!(
        out,
        ", maxHops := {}, maxEffects := {}, budget := ",
        spec.max_hops, spec.max_effects
    );
    emit_budget_expr(out, spec.budget);
    out.push_str(" }");
}

/// Emits the canonical parenthesized `Wrela.Semantics.WrelaSpec` constructor term matching
/// `Wrela/Semantics.lean`.
pub fn emit_wrela_spec_lean(spec: &LoweredSpec) -> String {
    let mut out = String::new();
    match spec {
        LoweredSpec::Pure(p) => {
            out.push_str("(Wrela.Semantics.WrelaSpec.pure ");
            emit_pure_def(&mut out, p);
            out.push(')');
        }
        LoweredSpec::Machine(m) => {
            out.push_str("(Wrela.Semantics.WrelaSpec.machine ");
            emit_machine_def(&mut out, m);
            out.push(')');
        }
        LoweredSpec::Compose(c) => {
            out.push_str("(Wrela.Semantics.WrelaSpec.compose ");
            emit_compose_def(&mut out, c);
            out.push(')');
        }
    }
    out
}

/// Emits a `Challenge.lean` file binding `words` and `cost` against `spec` for `lake comparator`.
pub fn emit_challenge_lean(
    spec: &LoweredSpec,
    words: &[u32],
    cost: &CostBound,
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
    if !cost.is_valid() {
        return Err(SpecError::InvalidCostBound {
            message: "every axis of CostBound must have linear denominator >= 1".to_string(),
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
def candidateCostBound : Wrela.Constitution.CostBound := sorry\n\n\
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

/// Encodes a `CostBound` as 20 `U64` words matching `Wrela.Constitution.decodeCostBoundWire`:
/// `(alu, mem, branch, mul_div)` with `(lin_num, lin_den, log_mul, quad_mul, const_val)` per axis.
pub fn encode_cost_bound_wire(cost: &CostBound) -> Result<[u64; 20], SpecError> {
    if !cost.is_valid() {
        return Err(SpecError::InvalidCostBound {
            message: "every axis of CostBound must have linear denominator >= 1".to_string(),
        });
    }
    Ok([
        cost.alu.lin_num,
        cost.alu.lin_den,
        cost.alu.log_mul,
        cost.alu.quad_mul,
        cost.alu.const_val,
        cost.mem.lin_num,
        cost.mem.lin_den,
        cost.mem.log_mul,
        cost.mem.quad_mul,
        cost.mem.const_val,
        cost.branch.lin_num,
        cost.branch.lin_den,
        cost.branch.log_mul,
        cost.branch.quad_mul,
        cost.branch.const_val,
        cost.mul_div.lin_num,
        cost.mul_div.lin_den,
        cost.mul_div.log_mul,
        cost.mul_div.quad_mul,
        cost.mul_div.const_val,
    ])
}

/// Encodes a `LoweredSpec` into the canonical tag-length-value `U64` wire stream matching
/// `Wrela.Constitution.decodeSpecWire`.
pub fn encode_spec_wire(spec: &LoweredSpec) -> Vec<u64> {
    let mut out = Vec::new();
    match spec {
        LoweredSpec::Pure(p) => {
            out.push(0);
            encode_pure_def_wire(&mut out, p);
        }
        LoweredSpec::Machine(m) => {
            out.push(1);
            encode_machine_def_wire(&mut out, m);
        }
        LoweredSpec::Compose(c) => {
            out.push(2);
            encode_compose_def_wire(&mut out, c);
        }
    }
    out
}

const fn cmp_op_wire(op: CmpOp) -> u64 {
    match op {
        CmpOp::Eq => 0,
        CmpOp::Ne => 1,
        CmpOp::Lt => 2,
        CmpOp::Le => 3,
        CmpOp::Gt => 4,
        CmpOp::Ge => 5,
    }
}

const fn tie_policy_wire(tie: TiePolicy) -> u64 {
    match tie {
        TiePolicy::Any => 0,
        TiePolicy::Smallest => 1,
        TiePolicy::Largest => 2,
    }
}

const fn arith_op_wire(op: ArithOp) -> u64 {
    match op {
        ArithOp::Add => 0,
        ArithOp::Sub => 1,
        ArithOp::Mul => 2,
        ArithOp::Div => 3,
        ArithOp::Mod => 4,
        ArithOp::BitAnd => 5,
        ArithOp::BitOr => 6,
        ArithOp::BitXor => 7,
        ArithOp::Shl => 8,
        ArithOp::Shr => 9,
        ArithOp::Min => 10,
        ArithOp::Max => 11,
    }
}

fn encode_budget_expr_wire(out: &mut Vec<u64>, b: BudgetExpr) {
    out.extend_from_slice(&[b.lin_num, b.lin_den, b.log_mul, b.quad_mul, b.const_val]);
}

fn encode_wexpr_wire(out: &mut Vec<u64>, expr: &WExpr) {
    match expr {
        WExpr::Lit(v) => {
            out.push(0);
            out.push(*v);
        }
        WExpr::Scalar(i) => {
            out.push(1);
            out.push(*i as u64);
        }
        WExpr::ArrLen(i) => {
            out.push(2);
            out.push(*i as u64);
        }
        WExpr::ArrElem { arr_idx, idx } => {
            out.push(3);
            out.push(*arr_idx as u64);
            encode_wexpr_wire(out, idx);
        }
        WExpr::OutWord(i) => {
            out.push(4);
            out.push(*i as u64);
        }
        WExpr::State { field_idx, idx } => {
            out.push(5);
            out.push(*field_idx as u64);
            encode_wexpr_wire(out, idx);
        }
        WExpr::OldState { field_idx, idx } => {
            out.push(6);
            out.push(*field_idx as u64);
            encode_wexpr_wire(out, idx);
        }
        WExpr::BVar(d) => {
            out.push(7);
            out.push(*d as u64);
        }
        WExpr::BinOp { op, lhs, rhs } => {
            out.push(8);
            out.push(arith_op_wire(*op));
            encode_wexpr_wire(out, lhs);
            encode_wexpr_wire(out, rhs);
        }
        WExpr::Bit { word, bit_idx } => {
            out.push(9);
            encode_wexpr_wire(out, word);
            encode_wexpr_wire(out, bit_idx);
        }
        WExpr::SetBit { word, bit_idx } => {
            out.push(10);
            encode_wexpr_wire(out, word);
            encode_wexpr_wire(out, bit_idx);
        }
        WExpr::ClearBit { word, bit_idx } => {
            out.push(11);
            encode_wexpr_wire(out, word);
            encode_wexpr_wire(out, bit_idx);
        }
        WExpr::Popcount(w) => {
            out.push(12);
            encode_wexpr_wire(out, w);
        }
        WExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            out.push(13);
            encode_wpred_wire(out, cond);
            encode_wexpr_wire(out, then_expr);
            encode_wexpr_wire(out, else_expr);
        }
        WExpr::LetIn { val, body } => {
            out.push(14);
            encode_wexpr_wire(out, val);
            encode_wexpr_wire(out, body);
        }
        WExpr::SumRange { lo, hi, body } => {
            out.push(15);
            encode_wexpr_wire(out, lo);
            encode_wexpr_wire(out, hi);
            encode_wexpr_wire(out, body);
        }
        WExpr::CountRange { lo, hi, body } => {
            out.push(16);
            encode_wexpr_wire(out, lo);
            encode_wexpr_wire(out, hi);
            encode_wpred_wire(out, body);
        }
    }
}

fn encode_wpred_wire(out: &mut Vec<u64>, pred: &WPred) {
    match pred {
        WPred::Tt => out.push(0),
        WPred::Ff => out.push(1),
        WPred::Cmp { op, lhs, rhs } => {
            out.push(2);
            out.push(cmp_op_wire(*op));
            encode_wexpr_wire(out, lhs);
            encode_wexpr_wire(out, rhs);
        }
        WPred::Not(p) => {
            out.push(3);
            encode_wpred_wire(out, p);
        }
        WPred::And(p, q) => {
            out.push(4);
            encode_wpred_wire(out, p);
            encode_wpred_wire(out, q);
        }
        WPred::Or(p, q) => {
            out.push(5);
            encode_wpred_wire(out, p);
            encode_wpred_wire(out, q);
        }
        WPred::Imp(p, q) => {
            out.push(6);
            encode_wpred_wire(out, p);
            encode_wpred_wire(out, q);
        }
        WPred::Iff(p, q) => {
            out.push(7);
            encode_wpred_wire(out, p);
            encode_wpred_wire(out, q);
        }
        WPred::ForallR { lo, hi, body } => {
            out.push(8);
            encode_wexpr_wire(out, lo);
            encode_wexpr_wire(out, hi);
            encode_wpred_wire(out, body);
        }
        WPred::ExistsR { lo, hi, body } => {
            out.push(9);
            encode_wexpr_wire(out, lo);
            encode_wexpr_wire(out, hi);
            encode_wpred_wire(out, body);
        }
        WPred::LetIn { val, body } => {
            out.push(10);
            encode_wexpr_wire(out, val);
            encode_wpred_wire(out, body);
        }
    }
}

fn encode_pure_def_wire(out: &mut Vec<u64>, p: &LoweredPureSpec) {
    out.push(p.array_bounds.len() as u64);
    for &(lo, hi) in &p.array_bounds {
        out.push(lo);
        out.push(hi);
    }
    out.push(p.scalar_count as u64);
    out.push(p.out_words as u64);
    out.push(u64::from(p.out_is_array));
    out.push(p.requires.len() as u64);
    for r in &p.requires {
        encode_wpred_wire(out, r);
    }
    out.push(p.ensures.len() as u64);
    for e in &p.ensures {
        encode_wpred_wire(out, e);
    }
    out.push(tie_policy_wire(p.tie));
    encode_budget_expr_wire(out, p.budget);
}

fn encode_machine_def_wire(out: &mut Vec<u64>, m: &LoweredMachineSpec) {
    out.push(m.fields.len() as u64);
    for f in &m.fields {
        out.push(f.word_count as u64);
        out.push(u64::from(f.durability == crate::ast::Durability::Durable));
        if let Some(words) = f.explicit_init_words() {
            out.push(1);
            out.push(words.len() as u64);
            out.extend_from_slice(words);
        } else {
            out.push(0);
        }
    }
    out.push(m.invariants.len() as u64);
    for inv in &m.invariants {
        encode_wpred_wire(out, inv);
    }
    out.push(m.effects.len() as u64);
    for e in &m.effects {
        out.push(e.tag);
        out.push(e.arity as u64);
    }
    out.push(m.handlers.len() as u64);
    for h in &m.handlers {
        out.push(h.cmd_id);
        out.push(h.arg_count as u64);
        out.push(h.requires.len() as u64);
        for r in &h.requires {
            encode_wpred_wire(out, r);
        }
        if let Some(ref pk) = h.pick {
            out.push(1);
            encode_wexpr_wire(out, &pk.lo);
            encode_wexpr_wire(out, &pk.hi);
            encode_wpred_wire(out, &pk.pred);
            out.push(tie_policy_wire(pk.tie));
        } else {
            out.push(0);
        }
        out.push(h.post_reqs.len() as u64);
        for pr in &h.post_reqs {
            encode_wpred_wire(out, pr);
        }
        out.push(h.updates.len() as u64);
        for u in &h.updates {
            out.push(u.field_idx as u64);
            encode_wexpr_wire(out, &u.elem_idx);
            encode_wexpr_wire(out, &u.value);
        }
        out.push(h.emits.len() as u64);
        for em in &h.emits {
            out.push(em.tag);
            out.push(em.args.len() as u64);
            for a in &em.args {
                encode_wexpr_wire(out, a);
            }
        }
        encode_wexpr_wire(out, &h.reply);
    }
    out.push(m.max_effects);
    encode_budget_expr_wire(out, m.budget);
}

fn encode_compose_def_wire(out: &mut Vec<u64>, c: &LoweredComposeSpec) {
    out.push(c.children.len() as u64);
    for child in &c.children {
        encode_machine_def_wire(out, child);
    }
    out.push(c.routes.len() as u64);
    for r in &c.routes {
        out.push(r.src_child as u64);
        out.push(r.src_eff_tag);
        out.push(r.dst_child as u64);
        out.push(r.dst_cmd_id);
        out.push(r.arg_map.len() as u64);
        for &idx in &r.arg_map {
            out.push(idx as u64);
        }
    }
    out.push(c.exposed_handlers.len() as u64);
    for eh in &c.exposed_handlers {
        out.push(eh.cmd_id);
        out.push(eh.arg_count as u64);
        out.push(eh.dst_child as u64);
        out.push(eh.dst_cmd_id);
        out.push(eh.arg_map.len() as u64);
        for &idx in &eh.arg_map {
            out.push(idx as u64);
        }
    }
    out.push(c.exposed_effects.len() as u64);
    for ee in &c.exposed_effects {
        out.push(ee.src_child as u64);
        out.push(ee.src_eff_tag);
        out.push(ee.ext_tag);
    }
    out.push(c.invariants.len() as u64);
    for inv in &c.invariants {
        encode_wpred_wire(out, inv);
    }
    out.push(c.max_hops);
    out.push(c.max_effects);
    encode_budget_expr_wire(out, c.budget);
}

// ---------------------------------------------------------------------------
// Split v3/v4/v5 Wire Encoders (`encode_behavior_wire` vs `encode_deploy_wire`)
// ---------------------------------------------------------------------------

use crate::ast::{
    BudgetClause, DeadlineClause, DeployBlock, DeployMetricValue, SpecFile, TargetOptValue,
    TopItem, WithinStepsBound,
};
use crate::canonical::{canonical_budget_expr_string, canonical_expr_string};
use crate::checker::{ExtendedSpecKind, SpecV3Metadata, target_wire_id};
use crate::sha256::sha256;

fn hash_str_u64(s: &str) -> u64 {
    let d = sha256(s.as_bytes());
    let b = d.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

/// Encodes ONLY behavioral semantics (`BehaviorWire` tags `3..8` + `9` for standalone `vocab`),
/// strictly excluding ALL `budget`, numeric `within B steps`, and `deploy` fields so that
/// `BehaviorId` and Core #8 `Spec<L>` are structurally invariant under deployment changes.
pub fn encode_behavior_wire(
    canonical_behavior: &str,
    v3_meta: &SpecV3Metadata,
) -> Vec<u64> {
    let mut out = Vec::new();
    let tag: u64 = match v3_meta.spec_kind {
        ExtendedSpecKind::Pure => 3,
        ExtendedSpecKind::Machine | ExtendedSpecKind::Protocol => 4,
        ExtendedSpecKind::Stream => 5,
        ExtendedSpecKind::Relate => 6,
        ExtendedSpecKind::Compose | ExtendedSpecKind::AsyncCompose => 7,
        ExtendedSpecKind::Crn => 8,
        ExtendedSpecKind::Vocab => 9,
    };
    out.push(tag);
    out.push(v3_meta.stratification_level);
    out.push(u64::from(v3_meta.productive_stream));
    out.push(v3_meta.recover_steps.unwrap_or(0));
    out.push(u64::from(v3_meta.has_hyperproperty));
    out.push(u64::from(v3_meta.has_persist_barrier));
    out.push(u64::from(v3_meta.has_ode));

    out.push(v3_meta.secret_fields.len() as u64);
    for sf in &v3_meta.secret_fields {
        out.push(hash_str_u64(sf));
    }
    out.push(v3_meta.linear_types.len() as u64);
    for lt in &v3_meta.linear_types {
        out.push(hash_str_u64(lt));
    }
    out.push(v3_meta.extern_ports.len() as u64);
    for ep in &v3_meta.extern_ports {
        out.push(hash_str_u64(&ep.name));
        out.push(ep.assumptions.len() as u64);
    }

    // Length-prefixed canonical behavioral payload packed into little-endian U64 words.
    let bytes = canonical_behavior.as_bytes();
    out.push(bytes.len() as u64);
    for chunk in bytes.chunks(8) {
        let mut buf = [0u8; 8];
        buf[..chunk.len()].copy_from_slice(chunk);
        out.push(u64::from_le_bytes(buf));
    }
    out
}

/// Encodes ALL deployment, resource-bound, numeric `within B steps`, hardware target,
/// SLA, critic, topology, and telemetry clauses using `DeployWire` tags `0..14`
/// (`docs/V3_V4_GRAMMAR_SPEC.md` §6.5) — strictly outside `BehaviorId`, hashed only into `DeployId`.
pub fn encode_deploy_wire(
    file: &SpecFile,
    lowered: &LoweredSpec,
    v3_meta: &SpecV3Metadata,
) -> Vec<u64> {
    let mut out = Vec::new();

    // Tag 0: normalized step budget
    out.push(0);
    encode_budget_expr_wire(&mut out, lowered.budget_expr().normalize());

    // Tag 1: max effects
    out.push(1);
    out.push(lowered.max_effects());

    // Tag 13: single canonical self-framing schema for numeric stream `within B steps`
    // (strictly in DeployWire, never in BehaviorWire!).
    let finite_streams: Vec<(&str, &crate::ast::BudgetExprAst)> = file
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Stream(s) => match s.within_steps.as_ref().map(|ws| &ws.bound) {
                Some(WithinStepsBound::Finite(expr)) => Some((s.name.node.as_str(), expr)),
                _ => None,
            },
            _ => None,
        })
        .collect();
    if v3_meta.stream_within_steps.is_some() || !finite_streams.is_empty() {
        out.push(13);
        if let Some(ws) = v3_meta.stream_within_steps {
            out.push(1);
            encode_budget_expr_wire(&mut out, ws.normalize());
        } else {
            out.push(0);
        }
        out.push(finite_streams.len() as u64);
        for (sname, expr) in finite_streams {
            out.push(hash_str_u64(sname));
            out.push(hash_str_u64(&canonical_budget_expr_string(expr)));
        }
    }

    // Child budgets for compositions (length-prefixed).
    if let LoweredSpec::Compose(c) = lowered {
        out.push(c.children.len() as u64);
        for child in &c.children {
            out.push(0);
            encode_budget_expr_wire(&mut out, child.budget.normalize());
            out.push(1);
            out.push(child.max_effects);
        }
    }

    // Inline v3 budgets on behavioral blocks (framed by target name + clause count).
    let inline_budget_blocks: Vec<(&str, &[BudgetClause])> = file
        .items
        .iter()
        .filter_map(|item| {
            let (name, budgets) = match item {
                TopItem::Pure(p) => (p.name.node.as_str(), p.budgets.as_slice()),
                TopItem::Machine(m) => (m.name.node.as_str(), m.budgets.as_slice()),
                TopItem::Compose(c) => (c.name.node.as_str(), c.budgets.as_slice()),
                _ => return None,
            };
            let include = budgets.iter().any(BudgetClause::is_v3_plus)
                || (name != lowered.name() && !budgets.is_empty());
            include.then_some((name, budgets))
        })
        .collect();
    out.push(inline_budget_blocks.len() as u64);
    for (target_name, budgets) in inline_budget_blocks {
        out.push(hash_str_u64(target_name));
        out.push(budgets.len() as u64);
        for b in budgets {
            encode_budget_clause_wire(&mut out, b);
        }
    }

    // All deploy blocks in declaration order, explicitly framed by count, target name, and clause count.
    let deploys: Vec<&DeployBlock> = file
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Deploy(d) => Some(d),
            _ => None,
        })
        .collect();
    out.push(deploys.len() as u64);
    for d in deploys {
        encode_deploy_block_wire(&mut out, d);
    }

    out
}

fn encode_budget_clause_wire(out: &mut Vec<u64>, b: &BudgetClause) {
    match b {
        BudgetClause::Steps { expr, .. } => {
            out.push(0);
            out.push(hash_str_u64(&canonical_budget_expr_string(expr)));
        }
        BudgetClause::Effects { max_effects, .. } => {
            out.push(1);
            out.push(*max_effects);
        }
        BudgetClause::ExpectedSteps { expr, .. } => {
            out.push(2);
            out.push(hash_str_u64(&canonical_budget_expr_string(expr)));
        }
        BudgetClause::Queries { max_queries, .. } => {
            out.push(3);
            out.push(*max_queries);
        }
        BudgetClause::DeltaLen { name, max_len, .. } => {
            out.push(4);
            out.push(hash_str_u64(&name.node));
            out.push(*max_len);
        }
        BudgetClause::ErasedBits {
            max_erased_bits, ..
        } => {
            out.push(12);
            out.push(*max_erased_bits);
        }
        BudgetClause::DirSteps { dir, expr, .. } => {
            out.push(14);
            let dir_id = match dir.node.as_str() {
                "forward" | "encode" => 0,
                "inverse" | "decode" => 1,
                other => hash_str_u64(other),
            };
            out.push(dir_id);
            out.push(hash_str_u64(&canonical_budget_expr_string(expr)));
        }
    }
}

fn encode_deploy_block_wire(out: &mut Vec<u64>, d: &DeployBlock) {
    let mut clauses: Vec<Vec<u64>> = Vec::new();

    for b in &d.budgets {
        let mut c = Vec::new();
        encode_budget_clause_wire(&mut c, b);
        clauses.push(c);
    }

    // Tag 5: targets
    for t in &d.targets {
        let mut c = Vec::new();
        c.push(5);
        c.push(target_wire_id(&t.name.node).unwrap_or_else(|| hash_str_u64(&t.name.node)));
        c.push(t.options.len() as u64);
        for opt in &t.options {
            c.push(hash_str_u64(&opt.key.node));
            encode_target_opt_val_wire(&mut c, &opt.value);
        }
        clauses.push(c);
    }

    // Tag 6: optimize
    for o in &d.optimizes {
        let mut c = Vec::new();
        c.push(6);
        let kind = if o.is_pareto {
            2
        } else {
            o.goals
                .first()
                .map_or(0, |g| u64::from(g.dir == crate::ast::OptDirection::Maximize))
        };
        c.push(kind);
        c.push(o.goals.len() as u64);
        for g in &o.goals {
            c.push(u64::from(g.dir == crate::ast::OptDirection::Maximize));
            c.push(hash_str_u64(&g.metric.node));
        }
        clauses.push(c);
    }

    // Tag 7: critic blocks (with explicit 0/1 presence tags for all Option<T> fields)
    for cr in &d.critics {
        let mut c = Vec::new();
        c.push(7);
        c.push(hash_str_u64(&cr.name.node));
        if let Some(ref ds) = cr.dataset {
            c.push(1);
            c.push(hash_str_u64(&ds.node));
        } else {
            c.push(0);
        }
        if let Some(ms) = cr.min_samples {
            c.push(1);
            c.push(ms);
        } else {
            c.push(0);
        }
        if let Some(ref conf) = cr.confidence {
            let (n, den) = conf.normalized_parts();
            c.push(1);
            c.push(n as u64);
            c.push(den);
        } else {
            c.push(0);
        }
        c.push(cr.metrics.len() as u64);
        for m in &cr.metrics {
            c.push(hash_str_u64(&m.name.node));
            c.push(hash_str_u64(&canonical_expr_string(&m.expr.node)));
        }
        clauses.push(c);
    }

    // Tag 8: deploy require clauses
    for req in &d.requires {
        let mut c = Vec::new();
        c.push(8);
        c.push(hash_str_u64(&req.metric.node));
        c.push(CmpOp::from_binop(req.op).map_or(u64::MAX, cmp_op_wire));
        match &req.value {
            DeployMetricValue::Duration(dl) => {
                c.push(0);
                c.push(dl.to_ns().unwrap_or(u64::MAX));
            }
            DeployMetricValue::Size(sz) => {
                c.push(1);
                c.push(sz.to_bytes().unwrap_or(u64::MAX));
            }
            DeployMetricValue::Rat(r) => {
                let (n, den) = r.normalized_parts();
                c.push(2);
                c.push(n as u64);
                c.push(den);
            }
        }
        if let Some(ref conf) = req.confidence {
            let (n, den) = conf.normalized_parts();
            c.push(1);
            c.push(n as u64);
            c.push(den);
        } else {
            c.push(0);
        }
        if let Some(ref u) = req.under {
            c.push(1);
            c.push(hash_str_u64(&u.node));
        } else {
            c.push(0);
        }
        clauses.push(c);
    }

    // Tag 9: telemetry (with explicit 0/1 presence tags for all Option<T> fields)
    if let Some(ref tel) = d.telemetry {
        let mut c = Vec::new();
        c.push(9);
        if let Some(r) = tel.retention {
            c.push(1);
            c.push(r.to_ns().unwrap_or(u64::MAX));
        } else {
            c.push(0);
        }
        if let Some(s) = tel.max_size {
            c.push(1);
            c.push(s.to_bytes().unwrap_or(u64::MAX));
        } else {
            c.push(0);
        }
        if let Some(ref r) = tel.replays {
            c.push(1);
            let replay_mode = match r.node.as_str() {
                "none" => 0,
                "on_divergence_or_reject" => 1,
                "on_reject" => 2,
                "all" => 3,
                other => hash_str_u64(other),
            };
            c.push(replay_mode);
        } else {
            c.push(0);
        }
        if let Some(ref s) = tel.sink {
            c.push(1);
            let sink_kind = match s.node.as_str() {
                "local_ring" => 0,
                "otlp" => 1,
                "wrela_collector" => 2,
                other => hash_str_u64(other),
            };
            c.push(sink_kind);
        } else {
            c.push(0);
        }
        if let Some(ref ep) = tel.sink_endpoint {
            c.push(1);
            c.push(hash_str_u64(&ep.node));
        } else {
            c.push(0);
        }
        clauses.push(c);
    }

    // Tag 10: deadlines (length-prefixed list of ALL within / jitter clauses, never overwriting)
    if !d.deadlines.is_empty() {
        let mut c = Vec::with_capacity(2 + d.deadlines.len() * 2);
        c.push(10);
        c.push(d.deadlines.len() as u64);
        for dl in &d.deadlines {
            match dl {
                DeadlineClause::Within { duration, .. } => {
                    c.push(0);
                    c.push(duration.to_ns().unwrap_or(u64::MAX));
                }
                DeadlineClause::Jitter { duration, .. } => {
                    c.push(1);
                    c.push(duration.to_ns().unwrap_or(u64::MAX));
                }
            }
        }
        clauses.push(c);
    }

    // Tag 11: topology (with explicit 0/1 presence tags for all Option<T> fields)
    if let Some(ref topo) = d.topology {
        let mut c = Vec::new();
        c.push(11);
        if let Some(n) = topo.nodes {
            c.push(1);
            c.push(n);
        } else {
            c.push(0);
        }
        c.push(topo.replicas.len() as u64);
        for (k, v) in &topo.replicas {
            c.push(hash_str_u64(&k.node));
            c.push(*v);
        }
        if let Some((ref fd, ref opts)) = topo.failure_domains {
            c.push(1);
            c.push(hash_str_u64(&fd.node));
            c.push(opts.len() as u64);
            for opt in opts {
                c.push(hash_str_u64(&opt.key.node));
                encode_target_opt_val_wire(&mut c, &opt.value);
            }
        } else {
            c.push(0);
        }
        c.push(topo.placements.len() as u64);
        for p in &topo.placements {
            c.push(hash_str_u64(&p.role.node));
            c.push(
                target_wire_id(&p.target.name.node)
                    .unwrap_or_else(|| hash_str_u64(&p.target.name.node)),
            );
            c.push(p.target.options.len() as u64);
            for opt in &p.target.options {
                c.push(hash_str_u64(&opt.key.node));
                encode_target_opt_val_wire(&mut c, &opt.value);
            }
        }
        c.push(topo.transports.len() as u64);
        for tr in &topo.transports {
            c.push(hash_str_u64(&tr.scope.node));
            c.push(hash_str_u64(&tr.protocol.node));
            c.push(tr.options.len() as u64);
            for opt in &tr.options {
                c.push(hash_str_u64(&opt.key.node));
                encode_target_opt_val_wire(&mut c, &opt.value);
            }
        }
        if let Some((x, y)) = topo.coord {
            c.push(1);
            c.push(x);
            c.push(y);
        } else {
            c.push(0);
        }
        if let Some(nb) = topo.neighborhood {
            c.push(1);
            c.push(nb);
        } else {
            c.push(0);
        }
        if let Some(mw) = topo.max_wire_length {
            c.push(1);
            c.push(mw);
        } else {
            c.push(0);
        }
        clauses.push(c);
    }

    // Frame this deploy block by target name and clause count.
    out.push(hash_str_u64(&d.name.node));
    out.push(clauses.len() as u64);
    for c in clauses {
        out.extend_from_slice(&c);
    }
}

fn encode_target_opt_val_wire(out: &mut Vec<u64>, val: &TargetOptValue) {
    match val {
        TargetOptValue::Str(s) => {
            out.push(0);
            out.push(hash_str_u64(s));
        }
        TargetOptValue::Bool(b) => {
            out.push(1);
            out.push(u64::from(*b));
        }
        TargetOptValue::Ident(i) => {
            out.push(2);
            out.push(hash_str_u64(i));
        }
        TargetOptValue::Duration(d) => {
            out.push(3);
            out.push(d.to_ns().unwrap_or(u64::MAX));
        }
        TargetOptValue::Size(s) => {
            out.push(4);
            out.push(s.to_bytes().unwrap_or(u64::MAX));
        }
        TargetOptValue::Int(i) => {
            out.push(5);
            out.push(*i as u64);
        }
    }
}

// ---------------------------------------------------------------------------
// Lossless v3/v4/v5 Lean 4 Emitter (`Wrela.Constitution.V3Semantics`)
// ---------------------------------------------------------------------------

fn emit_lean_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c == '\x7f' => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn emit_v3_secrecy(out: &mut String, s: LoweredV3Secrecy) {
    match s {
        LoweredV3Secrecy::Pub => out.push_str("Wrela.Constitution.V3Semantics.V3Secrecy.pub"),
        LoweredV3Secrecy::Sec => out.push_str("Wrela.Constitution.V3Semantics.V3Secrecy.sec"),
    }
}

fn emit_v3_durability(out: &mut String, d: LoweredV3Durability) {
    match d {
        LoweredV3Durability::Durable => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Durability.durable")
        }
        LoweredV3Durability::Ephemeral => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Durability.ephemeral")
        }
    }
}

fn emit_v3_type(out: &mut String, ty: &LoweredV3Type) {
    match ty {
        LoweredV3Type::U64 => out.push_str("Wrela.Constitution.V3Semantics.V3Type.u64"),
        LoweredV3Type::I64 => out.push_str("Wrela.Constitution.V3Semantics.V3Type.i64"),
        LoweredV3Type::U8 => out.push_str("Wrela.Constitution.V3Semantics.V3Type.u8"),
        LoweredV3Type::Bool => out.push_str("Wrela.Constitution.V3Semantics.V3Type.bool"),
        LoweredV3Type::Unit => out.push_str("Wrela.Constitution.V3Semantics.V3Type.unit"),
        LoweredV3Type::Rat => out.push_str("Wrela.Constitution.V3Semantics.V3Type.rat"),
        LoweredV3Type::Fixed { scale } => {
            let _ = write!(out, "(Wrela.Constitution.V3Semantics.V3Type.fixed {scale})");
        }
        LoweredV3Type::RealEps { eps_num, eps_den } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Type.realEps ({eps_num} : Int) {eps_den})"
            );
        }
        LoweredV3Type::Bytes { min_len, max_len } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Type.bytes {min_len} {max_len})"
            );
        }
        LoweredV3Type::Array {
            elem,
            min_len,
            max_len,
        } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.array ");
            emit_v3_type(out, elem);
            let _ = write!(out, " {min_len} {max_len})");
        }
        LoweredV3Type::Bitset { width } => {
            let _ = write!(out, "(Wrela.Constitution.V3Semantics.V3Type.bitset {width})");
        }
        LoweredV3Type::Map { key_ty, val_ty } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.map ");
            emit_v3_type(out, key_ty);
            out.push(' ');
            emit_v3_type(out, val_ty);
            out.push(')');
        }
        LoweredV3Type::Set { elem } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.set ");
            emit_v3_type(out, elem);
            out.push(')');
        }
        LoweredV3Type::Option { inner } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.option ");
            emit_v3_type(out, inner);
            out.push(')');
        }
        LoweredV3Type::Result { ok_ty, err_ty } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.result ");
            emit_v3_type(out, ok_ty);
            out.push(' ');
            emit_v3_type(out, err_ty);
            out.push(')');
        }
        LoweredV3Type::Named(name) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.named ");
            emit_lean_string(out, name);
            out.push(')');
        }
        LoweredV3Type::Entropy { len } => {
            let _ = write!(out, "(Wrela.Constitution.V3Semantics.V3Type.entropy {len})");
        }
        LoweredV3Type::Dist { inner } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.dist ");
            emit_v3_type(out, inner);
            out.push(')');
        }
        LoweredV3Type::SpecLevel { lvl } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Type.specLevel {lvl})"
            );
        }
        LoweredV3Type::Bag { inner } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.bag ");
            emit_v3_type(out, inner);
            out.push(')');
        }
        LoweredV3Type::Chan { inner } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Type.chan ");
            emit_v3_type(out, inner);
            out.push(')');
        }
        LoweredV3Type::Graded {
            is_linear,
            secrecy,
            inner,
        } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Type.graded {} ",
                if *is_linear { "true" } else { "false" }
            );
            emit_v3_secrecy(out, *secrecy);
            out.push(' ');
            emit_v3_type(out, inner);
            out.push(')');
        }
    }
}

fn v3_unop_lean(op: LoweredV3UnOp) -> &'static str {
    match op {
        LoweredV3UnOp::Not => "Wrela.Constitution.V3Semantics.V3UnOp.not",
        LoweredV3UnOp::Neg => "Wrela.Constitution.V3Semantics.V3UnOp.neg",
        LoweredV3UnOp::BitNot => "Wrela.Constitution.V3Semantics.V3UnOp.bitNot",
    }
}

fn v3_binop_lean(op: LoweredV3BinOp) -> &'static str {
    match op {
        LoweredV3BinOp::Add => "Wrela.Constitution.V3Semantics.V3BinOp.add",
        LoweredV3BinOp::Sub => "Wrela.Constitution.V3Semantics.V3BinOp.sub",
        LoweredV3BinOp::Mul => "Wrela.Constitution.V3Semantics.V3BinOp.mul",
        LoweredV3BinOp::Div => "Wrela.Constitution.V3Semantics.V3BinOp.div",
        LoweredV3BinOp::Rem => "Wrela.Constitution.V3Semantics.V3BinOp.rem",
        LoweredV3BinOp::BitAnd => "Wrela.Constitution.V3Semantics.V3BinOp.bitAnd",
        LoweredV3BinOp::BitOr => "Wrela.Constitution.V3Semantics.V3BinOp.bitOr",
        LoweredV3BinOp::BitXor => "Wrela.Constitution.V3Semantics.V3BinOp.bitXor",
        LoweredV3BinOp::Shl => "Wrela.Constitution.V3Semantics.V3BinOp.shl",
        LoweredV3BinOp::Shr => "Wrela.Constitution.V3Semantics.V3BinOp.shr",
        LoweredV3BinOp::Eq => "Wrela.Constitution.V3Semantics.V3BinOp.eq",
        LoweredV3BinOp::Ne => "Wrela.Constitution.V3Semantics.V3BinOp.ne",
        LoweredV3BinOp::Lt => "Wrela.Constitution.V3Semantics.V3BinOp.lt",
        LoweredV3BinOp::Le => "Wrela.Constitution.V3Semantics.V3BinOp.le",
        LoweredV3BinOp::Gt => "Wrela.Constitution.V3Semantics.V3BinOp.gt",
        LoweredV3BinOp::Ge => "Wrela.Constitution.V3Semantics.V3BinOp.ge",
        LoweredV3BinOp::And => "Wrela.Constitution.V3Semantics.V3BinOp.and",
        LoweredV3BinOp::Or => "Wrela.Constitution.V3Semantics.V3BinOp.or",
        LoweredV3BinOp::Implies => "Wrela.Constitution.V3Semantics.V3BinOp.implies",
        LoweredV3BinOp::Iff => "Wrela.Constitution.V3Semantics.V3BinOp.iff",
    }
}

fn emit_v3_expr(out: &mut String, expr: &LoweredV3Expr) {
    match expr {
        LoweredV3Expr::U64Lit(n) => {
            let _ = write!(out, "(Wrela.Constitution.V3Semantics.V3Expr.u64Lit {n}#64)");
        }
        LoweredV3Expr::I64Lit(n) => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Expr.i64Lit ({n} : Int))"
            );
        }
        LoweredV3Expr::RatLit { num, den } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Expr.ratLit ({num} : Int) {den})"
            );
        }
        LoweredV3Expr::BoolLit(b) => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Expr.boolLit {})",
                if *b { "true" } else { "false" }
            );
        }
        LoweredV3Expr::UnitLit => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Expr.unitLit");
        }
        LoweredV3Expr::StrLit(s) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.strLit ");
            emit_lean_string(out, s);
            out.push(')');
        }
        LoweredV3Expr::Var(name) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.var ");
            emit_lean_string(out, name);
            out.push(')');
        }
        LoweredV3Expr::Old(inner) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.old ");
            emit_v3_expr(out, inner);
            out.push(')');
        }
        LoweredV3Expr::UnOp { op, expr } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Expr.unOp {} ",
                v3_unop_lean(*op)
            );
            emit_v3_expr(out, expr);
            out.push(')');
        }
        LoweredV3Expr::BinOp { op, lhs, rhs } => {
            let _ = write!(
                out,
                "(Wrela.Constitution.V3Semantics.V3Expr.binOp {} ",
                v3_binop_lean(*op)
            );
            emit_v3_expr(out, lhs);
            out.push(' ');
            emit_v3_expr(out, rhs);
            out.push(')');
        }
        LoweredV3Expr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.ite ");
            emit_v3_expr(out, cond);
            out.push(' ');
            emit_v3_expr(out, then_expr);
            out.push(' ');
            emit_v3_expr(out, else_expr);
            out.push(')');
        }
        LoweredV3Expr::LetIn { name, val, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.letIn ");
            emit_lean_string(out, name);
            out.push(' ');
            emit_v3_expr(out, val);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::Index { base, idx } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.index ");
            emit_v3_expr(out, base);
            out.push(' ');
            emit_v3_expr(out, idx);
            out.push(')');
        }
        LoweredV3Expr::Field { base, field_name } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.field ");
            emit_v3_expr(out, base);
            out.push(' ');
            emit_lean_string(out, field_name);
            out.push(')');
        }
        LoweredV3Expr::Len(inner) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.len ");
            emit_v3_expr(out, inner);
            out.push(')');
        }
        LoweredV3Expr::StructLit { name, fields } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.structLit ");
            emit_lean_string(out, name);
            out.push(' ');
            emit_list(out, fields, |o, (fname, fval)| {
                o.push('(');
                emit_lean_string(o, fname);
                o.push_str(", ");
                emit_v3_expr(o, fval);
                o.push(')');
            });
            out.push(')');
        }
        LoweredV3Expr::ArrayLit(elems) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.arrayLit ");
            emit_list(out, elems, emit_v3_expr);
            out.push(')');
        }
        LoweredV3Expr::EnumLit {
            enum_name,
            variant,
            args,
        } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.enumLit ");
            emit_lean_string(out, enum_name);
            out.push(' ');
            emit_lean_string(out, variant);
            out.push(' ');
            emit_list(out, args, emit_v3_expr);
            out.push(')');
        }
        LoweredV3Expr::Call { fn_name, args } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.call ");
            emit_lean_string(out, fn_name);
            out.push(' ');
            emit_list(out, args, emit_v3_expr);
            out.push(')');
        }
        LoweredV3Expr::ForallRange { var, lo, hi, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.forallRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_expr(out, lo);
            out.push(' ');
            emit_v3_expr(out, hi);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::ExistsRange { var, lo, hi, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.existsRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_expr(out, lo);
            out.push(' ');
            emit_v3_expr(out, hi);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::SumRange { var, lo, hi, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.sumRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_expr(out, lo);
            out.push(' ');
            emit_v3_expr(out, hi);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::CountRange { var, lo, hi, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.countRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_expr(out, lo);
            out.push(' ');
            emit_v3_expr(out, hi);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::ForallTyped { var, ty, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.forallTyped ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_type(out, ty);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::ExistsTyped { var, ty, body } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.existsTyped ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_type(out, ty);
            out.push(' ');
            emit_v3_expr(out, body);
            out.push(')');
        }
        LoweredV3Expr::CausalDo { var, val, target } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.causalDo ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_expr(out, val);
            out.push(' ');
            emit_v3_expr(out, target);
            out.push(')');
        }
        LoweredV3Expr::HyperField {
            run_var,
            field_name,
        } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Expr.hyperField ");
            emit_lean_string(out, run_var);
            out.push(' ');
            emit_lean_string(out, field_name);
            out.push(')');
        }
    }
}

fn emit_v3_lvalue(out: &mut String, lv: &LoweredV3LValue) {
    match lv {
        LoweredV3LValue::Var(name) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3LValue.var ");
            emit_lean_string(out, name);
            out.push(')');
        }
        LoweredV3LValue::Index { base, idx } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3LValue.index ");
            emit_v3_lvalue(out, base);
            out.push(' ');
            emit_v3_expr(out, idx);
            out.push(')');
        }
        LoweredV3LValue::Field { base, field_name } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3LValue.field ");
            emit_v3_lvalue(out, base);
            out.push(' ');
            emit_lean_string(out, field_name);
            out.push(')');
        }
    }
}

fn emit_v3_stmt(out: &mut String, stmt: &LoweredV3Stmt) {
    match stmt {
        LoweredV3Stmt::Req(c) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.req ");
            emit_v3_expr(out, c);
            out.push(')');
        }
        LoweredV3Stmt::Ens(c) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.ens ");
            emit_v3_expr(out, c);
            out.push(')');
        }
        LoweredV3Stmt::LetBind { name, val } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.letBind ");
            emit_lean_string(out, name);
            out.push(' ');
            emit_v3_expr(out, val);
            out.push(')');
        }
        LoweredV3Stmt::Pick {
            var,
            lo,
            hi,
            pred,
            tie,
        } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.pick ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_v3_expr(out, lo);
            out.push(' ');
            emit_v3_expr(out, hi);
            out.push(' ');
            emit_v3_expr(out, pred);
            let _ = write!(out, " {})", tie_policy_lean(*tie));
        }
        LoweredV3Stmt::NextAssign { lv, val } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign ");
            emit_v3_lvalue(out, lv);
            out.push(' ');
            emit_v3_expr(out, val);
            out.push(')');
        }
        LoweredV3Stmt::EmitEff { name, tag, args } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.emitEff ");
            emit_lean_string(out, name);
            let _ = write!(out, " {tag} ");
            emit_list(out, args, emit_v3_expr);
            out.push(')');
        }
        LoweredV3Stmt::Declassify {
            expr,
            when_opt,
            to_opt,
        } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.declassify ");
            emit_v3_expr(out, expr);
            out.push(' ');
            match when_opt {
                Some(w) => {
                    out.push_str("(some ");
                    emit_v3_expr(out, w);
                    out.push(')');
                }
                None => out.push_str("none"),
            }
            out.push(' ');
            match to_opt {
                Some(t) => {
                    out.push_str("(some ");
                    emit_lean_string(out, t);
                    out.push(')');
                }
                None => out.push_str("none"),
            }
            out.push(')');
        }
        LoweredV3Stmt::PersistBarrier => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Stmt.persistBarrier");
        }
        LoweredV3Stmt::IfElse { cond, thens, elses } => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.ifElse ");
            emit_v3_expr(out, cond);
            out.push(' ');
            emit_list(out, thens, emit_v3_stmt);
            out.push(' ');
            emit_list(out, elses, emit_v3_stmt);
            out.push(')');
        }
        LoweredV3Stmt::ReplyOk(v) => {
            out.push_str("(Wrela.Constitution.V3Semantics.V3Stmt.replyOk ");
            emit_v3_expr(out, v);
            out.push(')');
        }
        LoweredV3Stmt::ReplyReject => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Stmt.replyReject");
        }
    }
}

/// Emits a `(name, ty)` pair using Lean 4 anonymous constructor notation `⟨name, ty⟩`,
/// which elaborates unambiguously against both `V3VarDecl` and `String × V3Type`.
fn emit_v3_var_decl(out: &mut String, v: &LoweredV3VarDecl) {
    out.push('⟨');
    emit_lean_string(out, &v.name);
    out.push_str(", ");
    emit_v3_type(out, &v.ty);
    out.push('⟩');
}

fn emit_v3_param_decl(out: &mut String, p: &LoweredV3ParamDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &p.name);
    out.push_str(", ty := ");
    emit_v3_type(out, &p.ty);
    out.push_str(", val := ");
    emit_v3_expr(out, &p.val);
    out.push_str(" }");
}

fn emit_v3_struct_decl(out: &mut String, st: &LoweredV3StructDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &st.name);
    let _ = write!(
        out,
        ", isLinear := {}, fields := ",
        if st.is_linear { "true" } else { "false" }
    );
    emit_list(out, &st.fields, emit_v3_var_decl);
    out.push_str(" }");
}

fn emit_v3_enum_decl(out: &mut String, en: &LoweredV3EnumDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &en.name);
    out.push_str(", variants := ");
    emit_list(out, &en.variants, |o, (vname, ptys)| {
        o.push('(');
        emit_lean_string(o, vname);
        o.push_str(", ");
        emit_list(o, ptys, emit_v3_type);
        o.push(')');
    });
    out.push_str(" }");
}

fn emit_v3_def_decl(out: &mut String, d: &LoweredV3DefDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &d.name);
    out.push_str(", params := ");
    emit_list(out, &d.params, emit_v3_var_decl);
    out.push_str(", retTy := ");
    emit_v3_type(out, &d.ret_ty);
    out.push_str(", body := ");
    emit_v3_expr(out, &d.body);
    out.push_str(" }");
}

fn emit_v3_state_decl(out: &mut String, st: &LoweredV3StateDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &st.name);
    out.push_str(", durability := ");
    emit_v3_durability(out, st.durability);
    out.push_str(", ty := ");
    emit_v3_type(out, &st.ty);
    out.push_str(", init := ");
    match &st.init {
        Some(e) => {
            out.push_str("(some ");
            emit_v3_expr(out, e);
            out.push(')');
        }
        None => out.push_str("none"),
    }
    out.push_str(" }");
}

fn emit_v3_effect_decl(out: &mut String, eff: &LoweredV3EffectDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &eff.name);
    let _ = write!(out, ", tag := {}, params := ", eff.tag);
    emit_list(out, &eff.params, emit_v3_var_decl);
    out.push_str(" }");
}

fn emit_v3_name_nat_pair(out: &mut String, (name, n): &(String, u64)) {
    out.push('(');
    emit_lean_string(out, name);
    let _ = write!(out, ", {n})");
}

fn emit_v3_extern_port(out: &mut String, ep: &LoweredV3ExternPort) {
    out.push_str("{ name := ");
    emit_lean_string(out, &ep.name);
    out.push_str(", effects := ");
    emit_list(out, &ep.effects, |o, s| emit_lean_string(o, s));
    out.push_str(", events := ");
    emit_list(out, &ep.events, |o, s| emit_lean_string(o, s));
    out.push_str(", assumptions := ");
    emit_list(out, &ep.assumptions, emit_v3_expr);
    out.push_str(" }");
}

fn emit_v3_hyper_clause(out: &mut String, hc: &LoweredV3HyperClause) {
    out.push_str("{ run1 := ");
    emit_lean_string(out, &hc.run1);
    out.push_str(", run2 := ");
    emit_lean_string(out, &hc.run2);
    out.push_str(", body := ");
    emit_v3_expr(out, &hc.body);
    out.push_str(" }");
}

fn emit_v3_recover_clause(out: &mut String, rc: &LoweredV3RecoverClause) {
    let _ = write!(out, "{{ steps := {}, viaHandler := ", rc.steps);
    match &rc.via_handler {
        Some(h) => {
            out.push_str("(some ");
            emit_lean_string(out, h);
            out.push(')');
        }
        None => out.push_str("none"),
    }
    out.push_str(" }");
}

fn emit_v3_handler_def(out: &mut String, h: &LoweredV3HandlerDef) {
    out.push_str("{ name := ");
    emit_lean_string(out, &h.name);
    let _ = write!(out, ", cmdId := {}, params := ", h.cmd_id);
    emit_list(out, &h.params, emit_v3_var_decl);
    out.push_str(", okTy := ");
    emit_v3_type(out, &h.ok_ty);
    out.push_str(", stmts := ");
    emit_list(out, &h.stmts, emit_v3_stmt);
    out.push_str(" }");
}

fn emit_v3_roundtrip(out: &mut String, rt: &LoweredV3Roundtrip) {
    out.push_str("{ name := ");
    emit_lean_string(out, &rt.name);
    out.push_str(", body := ");
    emit_v3_expr(out, &rt.body);
    out.push_str(" }");
}

fn emit_v3_route_edge(out: &mut String, r: &LoweredV3RouteEdge) {
    out.push_str("{ srcAlias := ");
    emit_lean_string(out, &r.src_alias);
    out.push_str(", srcEff := ");
    emit_lean_string(out, &r.src_eff);
    out.push_str(", dstAlias := ");
    emit_lean_string(out, &r.dst_alias);
    out.push_str(", dstCmd := ");
    emit_lean_string(out, &r.dst_cmd);
    out.push_str(" }");
}

fn emit_v3_exposed_handler(out: &mut String, eh: &LoweredV3ExposedHandler) {
    out.push_str("{ name := ");
    emit_lean_string(out, &eh.name);
    let _ = write!(out, ", cmdId := {}, params := ", eh.cmd_id);
    emit_list(out, &eh.params, emit_v3_var_decl);
    out.push_str(", targetAlias := ");
    emit_lean_string(out, &eh.target_alias);
    out.push_str(", targetCmd := ");
    emit_lean_string(out, &eh.target_cmd);
    out.push_str(", argExprs := ");
    emit_list(out, &eh.arg_exprs, emit_v3_expr);
    out.push_str(" }");
}

fn emit_v3_crn_rule(out: &mut String, r: &LoweredV3CrnRule) {
    out.push_str("{ reactants := ");
    emit_list(out, &r.reactants, |o, s| emit_lean_string(o, s));
    out.push_str(", products := ");
    emit_list(out, &r.products, |o, s| emit_lean_string(o, s));
    let _ = write!(
        out,
        ", rateNum := ({} : Int), rateDen := {} }}",
        r.rate_num, r.rate_den
    );
}

fn emit_v3_common_header(
    out: &mut String,
    name: &str,
    params: &[LoweredV3ParamDecl],
    structs: &[LoweredV3StructDecl],
    enums: &[LoweredV3EnumDecl],
    defs: &[LoweredV3DefDecl],
    vocabs: &[String],
) {
    out.push_str("name := ");
    emit_lean_string(out, name);
    out.push_str(", params := ");
    emit_list(out, params, emit_v3_param_decl);
    out.push_str(", structs := ");
    emit_list(out, structs, emit_v3_struct_decl);
    out.push_str(", enums := ");
    emit_list(out, enums, emit_v3_enum_decl);
    out.push_str(", defs := ");
    emit_list(out, defs, emit_v3_def_decl);
    out.push_str(", vocabs := ");
    emit_list(out, vocabs, |o, s| emit_lean_string(o, s));
}

fn emit_v3_pure_spec(out: &mut String, p: &LoweredV3PureSpec) {
    out.push_str("{ ");
    emit_v3_common_header(
        out, &p.name, &p.params, &p.structs, &p.enums, &p.defs, &p.vocabs,
    );
    out.push_str(", inputs := ");
    emit_list(out, &p.inputs, emit_v3_var_decl);
    out.push_str(", outputs := ");
    emit_list(out, &p.outputs, emit_v3_var_decl);
    out.push_str(", entropies := ");
    emit_list(out, &p.entropies, emit_v3_name_nat_pair);
    out.push_str(", requires := ");
    emit_list(out, &p.requires, emit_v3_expr);
    out.push_str(", ensures := ");
    emit_list(out, &p.ensures, emit_v3_expr);
    let _ = write!(out, ", tie := {}, hypers := ", tie_policy_lean(p.tie));
    emit_list(out, &p.hypers, emit_v3_hyper_clause);
    out.push_str(" }");
}

fn emit_v3_machine_spec(out: &mut String, m: &LoweredV3MachineSpec) {
    out.push_str("{ ");
    emit_v3_common_header(
        out, &m.name, &m.params, &m.structs, &m.enums, &m.defs, &m.vocabs,
    );
    out.push_str(", states := ");
    emit_list(out, &m.states, emit_v3_state_decl);
    out.push_str(", effects := ");
    emit_list(out, &m.effects, emit_v3_effect_decl);
    out.push_str(", externPorts := ");
    emit_list(out, &m.extern_ports, emit_v3_extern_port);
    out.push_str(", entropies := ");
    emit_list(out, &m.entropies, emit_v3_name_nat_pair);
    out.push_str(", invariants := ");
    emit_list(out, &m.invariants, emit_v3_expr);
    out.push_str(", recovers := ");
    emit_list(out, &m.recovers, emit_v3_recover_clause);
    out.push_str(", hypers := ");
    emit_list(out, &m.hypers, emit_v3_hyper_clause);
    out.push_str(", handlers := ");
    emit_list(out, &m.handlers, emit_v3_handler_def);
    out.push_str(" }");
}

fn emit_v3_stream_spec(out: &mut String, s: &LoweredV3StreamSpec) {
    out.push_str("{ ");
    emit_v3_common_header(
        out, &s.name, &s.params, &s.structs, &s.enums, &s.defs, &s.vocabs,
    );
    out.push_str(", states := ");
    emit_list(out, &s.states, emit_v3_state_decl);
    out.push_str(", inputs := ");
    emit_list(out, &s.inputs, emit_v3_var_decl);
    out.push_str(", outputs := ");
    emit_list(out, &s.outputs, emit_v3_var_decl);
    out.push_str(", entropies := ");
    emit_list(out, &s.entropies, emit_v3_name_nat_pair);
    out.push_str(", invariants := ");
    emit_list(out, &s.invariants, emit_v3_expr);
    out.push_str(", chunkStmts := ");
    emit_list(out, &s.chunk_stmts, emit_v3_stmt);
    out.push_str(", requires := ");
    emit_list(out, &s.requires, emit_v3_expr);
    out.push_str(", ensures := ");
    emit_list(out, &s.ensures, emit_v3_expr);
    out.push_str(", hypers := ");
    emit_list(out, &s.hypers, emit_v3_hyper_clause);
    let _ = write!(
        out,
        ", productive := {} }}",
        if s.productive { "true" } else { "false" }
    );
}

fn emit_v3_relate_spec(out: &mut String, r: &LoweredV3RelateSpec) {
    out.push_str("{ ");
    emit_v3_common_header(
        out, &r.name, &r.params, &r.structs, &r.enums, &r.defs, &r.vocabs,
    );
    out.push_str(", lhs := ");
    emit_v3_var_decl(out, &r.lhs);
    out.push_str(", rhs := ");
    emit_v3_var_decl(out, &r.rhs);
    out.push_str(", requires := ");
    emit_list(out, &r.requires, emit_v3_expr);
    out.push_str(", ensures := ");
    emit_list(out, &r.ensures, emit_v3_expr);
    out.push_str(", roundtrips := ");
    emit_list(out, &r.roundtrips, emit_v3_roundtrip);
    out.push_str(" }");
}

fn emit_v3_protocol_spec(out: &mut String, p: &LoweredV3ProtocolSpec) {
    out.push_str("{ ");
    emit_v3_common_header(
        out, &p.name, &p.params, &p.structs, &p.enums, &p.defs, &p.vocabs,
    );
    out.push_str(", roles := ");
    emit_list(out, &p.roles, |o, s| emit_lean_string(o, s));
    out.push_str(", states := ");
    emit_list(out, &p.states, emit_v3_state_decl);
    out.push_str(", effects := ");
    emit_list(out, &p.effects, emit_v3_effect_decl);
    out.push_str(", invariants := ");
    emit_list(out, &p.invariants, emit_v3_expr);
    out.push_str(", steps := ");
    emit_list(out, &p.steps, emit_v3_handler_def);
    out.push_str(" }");
}

fn emit_v3_compose_spec(out: &mut String, c: &LoweredV3ComposeSpec) {
    out.push_str("{ name := ");
    emit_lean_string(out, &c.name);
    let _ = write!(
        out,
        ", isAsync := {}, params := ",
        if c.is_async { "true" } else { "false" }
    );
    emit_list(out, &c.params, emit_v3_param_decl);
    out.push_str(", structs := ");
    emit_list(out, &c.structs, emit_v3_struct_decl);
    out.push_str(", enums := ");
    emit_list(out, &c.enums, emit_v3_enum_decl);
    out.push_str(", defs := ");
    emit_list(out, &c.defs, emit_v3_def_decl);
    out.push_str(", vocabs := ");
    emit_list(out, &c.vocabs, |o, s| emit_lean_string(o, s));
    out.push_str(", children := ");
    emit_list(out, &c.children, |o, (alias, m)| {
        o.push('(');
        emit_lean_string(o, alias);
        o.push_str(", ");
        emit_v3_machine_spec(o, m);
        o.push(')');
    });
    out.push_str(", spawns := ");
    emit_list(out, &c.spawns, |o, (alias, target_machine)| {
        o.push('(');
        emit_lean_string(o, alias);
        o.push_str(", ");
        emit_lean_string(o, target_machine);
        o.push(')');
    });
    out.push_str(", routes := ");
    emit_list(out, &c.routes, emit_v3_route_edge);
    out.push_str(", exposedHandlers := ");
    emit_list(out, &c.exposed_handlers, emit_v3_exposed_handler);
    out.push_str(", exposedEffects := ");
    emit_list(out, &c.exposed_effects, |o, (src_a, src_e, ext_n)| {
        o.push('(');
        emit_lean_string(o, src_a);
        o.push_str(", ");
        emit_lean_string(o, src_e);
        o.push_str(", ");
        emit_lean_string(o, ext_n);
        o.push(')');
    });
    out.push_str(", invariants := ");
    emit_list(out, &c.invariants, emit_v3_expr);
    out.push_str(", ensures := ");
    emit_list(out, &c.ensures, emit_v3_expr);
    let _ = write!(out, ", maxHops := {} }}", c.max_hops);
}

fn emit_v3_crn_spec(out: &mut String, crn: &LoweredV3CrnSpec) {
    out.push_str("{ ");
    emit_v3_common_header(
        out,
        &crn.name,
        &crn.params,
        &crn.structs,
        &crn.enums,
        &crn.defs,
        &crn.vocabs,
    );
    out.push_str(", populations := ");
    emit_list(out, &crn.populations, emit_v3_name_nat_pair);
    out.push_str(", rules := ");
    emit_list(out, &crn.rules, emit_v3_crn_rule);
    out.push_str(", states := ");
    emit_list(out, &crn.states, emit_v3_state_decl);
    out.push_str(", invariants := ");
    emit_list(out, &crn.invariants, emit_v3_expr);
    out.push_str(", ensures := ");
    emit_list(out, &crn.ensures, emit_v3_expr);
    out.push_str(", handlers := ");
    emit_list(out, &crn.handlers, emit_v3_handler_def);
    out.push_str(" }");
}

/// Emits the canonical lossless `Wrela.Constitution.V3Semantics.V3Spec` Lean 4 term
/// containing strictly behavioral semantics (ZERO deploy-only fields).
pub fn emit_v3_spec_lean(spec: &LoweredSpecV3) -> String {
    let mut out = String::new();
    match spec {
        LoweredSpecV3::Pure(p) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.pure ");
            emit_v3_pure_spec(&mut out, p);
        }
        LoweredSpecV3::Machine(m) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.machine ");
            emit_v3_machine_spec(&mut out, m);
        }
        LoweredSpecV3::Stream(s) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.stream ");
            emit_v3_stream_spec(&mut out, s);
        }
        LoweredSpecV3::Relate(r) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.relate ");
            emit_v3_relate_spec(&mut out, r);
        }
        LoweredSpecV3::Protocol(p) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.protocol ");
            emit_v3_protocol_spec(&mut out, p);
        }
        LoweredSpecV3::Compose(c) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.compose ");
            emit_v3_compose_spec(&mut out, c);
        }
        LoweredSpecV3::Crn(crn) => {
            out.push_str("Wrela.Constitution.V3Semantics.V3Spec.crn ");
            emit_v3_crn_spec(&mut out, crn);
        }
    }
    out
}

fn emit_option_budget(out: &mut String, opt: Option<BudgetExpr>) {
    match opt {
        Some(b) => {
            out.push_str("(some ");
            emit_budget_expr(out, b);
            out.push(')');
        }
        None => out.push_str("none"),
    }
}

fn emit_option_nat(out: &mut String, opt: Option<u64>) {
    match opt {
        Some(n) => {
            let _ = write!(out, "(some {n})");
        }
        None => out.push_str("none"),
    }
}

/// Emits the canonical `Wrela.Constitution.V3Semantics.DeployBudgetV3Spec` Lean 4 structure
/// literal containing strictly deploy-only budgets.
pub fn emit_v3_deploy_budget_lean(deploy: &DeployBudgetV3Spec) -> String {
    let mut out = String::new();
    out.push_str("{ stepBudget := ");
    emit_budget_expr(&mut out, deploy.step_budget);
    let _ = write!(out, ", maxEffects := {}, streamWithinSteps := ", deploy.max_effects);
    emit_option_budget(&mut out, deploy.stream_within_steps);
    out.push_str(", encodeStepBudget := ");
    emit_option_budget(&mut out, deploy.encode_step_budget);
    out.push_str(", decodeStepBudget := ");
    emit_option_budget(&mut out, deploy.decode_step_budget);
    out.push_str(", expectedStepsNum := ");
    emit_option_nat(&mut out, deploy.expected_steps_num);
    out.push_str(", expectedStepsDen := ");
    emit_option_nat(&mut out, deploy.expected_steps_den);
    out.push_str(" }");
    out
}

/// Emits a lossless v3/v4/v5 `Challenge.lean` targeting `Wrela.Constitution.V3Semantics`,
/// binding `candidate_words` and `cost` against strictly separated `V3Spec` and `DeployBudgetV3Spec`.
pub fn emit_v3_challenge_lean(
    spec: &LoweredSpecV3,
    deploy: &DeployBudgetV3Spec,
    candidate_words: &[u32],
    cost: &CostBound,
) -> Result<String, SpecError> {
    if !spec.has_non_empty_behavior() {
        return Err(SpecError::VacuousSpec {
            span: crate::token::Span::new(1, 1, 0, 0),
            message: format!(
                "cannot emit v3 Challenge.lean for hollow specification '{}'",
                spec.name()
            ),
        });
    }
    if candidate_words.is_empty() {
        return Err(SpecError::InvalidProgram {
            message: "candidate program must contain at least one 32-bit RV64IM word".to_string(),
        });
    }
    if candidate_words.len() > MAX_V3_PROGRAM_WORDS {
        return Err(SpecError::InvalidProgram {
            message: format!(
                "candidate program length ({} words) exceeds v3 ABI limit ({MAX_V3_PROGRAM_WORDS} words)",
                candidate_words.len()
            ),
        });
    }
    if !cost.is_valid() {
        return Err(SpecError::InvalidCostBound {
            message: "every axis of CostBound must have linear denominator >= 1".to_string(),
        });
    }
    if !deploy.is_valid() {
        return Err(SpecError::InvalidCostBound {
            message: "DeployBudgetV3Spec contains an invalid zero denominator".to_string(),
        });
    }

    let spec_term = emit_v3_spec_lean(spec);
    let deploy_term = emit_v3_deploy_budget_lean(deploy);
    let words_list = candidate_words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();

    Ok(format!(
        "import Wrela.Constitution.V3Semantics\n\n\
def candidateWords : List (BitVec 32) := sorry\n\n\
def candidateCostBound : Wrela.Constitution.CostBound := sorry\n\n\
theorem candidate_words_exact :\n\
    candidateWords = [{words_list}] := sorry\n\n\
theorem candidate_cost_exact :\n\
    candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n\
    Wrela.Constitution.V3Semantics.TotalCorrectV3Spec ({spec_term}) candidateWords candidateCostBound := sorry\n\n\
theorem candidate_budget_ok :\n\
    Wrela.Constitution.V3Semantics.WithinBudgetV3Spec ({spec_term}) ({deploy_term}) candidateCostBound := sorry\n\n\
theorem spec_non_vacuous :\n\
    Wrela.Constitution.V3Semantics.NonVacuousV3 ({spec_term}) := sorry\n"
    ))
}

/// Emits a lossless v3/v4/v5 refutation `Challenge.lean` targeting
/// `Wrela.Constitution.V3Semantics.SpecImpossibleV3`.
pub fn emit_v3_refute_challenge_lean(spec: &LoweredSpecV3) -> String {
    let spec_term = emit_v3_spec_lean(spec);
    format!(
        "import Wrela.Constitution.V3Semantics\n\n\
theorem spec_impossible :\n\
    Wrela.Constitution.V3Semantics.SpecImpossibleV3 ({spec_term}) := sorry\n"
    )
}
