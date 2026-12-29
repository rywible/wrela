use std::fmt;
use std::fmt::Write;

use crate::ast::SpecError;
use crate::checker::{
    ArithOp, BudgetExpr, CmpOp, DeployBudgetSpec, LoweredComposeSpec, LoweredEmitDef,
    LoweredExposedEffect, LoweredExposedHandler, LoweredExtBinOp, LoweredExtComposeSpec,
    LoweredExtCrnRule, LoweredExtCrnSpec, LoweredExtDefDecl, LoweredExtDurability,
    LoweredExtEffectDecl, LoweredExtEnumDecl, LoweredExtExposedHandler, LoweredExtExpr,
    LoweredExtExternPort, LoweredExtHandlerDef, LoweredExtHyperClause, LoweredExtLValue,
    LoweredExtMachineSpec, LoweredExtParamDecl, LoweredExtProtocolSpec, LoweredExtPureSpec,
    LoweredExtRecoverClause, LoweredExtRelateSpec, LoweredExtRoundtrip, LoweredExtRouteEdge,
    LoweredExtSecrecy, LoweredExtStateDecl, LoweredExtStmt, LoweredExtStreamSpec,
    LoweredExtStructDecl, LoweredExtType, LoweredExtUnOp, LoweredExtVarDecl, LoweredExtendedSpec,
    LoweredHandlerDef, LoweredMachineSpec, LoweredPickDef, LoweredPureSpec, LoweredRouteEdge,
    LoweredSpec, LoweredStateUpdate, StateFieldMeta, TiePolicy, WExpr, WPred, ceil_div_u128_exact,
    gcd_u128, nat_log2,
};

/// Maximum RV64IM instruction count between `CODE_BASE` (`0x80000000`) and `START_ADDR` (`0x80000ff0`).
pub const MAX_PROGRAM_WORDS: usize = 1020;

/// Maximum RV64IM instruction count for the `rv64im_standard_16m` profile (256 KiB code).
pub const STANDARD_16M_MAX_PROGRAM_WORDS: usize = 65_536;

/// Maximum RV64IM instruction count for the `rv64im_bulk_64m` profile (1 MiB code).
pub const BULK_64M_MAX_PROGRAM_WORDS: usize = 262_144;

/// Maximum RV64IM instruction count for extended challenges, matching `MAX_PROGRAM_WORDS = 1020`
/// (`WrelaCore.Constitution.ExtendedSpec.MAX_CODE_WORDS = 1020`, fitting between `CODE_BASE` `0x80000000`
/// and `START_ADDR` `0x80000ff0`).
pub const MAX_EXT_PROGRAM_WORDS: usize = MAX_PROGRAM_WORDS;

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

/// Four-axis monotone RV64IM instruction cost vector matching `WrelaCore.Isa.Rv64.CostVec`.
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
/// matching `WrelaCore.Constitution.AxisBound`.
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
        let quad_part =
            (self.quad_mul as u128).saturating_mul((n as u128).saturating_mul(n as u128));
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

/// Unified four-axis monotone RV64IM cost bound matching `WrelaCore.Constitution.CostBound`.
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

    /// Renders this bound as a Lean 4 structure literal for `WrelaCore.Constitution.CostBound`.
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
                    quad_mul =
                        quad_mul
                            .checked_add(1)
                            .ok_or_else(|| SpecError::InvalidCostBound {
                                message: "quadratic cost coefficient overflow".to_string(),
                            })?;
                } else if is_log2_n_token(f0) {
                    log_mul =
                        log_mul
                            .checked_add(1)
                            .ok_or_else(|| SpecError::InvalidCostBound {
                                message: "logarithmic cost coefficient overflow".to_string(),
                            })?;
                } else {
                    let c = parse_u64_coeff(f0, "constant")?;
                    const_val =
                        const_val
                            .checked_add(c)
                            .ok_or_else(|| SpecError::InvalidCostBound {
                                message: "constant cost term overflow".to_string(),
                            })?;
                }
            }
            ["n", "n"] => {
                quad_mul = quad_mul
                    .checked_add(1)
                    .ok_or_else(|| SpecError::InvalidCostBound {
                        message: "quadratic cost coefficient overflow".to_string(),
                    })?;
            }
            [coeff_s, "n^2"] => {
                let c = parse_u64_coeff(coeff_s, "quadratic")?;
                quad_mul = quad_mul
                    .checked_add(c)
                    .ok_or_else(|| SpecError::InvalidCostBound {
                        message: "quadratic cost coefficient overflow".to_string(),
                    })?;
            }
            [coeff_s, rhs] if is_log2_n_token(rhs) => {
                let c = parse_u64_coeff(coeff_s, "logarithmic")?;
                log_mul = log_mul
                    .checked_add(c)
                    .ok_or_else(|| SpecError::InvalidCostBound {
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
                quad_mul = quad_mul
                    .checked_add(c)
                    .ok_or_else(|| SpecError::InvalidCostBound {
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
    let new_num = a
        .checked_add(b)
        .ok_or_else(|| SpecError::InvalidCostBound {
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
// Unified Open-World Lean 4.37.1 Emitter (`WrelaCore.Semantics.WrelaSpec`)
// ---------------------------------------------------------------------------

fn arith_op_lean(op: ArithOp) -> &'static str {
    match op {
        ArithOp::Add => "WrelaCore.Semantics.ArithOp.add",
        ArithOp::Sub => "WrelaCore.Semantics.ArithOp.sub",
        ArithOp::Mul => "WrelaCore.Semantics.ArithOp.mul",
        ArithOp::Div => "WrelaCore.Semantics.ArithOp.div",
        ArithOp::Mod => "WrelaCore.Semantics.ArithOp.mod",
        ArithOp::BitAnd => "WrelaCore.Semantics.ArithOp.bitAnd",
        ArithOp::BitOr => "WrelaCore.Semantics.ArithOp.bitOr",
        ArithOp::BitXor => "WrelaCore.Semantics.ArithOp.bitXor",
        ArithOp::Shl => "WrelaCore.Semantics.ArithOp.shl",
        ArithOp::Shr => "WrelaCore.Semantics.ArithOp.shr",
        ArithOp::Min => "WrelaCore.Semantics.ArithOp.min",
        ArithOp::Max => "WrelaCore.Semantics.ArithOp.max",
    }
}

fn cmp_op_lean(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "WrelaCore.Semantics.CmpOp.eq",
        CmpOp::Ne => "WrelaCore.Semantics.CmpOp.ne",
        CmpOp::Lt => "WrelaCore.Semantics.CmpOp.lt",
        CmpOp::Le => "WrelaCore.Semantics.CmpOp.le",
        CmpOp::Gt => "WrelaCore.Semantics.CmpOp.gt",
        CmpOp::Ge => "WrelaCore.Semantics.CmpOp.ge",
    }
}

fn tie_policy_lean(tie: TiePolicy) -> &'static str {
    match tie {
        TiePolicy::Any => "WrelaCore.Semantics.TiePolicy.any",
        TiePolicy::Smallest => "WrelaCore.Semantics.TiePolicy.smallest",
        TiePolicy::Largest => "WrelaCore.Semantics.TiePolicy.largest",
    }
}

fn emit_u64_lit(out: &mut String, v: u64) {
    let _ = write!(out, "{v}#64");
}

fn emit_wexpr(out: &mut String, expr: &WExpr) {
    match expr {
        WExpr::Lit(v) => {
            out.push_str("(WrelaCore.Semantics.WExpr.lit ");
            emit_u64_lit(out, *v);
            out.push(')');
        }
        WExpr::Scalar(idx) => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.scalar {idx})");
        }
        WExpr::ArrLen(idx) => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.arrLen {idx})");
        }
        WExpr::ArrElem { arr_idx, idx } => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.arrElem {arr_idx} ");
            emit_wexpr(out, idx);
            out.push(')');
        }
        WExpr::OutWord(idx) => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.outWord {idx})");
        }
        WExpr::State { field_idx, idx } => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.state {field_idx} ");
            emit_wexpr(out, idx);
            out.push(')');
        }
        WExpr::OldState { field_idx, idx } => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.oldState {field_idx} ");
            emit_wexpr(out, idx);
            out.push(')');
        }
        WExpr::BVar(depth) => {
            let _ = write!(out, "(WrelaCore.Semantics.WExpr.bvar {depth})");
        }
        WExpr::BinOp { op, lhs, rhs } => {
            let _ = write!(
                out,
                "(WrelaCore.Semantics.WExpr.binOp {} ",
                arith_op_lean(*op)
            );
            emit_wexpr(out, lhs);
            out.push(' ');
            emit_wexpr(out, rhs);
            out.push(')');
        }
        WExpr::Bit { word, bit_idx } => {
            out.push_str("(WrelaCore.Semantics.WExpr.bit ");
            emit_wexpr(out, word);
            out.push(' ');
            emit_wexpr(out, bit_idx);
            out.push(')');
        }
        WExpr::SetBit { word, bit_idx } => {
            out.push_str("(WrelaCore.Semantics.WExpr.setBit ");
            emit_wexpr(out, word);
            out.push(' ');
            emit_wexpr(out, bit_idx);
            out.push(')');
        }
        WExpr::ClearBit { word, bit_idx } => {
            out.push_str("(WrelaCore.Semantics.WExpr.clearBit ");
            emit_wexpr(out, word);
            out.push(' ');
            emit_wexpr(out, bit_idx);
            out.push(')');
        }
        WExpr::Popcount(word) => {
            out.push_str("(WrelaCore.Semantics.WExpr.popcount ");
            emit_wexpr(out, word);
            out.push(')');
        }
        WExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            out.push_str("(WrelaCore.Semantics.WExpr.ite ");
            emit_wpred(out, cond);
            out.push(' ');
            emit_wexpr(out, then_expr);
            out.push(' ');
            emit_wexpr(out, else_expr);
            out.push(')');
        }
        WExpr::LetIn { val, body } => {
            out.push_str("(WrelaCore.Semantics.WExpr.letIn ");
            emit_wexpr(out, val);
            out.push(' ');
            emit_wexpr(out, body);
            out.push(')');
        }
        WExpr::SumRange { lo, hi, body } => {
            out.push_str("(WrelaCore.Semantics.WExpr.sumRange ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wexpr(out, body);
            out.push(')');
        }
        WExpr::CountRange { lo, hi, body } => {
            out.push_str("(WrelaCore.Semantics.WExpr.countRange ");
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
        WPred::Tt => out.push_str("WrelaCore.Semantics.WPred.tt"),
        WPred::Ff => out.push_str("WrelaCore.Semantics.WPred.ff"),
        WPred::Cmp { op, lhs, rhs } => {
            let _ = write!(out, "(WrelaCore.Semantics.WPred.cmp {} ", cmp_op_lean(*op));
            emit_wexpr(out, lhs);
            out.push(' ');
            emit_wexpr(out, rhs);
            out.push(')');
        }
        WPred::Not(p) => {
            out.push_str("(WrelaCore.Semantics.WPred.not ");
            emit_wpred(out, p);
            out.push(')');
        }
        WPred::And(p, q) => {
            out.push_str("(WrelaCore.Semantics.WPred.and ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::Or(p, q) => {
            out.push_str("(WrelaCore.Semantics.WPred.or ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::Imp(p, q) => {
            out.push_str("(WrelaCore.Semantics.WPred.imp ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::Iff(p, q) => {
            out.push_str("(WrelaCore.Semantics.WPred.iff ");
            emit_wpred(out, p);
            out.push(' ');
            emit_wpred(out, q);
            out.push(')');
        }
        WPred::ForallR { lo, hi, body } => {
            out.push_str("(WrelaCore.Semantics.WPred.forallR ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wpred(out, body);
            out.push(')');
        }
        WPred::ExistsR { lo, hi, body } => {
            out.push_str("(WrelaCore.Semantics.WPred.existsR ");
            emit_wexpr(out, lo);
            out.push(' ');
            emit_wexpr(out, hi);
            out.push(' ');
            emit_wpred(out, body);
            out.push(')');
        }
        WPred::LetIn { val, body } => {
            out.push_str("(WrelaCore.Semantics.WPred.letIn ");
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

/// Emits the canonical parenthesized `WrelaCore.Semantics.WrelaSpec` constructor term matching
/// `lean/core/WrelaCore/Semantics.lean`.
pub fn emit_wrela_spec_lean(spec: &LoweredSpec) -> String {
    let mut out = String::new();
    match spec {
        LoweredSpec::Pure(p) => {
            out.push_str("(WrelaCore.Semantics.WrelaSpec.pure ");
            emit_pure_def(&mut out, p);
            out.push(')');
        }
        LoweredSpec::Machine(m) => {
            out.push_str("(WrelaCore.Semantics.WrelaSpec.machine ");
            emit_machine_def(&mut out, m);
            out.push(')');
        }
        LoweredSpec::Compose(c) => {
            out.push_str("(WrelaCore.Semantics.WrelaSpec.compose ");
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
        "import WrelaCore.Constitution.Bridge\n\n\
def candidateWords : List (BitVec 32) := sorry\n\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem candidate_words_exact :\n\
    candidateWords = [{words_list}] := sorry\n\n\
theorem candidate_cost_exact :\n\
    candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n\
    WrelaCore.Constitution.TotalCorrect {spec_term} candidateWords candidateCostBound := sorry\n\n\
theorem candidate_budget_ok :\n\
    WrelaCore.Constitution.WithinBudget {spec_term} candidateCostBound := sorry\n\n\
theorem spec_non_vacuous :\n\
    WrelaCore.Constitution.NonVacuous {spec_term} := sorry\n"
    ))
}

/// Encodes a `CostBound` as 20 `U64` words matching `WrelaCore.Constitution.decodeCostBoundWire`:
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
/// `WrelaCore.Constitution.decodeSpecWire`.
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
// Split extended Structural TLV Wire Encoders
// (`encode_behavior_wire_tlv` vs `encode_deploy_wire`)
// ---------------------------------------------------------------------------

use std::collections::{HashMap, HashSet};

use crate::ast::{
    AssumeClause, BinOp, BudgetClause, BudgetDim, BudgetExprAst, BudgetTerm, ChannelMode,
    ChunkStmt, ComposeEnsureClause, ComposeSpec, CrnSpec, DeadlineClause, DefDecl, DefaultKind,
    DefaultsBlock, DeployBlock, DeployMetricValue, DimExpr, Durability, EntropyDecl, EnumDecl,
    Expr, ExternPortDecl, FaultModel, HandlerStmt, HyperBody, HyperClause, HyperpropertyBlock,
    InductiveDecl, LValue, LValueSegment, MachineSpec, NetworkModel, OnHandler, ParamDecl,
    PickTiePolicy, ProtocolBlock, PureSpec, PureTiePolicy, RelateSpec, ReplyKind, Secrecy,
    SpecFile, StateDecl, StreamSpec, StructDecl, TargetOptValue, TopItem, TypeExpr, UseVocabDecl,
    VarDecl, VocabBlock, VocabItem, WithinStepsBound,
};
use crate::checker::{ExtendedSpecKind, ExtendedSpecMeta, target_wire_id};
use crate::sha256::{BehaviorId, sha256};

/// Pushes all 4 little-endian `u64` words of a full 256-bit SHA-256 digest (zero truncation!).
fn push_digest_256(out: &mut Vec<u64>, bytes: &[u8; 32]) {
    out.push(u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]));
    out.push(u64::from_le_bytes([
        bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ]));
    out.push(u64::from_le_bytes([
        bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
    ]));
    out.push(u64::from_le_bytes([
        bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
    ]));
}

/// Pushes the full 256-bit SHA-256 digest of a UTF-8 string as 4 little-endian `u64` words.
fn push_hash_256(out: &mut Vec<u64>, s: &str) {
    let d = sha256(s.as_bytes());
    push_digest_256(out, d.as_bytes());
}

fn push_opt_hash_256(out: &mut Vec<u64>, opt: Option<&str>) {
    match opt {
        Some(s) => {
            out.push(1);
            push_hash_256(out, s);
        }
        None => out.push(0),
    }
}

fn encode_dim_wire(out: &mut Vec<u64>, dim: &DimExpr) {
    match dim {
        DimExpr::Lit(v) => {
            out.push(0);
            out.push(*v);
        }
        DimExpr::Param(name) => {
            out.push(1);
            push_hash_256(out, name);
        }
    }
}

fn encode_opt_dim_wire(out: &mut Vec<u64>, opt: Option<&crate::ast::Spanned<DimExpr>>) {
    match opt {
        Some(d) => {
            out.push(1);
            encode_dim_wire(out, &d.node);
        }
        None => out.push(0),
    }
}

/// Encodes `TypeExpr` structurally using `TypeWire` tags `0..21` with grade header
/// `(qty << 2) | sec` (`qty: 0=Unrestricted, 1=Linear`; `sec: 0=Public, 1=Secret`),
/// per `wrela/GRAMMAR.md` §6.1–§6.2.
fn encode_type_wire(out: &mut Vec<u64>, ty: &TypeExpr) {
    let mut is_linear = false;
    let mut is_secret = false;
    let mut cur = ty;
    while let TypeExpr::Graded {
        linear,
        inner,
        secrecy,
    } = cur
    {
        if *linear {
            is_linear = true;
        }
        if matches!(secrecy, Some(Secrecy::Secret)) {
            is_secret = true;
        }
        cur = &inner.node;
    }
    let grade = (u64::from(is_linear) << 2) | u64::from(is_secret);
    out.push(grade);

    match cur {
        TypeExpr::U64 => out.push(0),
        TypeExpr::Bool => out.push(1),
        TypeExpr::Unit => out.push(2),
        TypeExpr::U8 => out.push(3),
        TypeExpr::I64 => out.push(4),
        TypeExpr::Rat => out.push(5),
        TypeExpr::Real { eps } => {
            out.push(6);
            match eps {
                None => out.push(0),
                Some(r) => {
                    let (n, den) = r.normalized_parts();
                    out.push(1);
                    out.push(n as u64);
                    out.push(den);
                }
            }
        }
        TypeExpr::Fixed { scale } => {
            out.push(7);
            out.push(*scale);
        }
        TypeExpr::Entropy => out.push(8),
        TypeExpr::Bytes { min_len, max_len } => {
            out.push(9);
            encode_opt_dim_wire(out, min_len.as_ref());
            encode_opt_dim_wire(out, max_len.as_ref());
        }
        TypeExpr::ArrayU64 { min_len, max_len } => {
            out.push(10);
            encode_type_wire(out, &TypeExpr::U64);
            encode_dim_wire(out, &min_len.node);
            encode_dim_wire(out, &max_len.node);
        }
        TypeExpr::Array {
            elem,
            min_len,
            max_len,
        } => {
            out.push(10);
            encode_type_wire(out, &elem.node);
            encode_dim_wire(out, &min_len.node);
            encode_dim_wire(out, &max_len.node);
        }
        TypeExpr::Bitset { width } => {
            out.push(11);
            encode_dim_wire(out, &width.node);
        }
        TypeExpr::Map { key, val, cap } => {
            out.push(12);
            encode_type_wire(out, &key.node);
            encode_type_wire(out, &val.node);
            encode_opt_dim_wire(out, cap.as_ref());
        }
        TypeExpr::Set { elem, cap } => {
            out.push(13);
            encode_type_wire(out, &elem.node);
            encode_opt_dim_wire(out, cap.as_ref());
        }
        TypeExpr::Option { inner } => {
            out.push(14);
            encode_type_wire(out, &inner.node);
        }
        TypeExpr::Result { ok, err } => {
            out.push(15);
            encode_type_wire(out, &ok.node);
            match err {
                Some(e) => {
                    out.push(1);
                    encode_type_wire(out, &e.node);
                }
                None => out.push(0),
            }
        }
        TypeExpr::Dist { inner } => {
            out.push(16);
            encode_type_wire(out, &inner.node);
        }
        TypeExpr::Bag { species, cap } => {
            out.push(17);
            push_hash_256(out, &species.node);
            encode_opt_dim_wire(out, cap.as_ref());
        }
        TypeExpr::Chan { elem } => {
            out.push(18);
            encode_type_wire(out, &elem.node);
        }
        TypeExpr::Spec { level } => {
            out.push(19);
            match level {
                Some(l) => {
                    out.push(1);
                    out.push(*l);
                }
                None => out.push(0),
            }
        }
        TypeExpr::Cert => out.push(20),
        TypeExpr::Named(name) => {
            out.push(21);
            push_hash_256(out, name);
        }
        TypeExpr::Graded { .. } => unreachable!("graded stripped above"),
    }
}

fn encode_var_decl_wire(out: &mut Vec<u64>, v: &VarDecl) {
    push_hash_256(out, &v.name.node);
    encode_type_wire(out, &v.ty.node);
}

fn encode_binop_wire(op: BinOp) -> u64 {
    match op {
        BinOp::Iff => 0,
        BinOp::Implies => 1,
        BinOp::Or => 2,
        BinOp::And => 3,
        BinOp::Eq => 4,
        BinOp::Ne => 5,
        BinOp::Lt => 6,
        BinOp::Le => 7,
        BinOp::Gt => 8,
        BinOp::Ge => 9,
        BinOp::BitOr => 10,
        BinOp::BitXor => 11,
        BinOp::BitAnd => 12,
        BinOp::Shl => 13,
        BinOp::Shr => 14,
        BinOp::Add => 15,
        BinOp::Sub => 16,
        BinOp::Mul => 17,
        BinOp::Div => 18,
        BinOp::Mod => 19,
    }
}

fn encode_ast_expr_wire(out: &mut Vec<u64>, expr: &Expr) {
    match expr {
        Expr::Int(v) => {
            out.push(0);
            out.push(*v);
        }
        Expr::Bool(b) => {
            out.push(1);
            out.push(u64::from(*b));
        }
        Expr::Unit => out.push(2),
        Expr::Var(v) => {
            out.push(3);
            push_hash_256(out, v);
        }
        Expr::FieldAccess { alias, field } => {
            out.push(4);
            push_hash_256(out, &alias.node);
            push_hash_256(out, &field.node);
        }
        Expr::Index { array, index } => {
            out.push(5);
            push_hash_256(out, &array.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::FieldIndex {
            alias,
            field,
            index,
        } => {
            out.push(6);
            push_hash_256(out, &alias.node);
            push_hash_256(out, &field.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::Len(a) => {
            out.push(7);
            push_hash_256(out, &a.node);
        }
        Expr::LenExpr(e) => {
            out.push(8);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::OldVar(v) => {
            out.push(9);
            push_hash_256(out, &v.node);
        }
        Expr::OldField { alias, field } => {
            out.push(10);
            push_hash_256(out, &alias.node);
            push_hash_256(out, &field.node);
        }
        Expr::OldIndex { array, index } => {
            out.push(11);
            push_hash_256(out, &array.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::OldFieldIndex {
            alias,
            field,
            index,
        } => {
            out.push(12);
            push_hash_256(out, &alias.node);
            push_hash_256(out, &field.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::OldExpr(e) => {
            out.push(13);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::Sum(a) => {
            out.push(14);
            push_hash_256(out, &a.node);
        }
        Expr::SumField { alias, field } => {
            out.push(15);
            push_hash_256(out, &alias.node);
            push_hash_256(out, &field.node);
        }
        Expr::SumExpr(e) => {
            out.push(16);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::SumRange { var, lo, hi, body } => {
            out.push(17);
            push_hash_256(out, &var.node);
            encode_ast_expr_wire(out, &lo.node);
            encode_ast_expr_wire(out, &hi.node);
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::Bit { target, index } => {
            out.push(18);
            encode_ast_expr_wire(out, &target.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::SetBit { target, index } => {
            out.push(19);
            encode_ast_expr_wire(out, &target.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::ClearBit { target, index } => {
            out.push(20);
            encode_ast_expr_wire(out, &target.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::Popcount(target) => {
            out.push(21);
            encode_ast_expr_wire(out, &target.node);
        }
        Expr::Min { lhs, rhs } => {
            out.push(22);
            encode_ast_expr_wire(out, &lhs.node);
            encode_ast_expr_wire(out, &rhs.node);
        }
        Expr::Max { lhs, rhs } => {
            out.push(23);
            encode_ast_expr_wire(out, &lhs.node);
            encode_ast_expr_wire(out, &rhs.node);
        }
        Expr::Log2(inner) => {
            out.push(24);
            encode_ast_expr_wire(out, &inner.node);
        }
        Expr::Count { var, lo, hi, body } => {
            out.push(25);
            push_hash_256(out, &var.node);
            encode_ast_expr_wire(out, &lo.node);
            encode_ast_expr_wire(out, &hi.node);
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::Not(inner) => {
            out.push(26);
            encode_ast_expr_wire(out, &inner.node);
        }
        Expr::Neg(inner) => {
            out.push(27);
            encode_ast_expr_wire(out, &inner.node);
        }
        Expr::BitNot(inner) => {
            out.push(28);
            encode_ast_expr_wire(out, &inner.node);
        }
        Expr::ArrayLit(elems) => {
            out.push(29);
            out.push(elems.len() as u64);
            for e in elems {
                encode_ast_expr_wire(out, &e.node);
            }
        }
        Expr::StructLit { name, fields } => {
            out.push(30);
            push_hash_256(out, &name.node);
            out.push(fields.len() as u64);
            for (k, v) in fields {
                push_hash_256(out, &k.node);
                encode_ast_expr_wire(out, &v.node);
            }
        }
        Expr::EnumVariant {
            enum_name,
            variant,
            args,
        } => {
            out.push(31);
            push_hash_256(out, &enum_name.node);
            push_hash_256(out, &variant.node);
            out.push(args.len() as u64);
            for a in args {
                encode_ast_expr_wire(out, &a.node);
            }
        }
        Expr::Call { name, args } => {
            out.push(32);
            push_hash_256(out, &name.node);
            out.push(args.len() as u64);
            for a in args {
                encode_ast_expr_wire(out, &a.node);
            }
        }
        Expr::PostfixField { base, field } => {
            out.push(33);
            encode_ast_expr_wire(out, &base.node);
            push_hash_256(out, &field.node);
        }
        Expr::PostfixIndex { base, index } => {
            out.push(34);
            encode_ast_expr_wire(out, &base.node);
            encode_ast_expr_wire(out, &index.node);
        }
        Expr::Ite {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push(35);
            encode_ast_expr_wire(out, &cond.node);
            encode_ast_expr_wire(out, &then_branch.node);
            encode_ast_expr_wire(out, &else_branch.node);
        }
        Expr::Let { var, value, body } => {
            out.push(36);
            push_hash_256(out, &var.node);
            encode_ast_expr_wire(out, &value.node);
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::Forall { var, lo, hi, body } => {
            out.push(37);
            push_hash_256(out, &var.node);
            encode_ast_expr_wire(out, &lo.node);
            encode_ast_expr_wire(out, &hi.node);
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::Exists { var, lo, hi, body } => {
            out.push(38);
            push_hash_256(out, &var.node);
            encode_ast_expr_wire(out, &lo.node);
            encode_ast_expr_wire(out, &hi.node);
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::ForallTyped { binders, body } => {
            out.push(39);
            out.push(binders.len() as u64);
            for (v, t) in binders {
                push_hash_256(out, &v.node);
                encode_type_wire(out, &t.node);
            }
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::ExistsTyped { binders, body } => {
            out.push(40);
            out.push(binders.len() as u64);
            for (v, t) in binders {
                push_hash_256(out, &v.node);
                encode_type_wire(out, &t.node);
            }
            encode_ast_expr_wire(out, &body.node);
        }
        Expr::NewChan(ty) => {
            out.push(41);
            encode_type_wire(out, &ty.node);
        }
        Expr::Prob(e) => {
            out.push(42);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::Expected(e) => {
            out.push(43);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::DistOver { target, over } => {
            out.push(44);
            encode_ast_expr_wire(out, &target.node);
            out.push(over.len() as u64);
            for o in over {
                encode_ast_expr_wire(out, &o.node);
            }
        }
        Expr::DoIntervene { run, var, value } => {
            out.push(45);
            push_opt_hash_256(out, run.as_ref().map(|r| r.node.as_str()));
            push_hash_256(out, &var.node);
            encode_ast_expr_wire(out, &value.node);
        }
        Expr::HappensBefore { first, second } => {
            out.push(46);
            encode_ast_expr_wire(out, &first.node);
            encode_ast_expr_wire(out, &second.node);
        }
        Expr::Always(e) => {
            out.push(47);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::Eventually(e) => {
            out.push(48);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::Until { lhs, rhs } => {
            out.push(49);
            encode_ast_expr_wire(out, &lhs.node);
            encode_ast_expr_wire(out, &rhs.node);
        }
        Expr::Fair(e) => {
            out.push(50);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::Knows { principal, pred } => {
            out.push(51);
            push_hash_256(out, &principal.node);
            encode_ast_expr_wire(out, &pred.node);
        }
        Expr::CommonKnowledge(e) => {
            out.push(52);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::FrameOwns(e) => {
            out.push(53);
            encode_ast_expr_wire(out, &e.node);
        }
        Expr::FrameRegion { base, len } => {
            out.push(54);
            encode_ast_expr_wire(out, &base.node);
            encode_ast_expr_wire(out, &len.node);
        }
        Expr::FrameEmp => out.push(55),
        Expr::FrameDisjoint { lhs, rhs } => {
            out.push(56);
            encode_ast_expr_wire(out, &lhs.node);
            encode_ast_expr_wire(out, &rhs.node);
        }
        Expr::Binary { op, lhs, rhs } => {
            out.push(57);
            out.push(encode_binop_wire(*op));
            encode_ast_expr_wire(out, &lhs.node);
            encode_ast_expr_wire(out, &rhs.node);
        }
    }
}

fn encode_lvalue_wire(out: &mut Vec<u64>, lv: &LValue) {
    match lv {
        LValue::Var(v) => {
            out.push(0);
            push_hash_256(out, &v.node);
        }
        LValue::Index { array, index, .. } => {
            out.push(1);
            push_hash_256(out, &array.node);
            encode_ast_expr_wire(out, &index.node);
        }
        LValue::Chain { base, segments, .. } => {
            out.push(2);
            push_hash_256(out, &base.node);
            out.push(segments.len() as u64);
            for seg in segments {
                match seg {
                    LValueSegment::Field(f) => {
                        out.push(0);
                        push_hash_256(out, &f.node);
                    }
                    LValueSegment::Index(idx) => {
                        out.push(1);
                        encode_ast_expr_wire(out, &idx.node);
                    }
                }
            }
        }
    }
}

fn encode_handler_stmts_wire(out: &mut Vec<u64>, stmts: &[HandlerStmt]) {
    let semantic_count = stmts
        .iter()
        .filter(|s| !matches!(s, HandlerStmt::Label(_)))
        .count();
    out.push(semantic_count as u64);
    for stmt in stmts {
        match stmt {
            HandlerStmt::Require(e) => {
                out.push(0);
                encode_ast_expr_wire(out, &e.node);
            }
            HandlerStmt::Ensure(e) => {
                out.push(1);
                encode_ast_expr_wire(out, &e.node);
            }
            HandlerStmt::Let { name, value, .. } => {
                out.push(2);
                push_hash_256(out, &name.node);
                encode_ast_expr_wire(out, &value.node);
            }
            HandlerStmt::Pick {
                var,
                lo,
                hi,
                pred,
                tie,
                ..
            } => {
                out.push(3);
                push_hash_256(out, &var.node);
                encode_ast_expr_wire(out, &lo.node);
                encode_ast_expr_wire(out, &hi.node);
                encode_ast_expr_wire(out, &pred.node);
                let tie_id = match tie {
                    None | Some(PickTiePolicy::Any) => 0,
                    Some(PickTiePolicy::Smallest) => 1,
                    Some(PickTiePolicy::Largest) => 2,
                };
                out.push(tie_id);
            }
            HandlerStmt::Declassify {
                expr,
                to_principal,
                when_cond,
                ..
            } => {
                out.push(4);
                encode_ast_expr_wire(out, &expr.node);
                push_opt_hash_256(out, to_principal.as_ref().map(|p| p.node.as_str()));
                match when_cond {
                    Some(w) => {
                        out.push(1);
                        encode_ast_expr_wire(out, &w.node);
                    }
                    None => out.push(0),
                }
            }
            HandlerStmt::PersistBarrier { .. } => {
                out.push(5);
            }
            HandlerStmt::Next { target, value, .. } => {
                out.push(6);
                encode_lvalue_wire(out, target);
                encode_ast_expr_wire(out, &value.node);
            }
            HandlerStmt::Emit { port, args, .. } => {
                out.push(7);
                push_hash_256(out, &port.node);
                out.push(args.len() as u64);
                for a in args {
                    encode_ast_expr_wire(out, &a.node);
                }
            }
            HandlerStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                out.push(8);
                encode_ast_expr_wire(out, &cond.node);
                encode_handler_stmts_wire(out, then_body);
                match else_body {
                    Some(eb) => {
                        out.push(1);
                        encode_handler_stmts_wire(out, eb);
                    }
                    None => out.push(0),
                }
            }
            HandlerStmt::Reply { kind, .. } => match kind {
                ReplyKind::Ok(e) => {
                    out.push(9);
                    encode_ast_expr_wire(out, &e.node);
                }
                ReplyKind::Reject => {
                    out.push(10);
                }
            },
            HandlerStmt::Label(_) => {
                // Untrusted prose labels are strictly excluded from BehaviorWire.
            }
        }
    }
}

fn encode_chunk_stmts_wire(out: &mut Vec<u64>, stmts: &[ChunkStmt]) {
    let semantic_count = stmts
        .iter()
        .filter(|s| !matches!(s, ChunkStmt::Label(_)))
        .count();
    out.push(semantic_count as u64);
    for stmt in stmts {
        match stmt {
            ChunkStmt::Require(e) => {
                out.push(0);
                encode_ast_expr_wire(out, &e.node);
            }
            ChunkStmt::Let { name, value, .. } => {
                out.push(1);
                push_hash_256(out, &name.node);
                encode_ast_expr_wire(out, &value.node);
            }
            ChunkStmt::Next { target, value, .. } => {
                out.push(2);
                encode_lvalue_wire(out, target);
                encode_ast_expr_wire(out, &value.node);
            }
            ChunkStmt::Ensure(e) => {
                out.push(3);
                encode_ast_expr_wire(out, &e.node);
            }
            ChunkStmt::Emit { port, args, .. } => {
                out.push(4);
                push_hash_256(out, &port.node);
                out.push(args.len() as u64);
                for a in args {
                    encode_ast_expr_wire(out, &a.node);
                }
            }
            ChunkStmt::Reply { value, .. } => {
                out.push(5);
                encode_ast_expr_wire(out, &value.node);
            }
            ChunkStmt::Label(_) => {}
        }
    }
}

fn encode_use_vocab_wire(out: &mut Vec<u64>, uv: &UseVocabDecl) {
    push_hash_256(out, &uv.name.node);
    push_opt_hash_256(out, uv.alias.as_ref().map(|a| a.node.as_str()));
}

fn encode_param_wire(out: &mut Vec<u64>, p: &ParamDecl) {
    push_hash_256(out, &p.name.node);
    encode_type_wire(out, &p.ty.node);
    encode_ast_expr_wire(out, &p.expr.node);
}

fn encode_struct_wire(out: &mut Vec<u64>, st: &StructDecl) {
    out.push(u64::from(st.is_linear));
    push_hash_256(out, &st.name.node);
    out.push(st.fields.len() as u64);
    for f in &st.fields {
        encode_var_decl_wire(out, f);
    }
}

fn encode_enum_wire(out: &mut Vec<u64>, en: &EnumDecl) {
    push_hash_256(out, &en.name.node);
    out.push(en.variants.len() as u64);
    for v in &en.variants {
        push_hash_256(out, &v.name.node);
        out.push(v.payload_types.len() as u64);
        for pt in &v.payload_types {
            encode_type_wire(out, &pt.node);
        }
    }
}

fn encode_def_wire(out: &mut Vec<u64>, d: &DefDecl) {
    push_hash_256(out, &d.name.node);
    out.push(d.params.len() as u64);
    for p in &d.params {
        encode_var_decl_wire(out, p);
    }
    encode_type_wire(out, &d.ret_ty.node);
    encode_ast_expr_wire(out, &d.body.node);
}

fn encode_inductive_wire(out: &mut Vec<u64>, ind: &InductiveDecl) {
    push_hash_256(out, &ind.name.node);
    out.push(ind.params.len() as u64);
    for p in &ind.params {
        encode_var_decl_wire(out, p);
    }
    out.push(ind.rules.len() as u64);
    for r in &ind.rules {
        push_hash_256(out, &r.name.node);
        encode_ast_expr_wire(out, &r.body.node);
    }
}

fn encode_assume_wire(out: &mut Vec<u64>, a: &AssumeClause) {
    // Untrusted `a.label` is strictly excluded from BehaviorWire!
    encode_ast_expr_wire(out, &a.expr.node);
}

fn encode_extern_port_wire(out: &mut Vec<u64>, ep: &ExternPortDecl) {
    push_hash_256(out, &ep.name.node);
    out.push(ep.effects.len() as u64);
    for eff in &ep.effects {
        push_hash_256(out, &eff.name.node);
        out.push(eff.params.len() as u64);
        for p in &eff.params {
            encode_var_decl_wire(out, p);
        }
    }
    out.push(ep.events.len() as u64);
    for ev in &ep.events {
        push_hash_256(out, &ev.name.node);
        out.push(ev.params.len() as u64);
        for p in &ev.params {
            encode_var_decl_wire(out, p);
        }
    }
    out.push(ep.assumes.len() as u64);
    for a in &ep.assumes {
        encode_assume_wire(out, a);
    }
}

fn encode_entropy_wire(out: &mut Vec<u64>, ent: &EntropyDecl) {
    push_hash_256(out, &ent.name.node);
    encode_opt_dim_wire(out, ent.len.as_ref());
}

fn encode_state_wire(out: &mut Vec<u64>, s: &StateDecl) {
    out.push(match s.durability {
        Durability::Durable => 0,
        Durability::Ephemeral => 1,
    });
    push_hash_256(out, &s.name.node);
    encode_type_wire(out, &s.ty.node);
    match &s.init {
        Some(e) => {
            out.push(1);
            encode_ast_expr_wire(out, &e.node);
        }
        None => out.push(0),
    }
}

fn encode_hyper_body_wire(out: &mut Vec<u64>, body: &HyperBody) {
    match body {
        HyperBody::ForallRuns { run1, run2, body } => {
            out.push(0);
            push_hash_256(out, &run1.node);
            push_hash_256(out, &run2.node);
            encode_ast_expr_wire(out, &body.node);
        }
        HyperBody::ConstantTime => out.push(1),
        HyperBody::DiffPrivate(r) => {
            let (n, den) = r.normalized_parts();
            out.push(2);
            out.push(n as u64);
            out.push(den);
        }
    }
}

fn encode_hyper_wire(out: &mut Vec<u64>, h: &HyperClause) {
    encode_hyper_body_wire(out, &h.body);
}

fn encode_handler_wire(out: &mut Vec<u64>, h: &OnHandler) {
    push_hash_256(out, &h.name.node);
    out.push(h.params.len() as u64);
    for p in &h.params {
        encode_var_decl_wire(out, p);
    }
    encode_type_wire(out, &h.ok_type.node);
    encode_handler_stmts_wire(out, &h.body);
}

fn encode_vocab_wire(out: &mut Vec<u64>, vb: &VocabBlock) {
    push_hash_256(out, &vb.name.node);
    let semantic_count = vb
        .items
        .iter()
        .filter(|vi| !matches!(vi, VocabItem::Label(_)))
        .count();
    out.push(semantic_count as u64);
    for vi in &vb.items {
        match vi {
            VocabItem::UseVocab(uv) => {
                out.push(0);
                encode_use_vocab_wire(out, uv);
            }
            VocabItem::Param(p) => {
                out.push(1);
                encode_param_wire(out, p);
            }
            VocabItem::Struct(st) => {
                out.push(2);
                encode_struct_wire(out, st);
            }
            VocabItem::Enum(en) => {
                out.push(3);
                encode_enum_wire(out, en);
            }
            VocabItem::Def(d) => {
                out.push(4);
                encode_def_wire(out, d);
            }
            VocabItem::Inductive(ind) => {
                out.push(5);
                encode_inductive_wire(out, ind);
            }
            VocabItem::ExternPort(ep) => {
                out.push(6);
                encode_extern_port_wire(out, ep);
            }
            VocabItem::Assume(a) => {
                out.push(7);
                encode_assume_wire(out, a);
            }
            VocabItem::Invariant(inv) => {
                out.push(8);
                encode_ast_expr_wire(out, &inv.node);
            }
            VocabItem::Label(_) => {}
        }
    }
}

fn encode_defaults_wire(out: &mut Vec<u64>, d: &DefaultsBlock) {
    push_hash_256(out, &d.name.node);
    out.push(d.entries.len() as u64);
    for e in &d.entries {
        out.push(match e.kind {
            DefaultKind::Core => 0,
            DefaultKind::Default => 1,
        });
        push_hash_256(out, &e.name.node);
        out.push(u64::from(e.value));
    }
}

fn encode_pure_wire(out: &mut Vec<u64>, p: &PureSpec) {
    push_hash_256(out, &p.name.node);
    out.push(p.vocab_uses.len() as u64);
    for uv in &p.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    out.push(p.params.len() as u64);
    for pr in &p.params {
        encode_param_wire(out, pr);
    }
    out.push(p.inputs.len() as u64);
    for inp in &p.inputs {
        encode_var_decl_wire(out, inp);
    }
    out.push(p.entropies.len() as u64);
    for ent in &p.entropies {
        encode_entropy_wire(out, ent);
    }
    out.push(p.outputs.len() as u64);
    for o in &p.outputs {
        encode_var_decl_wire(out, o);
    }
    out.push(p.requires.len() as u64);
    for req in &p.requires {
        encode_ast_expr_wire(out, &req.node);
    }
    out.push(p.ensures.len() as u64);
    for ens in &p.ensures {
        encode_ast_expr_wire(out, &ens.node);
    }
    out.push(p.hypers.len() as u64);
    for h in &p.hypers {
        encode_hyper_wire(out, h);
    }
    let tie_id = match p.ties.first().map(|t| t.node) {
        None | Some(PureTiePolicy::Any) => 0,
        Some(PureTiePolicy::SmallestIndex) => 1,
        Some(PureTiePolicy::LargestIndex) => 2,
    };
    out.push(tie_id);
}

fn encode_relate_wire(out: &mut Vec<u64>, r: &RelateSpec) {
    push_hash_256(out, &r.name.node);
    encode_var_decl_wire(out, &r.lhs);
    encode_var_decl_wire(out, &r.rhs);
    out.push(r.vocab_uses.len() as u64);
    for uv in &r.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    out.push(r.params.len() as u64);
    for pr in &r.params {
        encode_param_wire(out, pr);
    }
    out.push(r.requires.len() as u64);
    for req in &r.requires {
        encode_ast_expr_wire(out, &req.node);
    }
    out.push(r.ensures.len() as u64);
    for ens in &r.ensures {
        encode_ast_expr_wire(out, &ens.node);
    }
    out.push(r.roundtrips.len() as u64);
    for rt in &r.roundtrips {
        push_hash_256(out, &rt.name.node);
        encode_ast_expr_wire(out, &rt.expr.node);
    }
    out.push(r.hypers.len() as u64);
    for h in &r.hypers {
        encode_hyper_wire(out, h);
    }
}

fn encode_stream_wire(out: &mut Vec<u64>, s: &StreamSpec) {
    push_hash_256(out, &s.name.node);
    out.push(s.vocab_uses.len() as u64);
    for uv in &s.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    out.push(s.params.len() as u64);
    for pr in &s.params {
        encode_param_wire(out, pr);
    }
    out.push(s.states.len() as u64);
    for st in &s.states {
        encode_state_wire(out, st);
    }
    out.push(s.inputs.len() as u64);
    for inp in &s.inputs {
        encode_var_decl_wire(out, inp);
    }
    out.push(s.entropies.len() as u64);
    for ent in &s.entropies {
        encode_entropy_wire(out, ent);
    }
    out.push(s.outputs.len() as u64);
    for o in &s.outputs {
        encode_var_decl_wire(out, o);
    }
    out.push(s.invariants.len() as u64);
    for inv in &s.invariants {
        encode_ast_expr_wire(out, &inv.node);
    }
    out.push(s.requires.len() as u64);
    for req in &s.requires {
        encode_ast_expr_wire(out, &req.node);
    }
    out.push(s.ensures.len() as u64);
    for ens in &s.ensures {
        encode_ast_expr_wire(out, &ens.node);
    }
    match &s.chunk {
        Some(ch) => {
            out.push(1);
            encode_chunk_stmts_wire(out, &ch.body);
        }
        None => out.push(0),
    }
    // STRICT BehaviorId separation: ONLY boolean existence flag (`productive`), NEVER numeric B!
    let productive = matches!(
        s.within_steps.as_ref().map(|w| &w.bound),
        Some(WithinStepsBound::Finite(_))
    );
    out.push(u64::from(productive));
    out.push(s.hypers.len() as u64);
    for h in &s.hypers {
        encode_hyper_wire(out, h);
    }
}

fn encode_machine_wire(out: &mut Vec<u64>, m: &MachineSpec) {
    push_hash_256(out, &m.name.node);
    out.push(m.vocab_uses.len() as u64);
    for uv in &m.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    out.push(m.params.len() as u64);
    for pr in &m.params {
        encode_param_wire(out, pr);
    }
    out.push(m.states.len() as u64);
    for st in &m.states {
        encode_state_wire(out, st);
    }
    out.push(m.entropies.len() as u64);
    for ent in &m.entropies {
        encode_entropy_wire(out, ent);
    }
    out.push(m.effects.len() as u64);
    for eff in &m.effects {
        push_hash_256(out, &eff.name.node);
        out.push(eff.params.len() as u64);
        for p in &eff.params {
            encode_var_decl_wire(out, p);
        }
    }
    out.push(m.extern_ports.len() as u64);
    for ep in &m.extern_ports {
        encode_extern_port_wire(out, ep);
    }
    out.push(m.assumes.len() as u64);
    for a in &m.assumes {
        encode_assume_wire(out, a);
    }
    out.push(m.odes.len() as u64);
    for ode in &m.odes {
        push_hash_256(out, &ode.var.node);
        encode_ast_expr_wire(out, &ode.rhs.node);
    }
    out.push(m.recovers.len() as u64);
    for rec in &m.recovers {
        out.push(rec.steps);
        push_opt_hash_256(out, rec.via_handler.as_ref().map(|v| v.node.as_str()));
    }
    out.push(m.invariants.len() as u64);
    for inv in &m.invariants {
        encode_ast_expr_wire(out, &inv.node);
    }
    out.push(m.hypers.len() as u64);
    for h in &m.hypers {
        encode_hyper_wire(out, h);
    }
    out.push(m.handlers.len() as u64);
    for h in &m.handlers {
        encode_handler_wire(out, h);
    }
}

fn encode_protocol_wire(out: &mut Vec<u64>, pr: &ProtocolBlock) {
    push_hash_256(out, &pr.name.node);
    out.push(pr.vocab_uses.len() as u64);
    for uv in &pr.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    out.push(pr.params.len() as u64);
    for p in &pr.params {
        encode_param_wire(out, p);
    }
    out.push(pr.roles.len() as u64);
    for r in &pr.roles {
        push_hash_256(out, &r.node);
    }
    out.push(pr.states.len() as u64);
    for st in &pr.states {
        encode_state_wire(out, st);
    }
    out.push(pr.effects.len() as u64);
    for eff in &pr.effects {
        push_hash_256(out, &eff.name.node);
        out.push(eff.params.len() as u64);
        for p in &eff.params {
            encode_var_decl_wire(out, p);
        }
    }
    out.push(pr.invariants.len() as u64);
    for inv in &pr.invariants {
        encode_ast_expr_wire(out, &inv.node);
    }
    out.push(pr.hypers.len() as u64);
    for h in &pr.hypers {
        encode_hyper_wire(out, h);
    }
    out.push(pr.steps.len() as u64);
    for step in &pr.steps {
        push_hash_256(out, &step.name.node);
        push_hash_256(out, &step.from_role.node);
        out.push(step.to_roles.len() as u64);
        for tr in &step.to_roles {
            push_hash_256(out, &tr.node);
        }
        out.push(step.params.len() as u64);
        for p in &step.params {
            encode_var_decl_wire(out, p);
        }
        encode_type_wire(out, &step.ok_type.node);
        out.push(step.whens.len() as u64);
        for w in &step.whens {
            encode_ast_expr_wire(out, &w.node);
        }
        encode_handler_stmts_wire(out, &step.body);
    }
}

fn encode_crn_wire(out: &mut Vec<u64>, crn: &CrnSpec) {
    push_hash_256(out, &crn.name.node);
    out.push(crn.vocab_uses.len() as u64);
    for uv in &crn.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    out.push(crn.params.len() as u64);
    for p in &crn.params {
        encode_param_wire(out, p);
    }
    out.push(crn.enums.len() as u64);
    for en in &crn.enums {
        encode_enum_wire(out, en);
    }
    out.push(crn.populations.len() as u64);
    for pop in &crn.populations {
        push_hash_256(out, &pop.name.node);
        push_hash_256(out, &pop.species.node);
        encode_opt_dim_wire(out, pop.cap.as_ref());
    }
    out.push(crn.states.len() as u64);
    for st in &crn.states {
        encode_state_wire(out, st);
    }
    out.push(crn.rules.len() as u64);
    for rule in &crn.rules {
        push_hash_256(out, &rule.name.node);
        out.push(rule.reactants.len() as u64);
        for r in &rule.reactants {
            push_hash_256(out, &r.node);
        }
        out.push(rule.products.len() as u64);
        for p in &rule.products {
            push_hash_256(out, &p.node);
        }
        let (rn, rd) = rule.rate.normalized_parts();
        out.push(rn as u64);
        out.push(rd);
    }
    out.push(crn.invariants.len() as u64);
    for inv in &crn.invariants {
        encode_ast_expr_wire(out, &inv.node);
    }
    out.push(crn.ensures.len() as u64);
    for ens in &crn.ensures {
        encode_ast_expr_wire(out, &ens.node);
    }
    out.push(crn.handlers.len() as u64);
    for h in &crn.handlers {
        encode_handler_wire(out, h);
    }
}

fn encode_compose_wire(
    out: &mut Vec<u64>,
    c: &ComposeSpec,
    child_bids: &[(String, BehaviorId)],
    effective_max_hops: Option<u64>,
) {
    out.push(u64::from(c.is_async));
    push_hash_256(out, &c.name.node);
    out.push(c.vocab_uses.len() as u64);
    for uv in &c.vocab_uses {
        encode_use_vocab_wire(out, uv);
    }
    let use_count = c.uses.len().min(child_bids.len());
    out.push(use_count as u64);
    for (alias, bid) in &child_bids[..use_count] {
        push_hash_256(out, alias);
        push_digest_256(out, bid.as_bytes());
    }
    let spawn_bids: HashMap<&str, BehaviorId> = child_bids[use_count..]
        .iter()
        .map(|(a, b)| (a.as_str(), *b))
        .collect();
    out.push(c.principals.len() as u64);
    for pr in &c.principals {
        push_hash_256(out, &pr.name.node);
        encode_opt_dim_wire(out, pr.count.as_ref());
    }
    out.push(c.channels.len() as u64);
    for ch in &c.channels {
        out.push(u64::from(ch.is_async));
        push_hash_256(out, &ch.name.node);
        encode_type_wire(out, &ch.elem_ty.node);
        out.push(ch.modes.len() as u64);
        for m in &ch.modes {
            out.push(match m {
                ChannelMode::Lossy => 0,
                ChannelMode::Duplicating => 1,
                ChannelMode::Reordering => 2,
                ChannelMode::Reliable => 3,
            });
        }
    }
    out.push(c.new_channels.len() as u64);
    for nch in &c.new_channels {
        push_hash_256(out, &nch.name.node);
        encode_type_wire(out, &nch.elem_ty.node);
    }
    out.push(c.spawns.len() as u64);
    for sp in &c.spawns {
        push_hash_256(out, &sp.alias.node);
        push_hash_256(out, &sp.machine.node);
        match spawn_bids.get(sp.alias.node.as_str()) {
            Some(bid) => {
                out.push(1);
                push_digest_256(out, bid.as_bytes());
            }
            None => out.push(0),
        }
        out.push(sp.args.len() as u64);
        for a in &sp.args {
            encode_ast_expr_wire(out, &a.node);
        }
    }
    match &c.fault_model {
        Some(fm) => {
            out.push(1);
            out.push(match fm.node {
                FaultModel::CrashStop => 0,
                FaultModel::CrashRecovery => 1,
                FaultModel::Byzantine => 2,
            });
        }
        None => out.push(0),
    }
    match &c.network_model {
        Some(nm) => {
            out.push(1);
            out.push(match nm.node {
                NetworkModel::Synchronous => 0,
                NetworkModel::PartialSynchrony => 1,
                NetworkModel::Asynchronous => 2,
            });
        }
        None => out.push(0),
    }
    out.push(c.at_most.len() as u64);
    for am in &c.at_most {
        out.push(am.faulty);
        out.push(am.total);
        push_opt_hash_256(out, am.among.as_ref().map(|p| p.node.as_str()));
    }
    out.push(c.routes.len() as u64);
    for r in &c.routes {
        push_hash_256(out, &r.src_alias.node);
        push_hash_256(out, &r.src_effect.node);
        out.push(r.src_params.len() as u64);
        for sp in &r.src_params {
            push_hash_256(out, &sp.node);
        }
        push_hash_256(out, &r.dst_alias.node);
        push_hash_256(out, &r.dst_handler.node);
        out.push(r.dst_args.len() as u64);
        for da in &r.dst_args {
            push_hash_256(out, &da.node);
        }
    }
    out.push(c.exposed_handlers.len() as u64);
    for eh in &c.exposed_handlers {
        push_hash_256(out, &eh.name.node);
        out.push(eh.params.len() as u64);
        for p in &eh.params {
            encode_var_decl_wire(out, p);
        }
        push_hash_256(out, &eh.dst_alias.node);
        push_hash_256(out, &eh.dst_handler.node);
        out.push(eh.dst_args.len() as u64);
        for da in &eh.dst_args {
            push_hash_256(out, &da.node);
        }
    }
    out.push(c.exposed_effects.len() as u64);
    for ee in &c.exposed_effects {
        push_hash_256(out, &ee.src_alias.node);
        push_hash_256(out, &ee.src_effect.node);
        let ext = ee
            .external_name
            .as_ref()
            .map_or(ee.src_effect.node.as_str(), |s| s.node.as_str());
        push_hash_256(out, ext);
    }
    out.push(c.utilities.len() as u64);
    for u in &c.utilities {
        push_hash_256(out, &u.principal.node);
        out.push(u.params.len() as u64);
        for p in &u.params {
            encode_var_decl_wire(out, p);
        }
        encode_ast_expr_wire(out, &u.expr.node);
    }
    out.push(c.ensures.len() as u64);
    for ens in &c.ensures {
        match ens {
            ComposeEnsureClause::IncentiveCompatible { principal, .. } => {
                out.push(0);
                push_hash_256(out, &principal.node);
            }
            ComposeEnsureClause::NashEquilibrium { .. } => out.push(1),
            ComposeEnsureClause::Accountable {
                principal, pred, ..
            } => {
                out.push(2);
                push_hash_256(out, &principal.node);
                encode_ast_expr_wire(out, &pred.node);
            }
            ComposeEnsureClause::Expr(e) => {
                out.push(3);
                encode_ast_expr_wire(out, &e.node);
            }
        }
    }
    out.push(c.refines.len() as u64);
    for rf in &c.refines {
        push_hash_256(out, &rf.node);
    }
    out.push(c.invariants.len() as u64);
    for inv in &c.invariants {
        encode_ast_expr_wire(out, &inv.node);
    }
    out.push(c.hypers.len() as u64);
    for h in &c.hypers {
        encode_hyper_wire(out, h);
    }
    match effective_max_hops.or_else(|| c.max_hops.first().map(|m| m.node)) {
        Some(mh) => {
            out.push(1);
            out.push(mh);
        }
        None => out.push(0),
    }
}

fn encode_hyperproperty_wire(out: &mut Vec<u64>, hp: &HyperpropertyBlock) {
    push_hash_256(out, &hp.name.node);
    push_hash_256(out, &hp.target.node);
    encode_hyper_body_wire(out, &hp.body);
}

/// Real structural TLV behavioral wire encoder (`BehaviorWire` tags `3..9`, `TypeWire` tags
/// `0..21`, structural `Expr`/`Stmt`/`Item` TLV, full 256-bit SHA-256 hashes, ZERO packed raw
/// ASCII text). Strictly excludes ALL `budget`, numeric `within B steps`, `deploy`, and `label`
/// fields so `BehaviorId` and Core #8 `Spec<L>` are structurally invariant under deployment edits.
pub fn encode_behavior_wire_tlv(
    file: &SpecFile,
    spec_meta: &ExtendedSpecMeta,
    child_bids: &[(String, BehaviorId)],
    effective_max_hops: Option<u64>,
) -> Vec<u64> {
    encode_behavior_wire_tlv_with_vocabs(file, spec_meta, child_bids, effective_max_hops, &[])
}

/// Real structural TLV behavioral wire encoder including expanded external `VocabBlock`s as
/// trailing tag-`105` items (100% compatible with Lean's `ExtendedSpec.decodeBehaviorTlv`).
pub fn encode_behavior_wire_tlv_with_vocabs(
    file: &SpecFile,
    spec_meta: &ExtendedSpecMeta,
    child_bids: &[(String, BehaviorId)],
    effective_max_hops: Option<u64>,
    external_vocabs: &[VocabBlock],
) -> Vec<u64> {
    let mut out = Vec::new();
    let tag: u64 = match spec_meta.spec_kind {
        ExtendedSpecKind::Pure => 3,
        ExtendedSpecKind::Machine | ExtendedSpecKind::Protocol => 4,
        ExtendedSpecKind::Stream => 5,
        ExtendedSpecKind::Relate => 6,
        ExtendedSpecKind::Compose | ExtendedSpecKind::AsyncCompose => 7,
        ExtendedSpecKind::Crn => 8,
        ExtendedSpecKind::Vocab => 9,
    };
    out.push(tag);
    out.push(spec_meta.stratification_level);
    out.push(u64::from(spec_meta.productive_stream));
    out.push(spec_meta.recover_steps.unwrap_or(0));
    out.push(u64::from(spec_meta.has_hyperproperty));
    out.push(u64::from(spec_meta.has_persist_barrier));
    out.push(u64::from(spec_meta.has_ode));

    out.push(spec_meta.secret_fields.len() as u64);
    for sf in &spec_meta.secret_fields {
        push_hash_256(&mut out, sf);
    }
    out.push(spec_meta.linear_types.len() as u64);
    for lt in &spec_meta.linear_types {
        push_hash_256(&mut out, lt);
    }
    out.push(spec_meta.extern_ports.len() as u64);
    for ep in &spec_meta.extern_ports {
        push_hash_256(&mut out, &ep.name);
        out.push(ep.assumptions.len() as u64);
    }

    let compose_used_machines: HashSet<&str> = file
        .items
        .iter()
        .filter_map(|i| match i {
            TopItem::Compose(c) => Some(c),
            _ => None,
        })
        .flat_map(|c| c.uses.iter().map(|u| u.machine.node.as_str()))
        .collect();

    let mut items_payload: Vec<Vec<u64>> = Vec::new();
    for item in &file.items {
        let mut buf = Vec::new();
        match item {
            TopItem::Deploy(_) => continue,
            TopItem::Machine(m) if compose_used_machines.contains(m.name.node.as_str()) => continue,
            TopItem::Import(imp) => {
                buf.push(100);
                push_hash_256(&mut buf, &imp.name.node);
                push_opt_hash_256(&mut buf, imp.alias.as_ref().map(|a| a.node.as_str()));
            }
            TopItem::UseVocab(uv) => {
                buf.push(101);
                encode_use_vocab_wire(&mut buf, uv);
            }
            TopItem::Stratified(s) => {
                buf.push(102);
                buf.push(s.level);
            }
            TopItem::Param(p) => {
                buf.push(103);
                encode_param_wire(&mut buf, p);
            }
            TopItem::Principal(pr) => {
                buf.push(104);
                push_hash_256(&mut buf, &pr.name.node);
                encode_opt_dim_wire(&mut buf, pr.count.as_ref());
            }
            TopItem::Vocab(vb) => {
                buf.push(105);
                encode_vocab_wire(&mut buf, vb);
            }
            TopItem::ExternPort(ep) => {
                buf.push(106);
                encode_extern_port_wire(&mut buf, ep);
            }
            TopItem::Struct(st) => {
                buf.push(107);
                encode_struct_wire(&mut buf, st);
            }
            TopItem::Enum(en) => {
                buf.push(108);
                encode_enum_wire(&mut buf, en);
            }
            TopItem::Def(d) => {
                buf.push(109);
                encode_def_wire(&mut buf, d);
            }
            TopItem::Inductive(ind) => {
                buf.push(110);
                encode_inductive_wire(&mut buf, ind);
            }
            TopItem::Pure(p) => {
                buf.push(3);
                encode_pure_wire(&mut buf, p);
            }
            TopItem::Machine(m) => {
                buf.push(4);
                encode_machine_wire(&mut buf, m);
            }
            TopItem::Stream(s) => {
                buf.push(5);
                encode_stream_wire(&mut buf, s);
            }
            TopItem::Relate(r) => {
                buf.push(6);
                encode_relate_wire(&mut buf, r);
            }
            TopItem::Compose(c) => {
                buf.push(7);
                encode_compose_wire(&mut buf, c, child_bids, effective_max_hops);
            }
            TopItem::Crn(crn) => {
                buf.push(8);
                encode_crn_wire(&mut buf, crn);
            }
            TopItem::Protocol(pr) => {
                buf.push(111);
                encode_protocol_wire(&mut buf, pr);
            }
            TopItem::Hyperproperty(hp) => {
                buf.push(112);
                encode_hyperproperty_wire(&mut buf, hp);
            }
            TopItem::Defaults(d) => {
                buf.push(113);
                encode_defaults_wire(&mut buf, d);
            }
        }
        items_payload.push(buf);
    }

    for vb in external_vocabs {
        let mut buf = Vec::new();
        buf.push(105);
        encode_vocab_wire(&mut buf, vb);
        items_payload.push(buf);
    }

    out.push(items_payload.len() as u64);
    for item_words in items_payload {
        out.push(item_words.len() as u64);
        out.extend_from_slice(&item_words);
    }
    out
}

/// Legacy string-based behavioral wire helper retained for API compatibility (upgraded to full
/// 256-bit SHA-256 digests). Prefer [`encode_behavior_wire_tlv`] or [`CheckedSpec::encode_behavior_wire`].
pub fn encode_behavior_wire(canonical_behavior: &str, spec_meta: &ExtendedSpecMeta) -> Vec<u64> {
    let mut out = Vec::new();
    let tag: u64 = match spec_meta.spec_kind {
        ExtendedSpecKind::Pure => 3,
        ExtendedSpecKind::Machine | ExtendedSpecKind::Protocol => 4,
        ExtendedSpecKind::Stream => 5,
        ExtendedSpecKind::Relate => 6,
        ExtendedSpecKind::Compose | ExtendedSpecKind::AsyncCompose => 7,
        ExtendedSpecKind::Crn => 8,
        ExtendedSpecKind::Vocab => 9,
    };
    out.push(tag);
    out.push(spec_meta.stratification_level);
    out.push(u64::from(spec_meta.productive_stream));
    out.push(spec_meta.recover_steps.unwrap_or(0));
    out.push(u64::from(spec_meta.has_hyperproperty));
    out.push(u64::from(spec_meta.has_persist_barrier));
    out.push(u64::from(spec_meta.has_ode));

    out.push(spec_meta.secret_fields.len() as u64);
    for sf in &spec_meta.secret_fields {
        push_hash_256(&mut out, sf);
    }
    out.push(spec_meta.linear_types.len() as u64);
    for lt in &spec_meta.linear_types {
        push_hash_256(&mut out, lt);
    }
    out.push(spec_meta.extern_ports.len() as u64);
    for ep in &spec_meta.extern_ports {
        push_hash_256(&mut out, &ep.name);
        out.push(ep.assumptions.len() as u64);
    }
    push_hash_256(&mut out, canonical_behavior);
    out
}

fn normalize_budget_rat(num: u64, den: u64) -> (u64, u64) {
    if den == 0 {
        return (num, 0);
    }
    if num == 0 {
        return (0, 1);
    }
    let g = gcd_u128(u128::from(num), u128::from(den)) as u64;
    (num / g, den / g)
}

fn encode_budget_dim_wire(out: &mut Vec<u64>, dim: &BudgetDim) {
    match dim {
        BudgetDim::Len(a) => {
            out.push(0);
            push_hash_256(out, &a.node);
        }
        BudgetDim::Param(p) => {
            out.push(1);
            push_hash_256(out, &p.node);
        }
    }
}

/// Structurally encodes a `BudgetExprAst` with GCD-reduced rational coefficients so
/// `2/4 * len(xs)` and `1/2 * len(xs)` always produce identical wire words.
fn encode_budget_expr_ast_wire(out: &mut Vec<u64>, expr: &BudgetExprAst) {
    out.push(expr.terms.len() as u64);
    for term in &expr.terms {
        match &term.node {
            BudgetTerm::Linear { num, den, array } => {
                let (rn, rd) = normalize_budget_rat(*num, *den);
                out.push(0);
                out.push(rn);
                out.push(rd);
                push_hash_256(out, &array.node);
            }
            BudgetTerm::Quadratic {
                coeff,
                array1,
                array2,
            } => {
                out.push(1);
                out.push(*coeff);
                push_hash_256(out, &array1.node);
                push_hash_256(out, &array2.node);
            }
            BudgetTerm::Log2 { coeff, array } => {
                out.push(2);
                out.push(*coeff);
                push_hash_256(out, &array.node);
            }
            BudgetTerm::Const(c) => {
                out.push(3);
                out.push(*c);
            }
            BudgetTerm::DimLinear { num, den, dim } => {
                let (rn, rd) = normalize_budget_rat(*num, *den);
                out.push(4);
                out.push(rn);
                out.push(rd);
                encode_budget_dim_wire(out, dim);
            }
            BudgetTerm::DimQuadratic { coeff, dim1, dim2 } => {
                out.push(5);
                out.push(*coeff);
                encode_budget_dim_wire(out, dim1);
                encode_budget_dim_wire(out, dim2);
            }
            BudgetTerm::DimLog2 { coeff, dim } => {
                out.push(6);
                out.push(*coeff);
                encode_budget_dim_wire(out, dim);
            }
            BudgetTerm::NLogN {
                num,
                den,
                dim1,
                dim2,
            } => {
                let (rn, rd) = normalize_budget_rat(*num, *den);
                out.push(7);
                out.push(rn);
                out.push(rd);
                encode_budget_dim_wire(out, dim1);
                encode_budget_dim_wire(out, dim2);
            }
        }
    }
}

fn encode_target_name_wire(out: &mut Vec<u64>, name: &str) {
    if let Some(id) = target_wire_id(name) {
        out.push(0);
        out.push(id);
    } else {
        out.push(1);
        push_hash_256(out, name);
    }
}

/// Encodes ALL deployment, resource-bound, numeric `within B steps`, hardware target,
/// SLA, critic, topology, and telemetry clauses using unambiguous structural `DeployWire`
/// tags `0..15` with full 256-bit SHA-256 digests and GCD-reduced rational budget terms —
/// strictly outside `BehaviorId`, hashed only into `DeployId`.
pub fn encode_deploy_wire(
    file: &SpecFile,
    lowered: &LoweredSpec,
    spec_meta: &ExtendedSpecMeta,
) -> Vec<u64> {
    let mut out = Vec::new();

    // Tag 0: top-level normalized 5-word step budget (`BudgetExpr`).
    out.push(0);
    encode_budget_expr_wire(&mut out, lowered.budget_expr().normalize());

    // Tag 1: max effects.
    out.push(1);
    out.push(lowered.max_effects());

    // Tag 13: numeric stream `within B steps` (strictly in DeployWire, never in BehaviorWire!).
    let finite_streams: Vec<(&str, &BudgetExprAst)> = file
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
    if spec_meta.stream_within_steps.is_some() || !finite_streams.is_empty() {
        out.push(13);
        if let Some(ws) = spec_meta.stream_within_steps {
            out.push(1);
            encode_budget_expr_wire(&mut out, ws.normalize());
        } else {
            out.push(0);
        }
        out.push(finite_streams.len() as u64);
        for (sname, expr) in finite_streams {
            push_hash_256(&mut out, sname);
            encode_budget_expr_ast_wire(&mut out, expr);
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
            let include = budgets.iter().any(BudgetClause::is_extended)
                || (name != lowered.name() && !budgets.is_empty());
            include.then_some((name, budgets))
        })
        .collect();
    out.push(inline_budget_blocks.len() as u64);
    for (target_name, budgets) in inline_budget_blocks {
        push_hash_256(&mut out, target_name);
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
        // Tag 15: structural `BudgetExprAst` steps clause (distinct from top-level 5-word Tag 0!).
        BudgetClause::Steps { expr, .. } => {
            out.push(15);
            encode_budget_expr_ast_wire(out, expr);
        }
        BudgetClause::Effects { max_effects, .. } => {
            out.push(1);
            out.push(*max_effects);
        }
        BudgetClause::ExpectedSteps { expr, .. } => {
            out.push(2);
            encode_budget_expr_ast_wire(out, expr);
        }
        BudgetClause::Queries { max_queries, .. } => {
            out.push(3);
            out.push(*max_queries);
        }
        BudgetClause::DeltaLen { name, max_len, .. } => {
            out.push(4);
            push_hash_256(out, &name.node);
            out.push(*max_len);
        }
        BudgetClause::ErasedBits {
            max_erased_bits, ..
        } => {
            out.push(12);
            out.push(*max_erased_bits);
        }
        // Tag 14: directional step budget with distinct IDs for forward/inverse/encode/decode/custom.
        BudgetClause::DirSteps { dir, expr, .. } => {
            out.push(14);
            match dir.node.as_str() {
                "forward" => out.push(0),
                "inverse" => out.push(1),
                "encode" => out.push(2),
                "decode" => out.push(3),
                other => {
                    out.push(4);
                    push_hash_256(out, other);
                }
            }
            encode_budget_expr_ast_wire(out, expr);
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
        encode_target_name_wire(&mut c, &t.name.node);
        c.push(t.options.len() as u64);
        for opt in &t.options {
            push_hash_256(&mut c, &opt.key.node);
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
            o.goals.first().map_or(0, |g| {
                u64::from(g.dir == crate::ast::OptDirection::Maximize)
            })
        };
        c.push(kind);
        c.push(o.goals.len() as u64);
        for g in &o.goals {
            c.push(u64::from(g.dir == crate::ast::OptDirection::Maximize));
            push_hash_256(&mut c, &g.metric.node);
        }
        clauses.push(c);
    }

    // Tag 7: critic blocks (with explicit 0/1 presence tags for all Option<T> fields)
    for cr in &d.critics {
        let mut c = Vec::new();
        c.push(7);
        push_hash_256(&mut c, &cr.name.node);
        push_opt_hash_256(&mut c, cr.dataset.as_ref().map(|ds| ds.node.as_str()));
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
            push_hash_256(&mut c, &m.name.node);
            encode_ast_expr_wire(&mut c, &m.expr.node);
        }
        clauses.push(c);
    }

    // Tag 8: deploy require clauses
    for req in &d.requires {
        let mut c = Vec::new();
        c.push(8);
        push_hash_256(&mut c, &req.metric.node);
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
        push_opt_hash_256(&mut c, req.under.as_ref().map(|u| u.node.as_str()));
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
            match r.node.as_str() {
                "none" => c.push(0),
                "on_divergence_or_reject" => c.push(1),
                "on_reject" => c.push(2),
                "all" => c.push(3),
                other => {
                    c.push(4);
                    push_hash_256(&mut c, other);
                }
            }
        } else {
            c.push(0);
        }
        if let Some(ref s) = tel.sink {
            c.push(1);
            match s.node.as_str() {
                "local_ring" => c.push(0),
                "otlp" => c.push(1),
                "wrela_collector" => c.push(2),
                other => {
                    c.push(3);
                    push_hash_256(&mut c, other);
                }
            }
        } else {
            c.push(0);
        }
        push_opt_hash_256(
            &mut c,
            tel.sink_endpoint.as_ref().map(|ep| ep.node.as_str()),
        );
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
            push_hash_256(&mut c, &k.node);
            c.push(*v);
        }
        if let Some((ref fd, ref opts)) = topo.failure_domains {
            c.push(1);
            push_hash_256(&mut c, &fd.node);
            c.push(opts.len() as u64);
            for opt in opts {
                push_hash_256(&mut c, &opt.key.node);
                encode_target_opt_val_wire(&mut c, &opt.value);
            }
        } else {
            c.push(0);
        }
        c.push(topo.placements.len() as u64);
        for p in &topo.placements {
            push_hash_256(&mut c, &p.role.node);
            encode_target_name_wire(&mut c, &p.target.name.node);
            c.push(p.target.options.len() as u64);
            for opt in &p.target.options {
                push_hash_256(&mut c, &opt.key.node);
                encode_target_opt_val_wire(&mut c, &opt.value);
            }
        }
        c.push(topo.transports.len() as u64);
        for tr in &topo.transports {
            push_hash_256(&mut c, &tr.scope.node);
            push_hash_256(&mut c, &tr.protocol.node);
            c.push(tr.options.len() as u64);
            for opt in &tr.options {
                push_hash_256(&mut c, &opt.key.node);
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

    // Frame this deploy block by target name (256-bit digest) and clause count.
    push_hash_256(out, &d.name.node);
    out.push(clauses.len() as u64);
    for c in clauses {
        out.push(c.len() as u64);
        out.extend_from_slice(&c);
    }
}

fn encode_target_opt_val_wire(out: &mut Vec<u64>, val: &TargetOptValue) {
    match val {
        TargetOptValue::Str(s) => {
            out.push(0);
            push_hash_256(out, s);
        }
        TargetOptValue::Bool(b) => {
            out.push(1);
            out.push(u64::from(*b));
        }
        TargetOptValue::Ident(i) => {
            out.push(2);
            push_hash_256(out, i);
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
// Lossless extended Lean 4 Emitter (`WrelaCore.Constitution.ExtendedSpec`)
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

fn emit_ext_secrecy(out: &mut String, s: LoweredExtSecrecy) {
    match s {
        LoweredExtSecrecy::Pub => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.pub")
        }
        LoweredExtSecrecy::Sec => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSecrecy.sec")
        }
    }
}

fn emit_ext_durability(out: &mut String, d: LoweredExtDurability) {
    match d {
        LoweredExtDurability::Durable => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable")
        }
        LoweredExtDurability::Ephemeral => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtDurability.ephemeral")
        }
    }
}

fn emit_ext_type(out: &mut String, ty: &LoweredExtType) {
    match ty {
        LoweredExtType::U64 => out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtType.u64"),
        LoweredExtType::I64 => out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtType.i64"),
        LoweredExtType::U8 => out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtType.u8"),
        LoweredExtType::Bool => out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtType.bool"),
        LoweredExtType::Unit => out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtType.unit"),
        LoweredExtType::Rat => out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtType.rat"),
        LoweredExtType::Fixed { scale } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.fixed {scale})"
            );
        }
        LoweredExtType::RealEps { eps_num, eps_den } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.realEps ({eps_num} : Int) {eps_den})"
            );
        }
        LoweredExtType::Bytes { min_len, max_len } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.bytes {min_len} {max_len})"
            );
        }
        LoweredExtType::Array {
            elem,
            min_len,
            max_len,
        } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.array ");
            emit_ext_type(out, elem);
            let _ = write!(out, " {min_len} {max_len})");
        }
        LoweredExtType::Bitset { width } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.bitset {width})"
            );
        }
        LoweredExtType::Map { key_ty, val_ty } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.map ");
            emit_ext_type(out, key_ty);
            out.push(' ');
            emit_ext_type(out, val_ty);
            out.push(')');
        }
        LoweredExtType::Set { elem } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.set ");
            emit_ext_type(out, elem);
            out.push(')');
        }
        LoweredExtType::Option { inner } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.option ");
            emit_ext_type(out, inner);
            out.push(')');
        }
        LoweredExtType::Result { ok_ty, err_ty } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.result ");
            emit_ext_type(out, ok_ty);
            out.push(' ');
            emit_ext_type(out, err_ty);
            out.push(')');
        }
        LoweredExtType::Named(name) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.named ");
            emit_lean_string(out, name);
            out.push(')');
        }
        LoweredExtType::Entropy { len } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.entropy {len})"
            );
        }
        LoweredExtType::Dist { inner } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.dist ");
            emit_ext_type(out, inner);
            out.push(')');
        }
        LoweredExtType::SpecLevel { lvl } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.specLevel {lvl})"
            );
        }
        LoweredExtType::Bag { inner } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.bag ");
            emit_ext_type(out, inner);
            out.push(')');
        }
        LoweredExtType::Chan { inner } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtType.chan ");
            emit_ext_type(out, inner);
            out.push(')');
        }
        LoweredExtType::Graded {
            is_linear,
            secrecy,
            inner,
        } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtType.graded {} ",
                if *is_linear { "true" } else { "false" }
            );
            emit_ext_secrecy(out, *secrecy);
            out.push(' ');
            emit_ext_type(out, inner);
            out.push(')');
        }
    }
}

fn spec_unop_lean(op: LoweredExtUnOp) -> &'static str {
    match op {
        LoweredExtUnOp::Not => "WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not",
        LoweredExtUnOp::Neg => "WrelaCore.Constitution.ExtendedSpec.ExtUnOp.neg",
        LoweredExtUnOp::BitNot => "WrelaCore.Constitution.ExtendedSpec.ExtUnOp.bitNot",
    }
}

fn spec_binop_lean(op: LoweredExtBinOp) -> &'static str {
    match op {
        LoweredExtBinOp::Add => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add",
        LoweredExtBinOp::Sub => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.sub",
        LoweredExtBinOp::Mul => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.mul",
        LoweredExtBinOp::Div => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.div",
        LoweredExtBinOp::Rem => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.rem",
        LoweredExtBinOp::BitAnd => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.bitAnd",
        LoweredExtBinOp::BitOr => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.bitOr",
        LoweredExtBinOp::BitXor => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.bitXor",
        LoweredExtBinOp::Shl => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.shl",
        LoweredExtBinOp::Shr => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.shr",
        LoweredExtBinOp::Eq => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq",
        LoweredExtBinOp::Ne => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ne",
        LoweredExtBinOp::Lt => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt",
        LoweredExtBinOp::Le => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le",
        LoweredExtBinOp::Gt => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt",
        LoweredExtBinOp::Ge => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge",
        LoweredExtBinOp::And => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and",
        LoweredExtBinOp::Or => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.or",
        LoweredExtBinOp::Implies => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies",
        LoweredExtBinOp::Iff => "WrelaCore.Constitution.ExtendedSpec.ExtBinOp.iff",
    }
}

fn emit_ext_expr(out: &mut String, expr: &LoweredExtExpr) {
    match expr {
        LoweredExtExpr::U64Lit(n) => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit {n}#64)"
            );
        }
        LoweredExtExpr::I64Lit(n) => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit ({n} : Int))"
            );
        }
        LoweredExtExpr::RatLit { num, den } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtExpr.ratLit ({num} : Int) {den})"
            );
        }
        LoweredExtExpr::BoolLit(b) => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit {})",
                if *b { "true" } else { "false" }
            );
        }
        LoweredExtExpr::UnitLit => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit");
        }
        LoweredExtExpr::StrLit(s) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.strLit ");
            emit_lean_string(out, s);
            out.push(')');
        }
        LoweredExtExpr::Var(name) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var ");
            emit_lean_string(out, name);
            out.push(')');
        }
        LoweredExtExpr::Old(inner) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old ");
            emit_ext_expr(out, inner);
            out.push(')');
        }
        LoweredExtExpr::UnOp { op, expr } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp {} ",
                spec_unop_lean(*op)
            );
            emit_ext_expr(out, expr);
            out.push(')');
        }
        LoweredExtExpr::BinOp { op, lhs, rhs } => {
            let _ = write!(
                out,
                "(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp {} ",
                spec_binop_lean(*op)
            );
            emit_ext_expr(out, lhs);
            out.push(' ');
            emit_ext_expr(out, rhs);
            out.push(')');
        }
        LoweredExtExpr::Ite {
            cond,
            then_expr,
            else_expr,
        } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite ");
            emit_ext_expr(out, cond);
            out.push(' ');
            emit_ext_expr(out, then_expr);
            out.push(' ');
            emit_ext_expr(out, else_expr);
            out.push(')');
        }
        LoweredExtExpr::LetIn { name, val, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn ");
            emit_lean_string(out, name);
            out.push(' ');
            emit_ext_expr(out, val);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::Index { base, idx } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.index ");
            emit_ext_expr(out, base);
            out.push(' ');
            emit_ext_expr(out, idx);
            out.push(')');
        }
        LoweredExtExpr::Field { base, field_name } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field ");
            emit_ext_expr(out, base);
            out.push(' ');
            emit_lean_string(out, field_name);
            out.push(')');
        }
        LoweredExtExpr::Len(inner) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.len ");
            emit_ext_expr(out, inner);
            out.push(')');
        }
        LoweredExtExpr::StructLit { name, fields } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.structLit ");
            emit_lean_string(out, name);
            out.push(' ');
            emit_list(out, fields, |o, (fname, fval)| {
                o.push('(');
                emit_lean_string(o, fname);
                o.push_str(", ");
                emit_ext_expr(o, fval);
                o.push(')');
            });
            out.push(')');
        }
        LoweredExtExpr::ArrayLit(elems) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.arrayLit ");
            emit_list(out, elems, emit_ext_expr);
            out.push(')');
        }
        LoweredExtExpr::EnumLit {
            enum_name,
            variant,
            args,
        } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.enumLit ");
            emit_lean_string(out, enum_name);
            out.push(' ');
            emit_lean_string(out, variant);
            out.push(' ');
            emit_list(out, args, emit_ext_expr);
            out.push(')');
        }
        LoweredExtExpr::Call { fn_name, args } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call ");
            emit_lean_string(out, fn_name);
            out.push(' ');
            emit_list(out, args, emit_ext_expr);
            out.push(')');
        }
        LoweredExtExpr::ForallRange { var, lo, hi, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_expr(out, lo);
            out.push(' ');
            emit_ext_expr(out, hi);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::ExistsRange { var, lo, hi, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.existsRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_expr(out, lo);
            out.push(' ');
            emit_ext_expr(out, hi);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::SumRange { var, lo, hi, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_expr(out, lo);
            out.push(' ');
            emit_ext_expr(out, hi);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::CountRange { var, lo, hi, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_expr(out, lo);
            out.push(' ');
            emit_ext_expr(out, hi);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::ForallTyped { var, ty, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_type(out, ty);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::ExistsTyped { var, ty, body } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.existsTyped ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_type(out, ty);
            out.push(' ');
            emit_ext_expr(out, body);
            out.push(')');
        }
        LoweredExtExpr::CausalDo { var, val, target } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.causalDo ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_expr(out, val);
            out.push(' ');
            emit_ext_expr(out, target);
            out.push(')');
        }
        LoweredExtExpr::HyperField {
            run_var,
            field_name,
        } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtExpr.hyperField ");
            emit_lean_string(out, run_var);
            out.push(' ');
            emit_lean_string(out, field_name);
            out.push(')');
        }
    }
}

fn emit_ext_lvalue(out: &mut String, lv: &LoweredExtLValue) {
    match lv {
        LoweredExtLValue::Var(name) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtLValue.var ");
            emit_lean_string(out, name);
            out.push(')');
        }
        LoweredExtLValue::Index { base, idx } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtLValue.index ");
            emit_ext_lvalue(out, base);
            out.push(' ');
            emit_ext_expr(out, idx);
            out.push(')');
        }
        LoweredExtLValue::Field { base, field_name } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtLValue.field ");
            emit_ext_lvalue(out, base);
            out.push(' ');
            emit_lean_string(out, field_name);
            out.push(')');
        }
    }
}

fn emit_ext_stmt(out: &mut String, stmt: &LoweredExtStmt) {
    match stmt {
        LoweredExtStmt::Req(c) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req ");
            emit_ext_expr(out, c);
            out.push(')');
        }
        LoweredExtStmt::Ens(c) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ens ");
            emit_ext_expr(out, c);
            out.push(')');
        }
        LoweredExtStmt::LetBind { name, val } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind ");
            emit_lean_string(out, name);
            out.push(' ');
            emit_ext_expr(out, val);
            out.push(')');
        }
        LoweredExtStmt::Pick {
            var,
            lo,
            hi,
            pred,
            tie,
        } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.pick ");
            emit_lean_string(out, var);
            out.push(' ');
            emit_ext_expr(out, lo);
            out.push(' ');
            emit_ext_expr(out, hi);
            out.push(' ');
            emit_ext_expr(out, pred);
            let _ = write!(out, " {})", tie_policy_lean(*tie));
        }
        LoweredExtStmt::NextAssign { lv, val } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign ");
            emit_ext_lvalue(out, lv);
            out.push(' ');
            emit_ext_expr(out, val);
            out.push(')');
        }
        LoweredExtStmt::EmitEff { name, tag, args } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff ");
            emit_lean_string(out, name);
            let _ = write!(out, " {tag} ");
            emit_list(out, args, emit_ext_expr);
            out.push(')');
        }
        LoweredExtStmt::Declassify {
            expr,
            when_opt,
            to_opt,
        } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.declassify ");
            emit_ext_expr(out, expr);
            out.push(' ');
            match when_opt {
                Some(w) => {
                    out.push_str("(some ");
                    emit_ext_expr(out, w);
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
        LoweredExtStmt::PersistBarrier => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtStmt.persistBarrier");
        }
        LoweredExtStmt::IfElse { cond, thens, elses } => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse ");
            emit_ext_expr(out, cond);
            out.push(' ');
            emit_list(out, thens, emit_ext_stmt);
            out.push(' ');
            emit_list(out, elses, emit_ext_stmt);
            out.push(')');
        }
        LoweredExtStmt::ReplyOk(v) => {
            out.push_str("(WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk ");
            emit_ext_expr(out, v);
            out.push(')');
        }
        LoweredExtStmt::ReplyReject => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyReject");
        }
    }
}

/// Emits a `(name, ty)` pair using Lean 4 anonymous constructor notation `⟨name, ty⟩`,
/// which elaborates unambiguously against both `V3VarDecl` and `String × V3Type`.
fn emit_ext_var_decl(out: &mut String, v: &LoweredExtVarDecl) {
    out.push('⟨');
    emit_lean_string(out, &v.name);
    out.push_str(", ");
    emit_ext_type(out, &v.ty);
    out.push('⟩');
}

fn emit_ext_param_decl(out: &mut String, p: &LoweredExtParamDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &p.name);
    out.push_str(", ty := ");
    emit_ext_type(out, &p.ty);
    out.push_str(", val := ");
    emit_ext_expr(out, &p.val);
    out.push_str(" }");
}

fn emit_ext_struct_decl(out: &mut String, st: &LoweredExtStructDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &st.name);
    let _ = write!(
        out,
        ", isLinear := {}, fields := ",
        if st.is_linear { "true" } else { "false" }
    );
    emit_list(out, &st.fields, emit_ext_var_decl);
    out.push_str(" }");
}

fn emit_ext_enum_decl(out: &mut String, en: &LoweredExtEnumDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &en.name);
    out.push_str(", variants := ");
    emit_list(out, &en.variants, |o, (vname, ptys)| {
        o.push('(');
        emit_lean_string(o, vname);
        o.push_str(", ");
        emit_list(o, ptys, emit_ext_type);
        o.push(')');
    });
    out.push_str(" }");
}

fn emit_ext_def_decl(out: &mut String, d: &LoweredExtDefDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &d.name);
    out.push_str(", params := ");
    emit_list(out, &d.params, emit_ext_var_decl);
    out.push_str(", retTy := ");
    emit_ext_type(out, &d.ret_ty);
    out.push_str(", body := ");
    emit_ext_expr(out, &d.body);
    out.push_str(" }");
}

fn emit_ext_state_decl(out: &mut String, st: &LoweredExtStateDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &st.name);
    out.push_str(", durability := ");
    emit_ext_durability(out, st.durability);
    out.push_str(", ty := ");
    emit_ext_type(out, &st.ty);
    out.push_str(", init := ");
    match &st.init {
        Some(e) => {
            out.push_str("(some ");
            emit_ext_expr(out, e);
            out.push(')');
        }
        None => out.push_str("none"),
    }
    out.push_str(" }");
}

fn emit_ext_effect_decl(out: &mut String, eff: &LoweredExtEffectDecl) {
    out.push_str("{ name := ");
    emit_lean_string(out, &eff.name);
    let _ = write!(out, ", tag := {}, params := ", eff.tag);
    emit_list(out, &eff.params, emit_ext_var_decl);
    out.push_str(" }");
}

fn emit_ext_name_nat_pair(out: &mut String, (name, n): &(String, u64)) {
    out.push('(');
    emit_lean_string(out, name);
    let _ = write!(out, ", {n})");
}

fn emit_ext_extern_port(out: &mut String, ep: &LoweredExtExternPort) {
    out.push_str("{ name := ");
    emit_lean_string(out, &ep.name);
    out.push_str(", effects := ");
    emit_list(out, &ep.effects, |o, s| emit_lean_string(o, s));
    out.push_str(", events := ");
    emit_list(out, &ep.events, |o, s| emit_lean_string(o, s));
    out.push_str(", assumptions := ");
    emit_list(out, &ep.assumptions, emit_ext_expr);
    out.push_str(" }");
}

fn emit_ext_hyper_clause(out: &mut String, hc: &LoweredExtHyperClause) {
    out.push_str("{ run1 := ");
    emit_lean_string(out, &hc.run1);
    out.push_str(", run2 := ");
    emit_lean_string(out, &hc.run2);
    out.push_str(", body := ");
    emit_ext_expr(out, &hc.body);
    out.push_str(" }");
}

fn emit_ext_recover_clause(out: &mut String, rc: &LoweredExtRecoverClause) {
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

fn emit_ext_handler_def(out: &mut String, h: &LoweredExtHandlerDef) {
    out.push_str("{ name := ");
    emit_lean_string(out, &h.name);
    let _ = write!(out, ", cmdId := {}, params := ", h.cmd_id);
    emit_list(out, &h.params, emit_ext_var_decl);
    out.push_str(", okTy := ");
    emit_ext_type(out, &h.ok_ty);
    out.push_str(", stmts := ");
    emit_list(out, &h.stmts, emit_ext_stmt);
    out.push_str(" }");
}

fn emit_ext_roundtrip(out: &mut String, rt: &LoweredExtRoundtrip) {
    out.push_str("{ name := ");
    emit_lean_string(out, &rt.name);
    out.push_str(", body := ");
    emit_ext_expr(out, &rt.body);
    out.push_str(" }");
}

fn emit_ext_route_edge(out: &mut String, r: &LoweredExtRouteEdge) {
    out.push_str("{ srcAlias := ");
    emit_lean_string(out, &r.src_alias);
    out.push_str(", srcEff := ");
    emit_lean_string(out, &r.src_eff);
    out.push_str(", dstAlias := ");
    emit_lean_string(out, &r.dst_alias);
    out.push_str(", dstCmd := ");
    emit_lean_string(out, &r.dst_cmd);
    out.push_str(", argMap := ");
    emit_list(out, &r.arg_map, |o, idx| {
        let _ = write!(o, "{idx}");
    });
    out.push_str(" }");
}

fn emit_ext_exposed_handler(out: &mut String, eh: &LoweredExtExposedHandler) {
    out.push_str("{ name := ");
    emit_lean_string(out, &eh.name);
    let _ = write!(out, ", cmdId := {}, params := ", eh.cmd_id);
    emit_list(out, &eh.params, emit_ext_var_decl);
    out.push_str(", targetAlias := ");
    emit_lean_string(out, &eh.target_alias);
    out.push_str(", targetCmd := ");
    emit_lean_string(out, &eh.target_cmd);
    out.push_str(", argExprs := ");
    emit_list(out, &eh.arg_exprs, emit_ext_expr);
    out.push_str(" }");
}

fn emit_ext_crn_rule(out: &mut String, r: &LoweredExtCrnRule) {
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

fn emit_ext_common_header(
    out: &mut String,
    name: &str,
    params: &[LoweredExtParamDecl],
    structs: &[LoweredExtStructDecl],
    enums: &[LoweredExtEnumDecl],
    defs: &[LoweredExtDefDecl],
    vocabs: &[String],
) {
    out.push_str("name := ");
    emit_lean_string(out, name);
    out.push_str(", params := ");
    emit_list(out, params, emit_ext_param_decl);
    out.push_str(", structs := ");
    emit_list(out, structs, emit_ext_struct_decl);
    out.push_str(", enums := ");
    emit_list(out, enums, emit_ext_enum_decl);
    out.push_str(", defs := ");
    emit_list(out, defs, emit_ext_def_decl);
    out.push_str(", vocabs := ");
    emit_list(out, vocabs, |o, s| emit_lean_string(o, s));
}

fn emit_ext_pure_spec(out: &mut String, p: &LoweredExtPureSpec) {
    out.push_str("{ ");
    emit_ext_common_header(
        out, &p.name, &p.params, &p.structs, &p.enums, &p.defs, &p.vocabs,
    );
    out.push_str(", inputs := ");
    emit_list(out, &p.inputs, emit_ext_var_decl);
    out.push_str(", outputs := ");
    emit_list(out, &p.outputs, emit_ext_var_decl);
    out.push_str(", entropies := ");
    emit_list(out, &p.entropies, emit_ext_name_nat_pair);
    out.push_str(", requires := ");
    emit_list(out, &p.requires, emit_ext_expr);
    out.push_str(", ensures := ");
    emit_list(out, &p.ensures, emit_ext_expr);
    let _ = write!(out, ", tie := {}, hypers := ", tie_policy_lean(p.tie));
    emit_list(out, &p.hypers, emit_ext_hyper_clause);
    out.push_str(" }");
}

fn emit_ext_machine_spec(out: &mut String, m: &LoweredExtMachineSpec) {
    out.push_str("{ ");
    emit_ext_common_header(
        out, &m.name, &m.params, &m.structs, &m.enums, &m.defs, &m.vocabs,
    );
    out.push_str(", states := ");
    emit_list(out, &m.states, emit_ext_state_decl);
    out.push_str(", effects := ");
    emit_list(out, &m.effects, emit_ext_effect_decl);
    out.push_str(", externPorts := ");
    emit_list(out, &m.extern_ports, emit_ext_extern_port);
    out.push_str(", entropies := ");
    emit_list(out, &m.entropies, emit_ext_name_nat_pair);
    out.push_str(", invariants := ");
    emit_list(out, &m.invariants, emit_ext_expr);
    out.push_str(", recovers := ");
    emit_list(out, &m.recovers, emit_ext_recover_clause);
    out.push_str(", hypers := ");
    emit_list(out, &m.hypers, emit_ext_hyper_clause);
    out.push_str(", handlers := ");
    emit_list(out, &m.handlers, emit_ext_handler_def);
    out.push_str(" }");
}

fn emit_ext_stream_spec(out: &mut String, s: &LoweredExtStreamSpec) {
    out.push_str("{ ");
    emit_ext_common_header(
        out, &s.name, &s.params, &s.structs, &s.enums, &s.defs, &s.vocabs,
    );
    out.push_str(", states := ");
    emit_list(out, &s.states, emit_ext_state_decl);
    out.push_str(", inputs := ");
    emit_list(out, &s.inputs, emit_ext_var_decl);
    out.push_str(", outputs := ");
    emit_list(out, &s.outputs, emit_ext_var_decl);
    out.push_str(", entropies := ");
    emit_list(out, &s.entropies, emit_ext_name_nat_pair);
    out.push_str(", invariants := ");
    emit_list(out, &s.invariants, emit_ext_expr);
    out.push_str(", chunkStmts := ");
    emit_list(out, &s.chunk_stmts, emit_ext_stmt);
    out.push_str(", requires := ");
    emit_list(out, &s.requires, emit_ext_expr);
    out.push_str(", ensures := ");
    emit_list(out, &s.ensures, emit_ext_expr);
    out.push_str(", hypers := ");
    emit_list(out, &s.hypers, emit_ext_hyper_clause);
    let _ = write!(
        out,
        ", productive := {} }}",
        if s.productive { "true" } else { "false" }
    );
}

fn emit_ext_relate_spec(out: &mut String, r: &LoweredExtRelateSpec) {
    out.push_str("{ ");
    emit_ext_common_header(
        out, &r.name, &r.params, &r.structs, &r.enums, &r.defs, &r.vocabs,
    );
    out.push_str(", lhs := ");
    emit_ext_var_decl(out, &r.lhs);
    out.push_str(", rhs := ");
    emit_ext_var_decl(out, &r.rhs);
    out.push_str(", requires := ");
    emit_list(out, &r.requires, emit_ext_expr);
    out.push_str(", ensures := ");
    emit_list(out, &r.ensures, emit_ext_expr);
    out.push_str(", roundtrips := ");
    emit_list(out, &r.roundtrips, emit_ext_roundtrip);
    out.push_str(" }");
}

fn emit_ext_protocol_spec(out: &mut String, p: &LoweredExtProtocolSpec) {
    out.push_str("{ ");
    emit_ext_common_header(
        out, &p.name, &p.params, &p.structs, &p.enums, &p.defs, &p.vocabs,
    );
    out.push_str(", roles := ");
    emit_list(out, &p.roles, |o, s| emit_lean_string(o, s));
    out.push_str(", states := ");
    emit_list(out, &p.states, emit_ext_state_decl);
    out.push_str(", effects := ");
    emit_list(out, &p.effects, emit_ext_effect_decl);
    out.push_str(", invariants := ");
    emit_list(out, &p.invariants, emit_ext_expr);
    out.push_str(", steps := ");
    emit_list(out, &p.steps, emit_ext_handler_def);
    out.push_str(" }");
}

fn emit_ext_compose_spec(out: &mut String, c: &LoweredExtComposeSpec) {
    out.push_str("{ name := ");
    emit_lean_string(out, &c.name);
    let _ = write!(
        out,
        ", isAsync := {}, params := ",
        if c.is_async { "true" } else { "false" }
    );
    emit_list(out, &c.params, emit_ext_param_decl);
    out.push_str(", structs := ");
    emit_list(out, &c.structs, emit_ext_struct_decl);
    out.push_str(", enums := ");
    emit_list(out, &c.enums, emit_ext_enum_decl);
    out.push_str(", defs := ");
    emit_list(out, &c.defs, emit_ext_def_decl);
    out.push_str(", vocabs := ");
    emit_list(out, &c.vocabs, |o, s| emit_lean_string(o, s));
    out.push_str(", children := ");
    emit_list(out, &c.children, |o, (alias, m)| {
        o.push('(');
        emit_lean_string(o, alias);
        o.push_str(", ");
        emit_ext_machine_spec(o, m);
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
    emit_list(out, &c.routes, emit_ext_route_edge);
    out.push_str(", exposedHandlers := ");
    emit_list(out, &c.exposed_handlers, emit_ext_exposed_handler);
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
    emit_list(out, &c.invariants, emit_ext_expr);
    out.push_str(", ensures := ");
    emit_list(out, &c.ensures, emit_ext_expr);
    let _ = write!(out, ", maxHops := {} }}", c.max_hops);
}

fn emit_ext_crn_spec(out: &mut String, crn: &LoweredExtCrnSpec) {
    out.push_str("{ ");
    emit_ext_common_header(
        out,
        &crn.name,
        &crn.params,
        &crn.structs,
        &crn.enums,
        &crn.defs,
        &crn.vocabs,
    );
    out.push_str(", populations := ");
    emit_list(out, &crn.populations, emit_ext_name_nat_pair);
    out.push_str(", rules := ");
    emit_list(out, &crn.rules, emit_ext_crn_rule);
    out.push_str(", states := ");
    emit_list(out, &crn.states, emit_ext_state_decl);
    out.push_str(", invariants := ");
    emit_list(out, &crn.invariants, emit_ext_expr);
    out.push_str(", ensures := ");
    emit_list(out, &crn.ensures, emit_ext_expr);
    out.push_str(", handlers := ");
    emit_list(out, &crn.handlers, emit_ext_handler_def);
    out.push_str(" }");
}

/// Emits the canonical lossless `WrelaCore.Constitution.ExtendedSpec.ExtSpec` Lean 4 term
/// containing strictly behavioral semantics (ZERO deploy-only fields).
pub fn emit_ext_spec_lean(spec: &LoweredExtendedSpec) -> String {
    let mut out = String::new();
    match spec {
        LoweredExtendedSpec::Pure(p) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure ");
            emit_ext_pure_spec(&mut out, p);
        }
        LoweredExtendedSpec::Machine(m) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine ");
            emit_ext_machine_spec(&mut out, m);
        }
        LoweredExtendedSpec::Stream(s) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream ");
            emit_ext_stream_spec(&mut out, s);
        }
        LoweredExtendedSpec::Relate(r) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.relate ");
            emit_ext_relate_spec(&mut out, r);
        }
        LoweredExtendedSpec::Protocol(p) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.protocol ");
            emit_ext_protocol_spec(&mut out, p);
        }
        LoweredExtendedSpec::Compose(c) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.compose ");
            emit_ext_compose_spec(&mut out, c);
        }
        LoweredExtendedSpec::Crn(crn) => {
            out.push_str("WrelaCore.Constitution.ExtendedSpec.ExtSpec.crn ");
            emit_ext_crn_spec(&mut out, crn);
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

/// Emits the canonical `WrelaCore.Constitution.ExtendedSpec.DeployBudgetExtSpec` Lean 4 structure
/// literal containing strictly deploy-only budgets.
pub fn emit_ext_deploy_budget_lean(deploy: &DeployBudgetSpec) -> String {
    let mut out = String::new();
    out.push_str("{ stepBudget := ");
    emit_budget_expr(&mut out, deploy.step_budget);
    let _ = write!(
        out,
        ", maxEffects := {}, streamWithinSteps := ",
        deploy.max_effects
    );
    emit_option_budget(&mut out, deploy.stream_within_steps);
    out.push_str(", encodeStepBudget := ");
    emit_option_budget(&mut out, deploy.encode_step_budget);
    out.push_str(", decodeStepBudget := ");
    emit_option_budget(&mut out, deploy.decode_step_budget);
    out.push_str(", expectedStepsNum := ");
    emit_option_nat(&mut out, deploy.expected_steps_num);
    out.push_str(", expectedStepsDen := ");
    emit_option_nat(&mut out, deploy.expected_steps_den);
    out.push_str(", expectedStepBudget := ");
    emit_option_budget(&mut out, deploy.expected_step_budget);
    out.push_str(" }");
    out
}

const PHYSICS_VOCAB_NAMES: &[&str] = &["OpticsPBR", "Acoustics", "CelStyle"];

const PHYSICS_BUILTIN_NAMES: &[&str] = &[
    "unit_channel",
    "clamp_nonneg",
    "dot3",
    "energy_conserving_brdf",
    "lambert_radiance",
    "luminance",
    "kajiya_radiance_bound",
    "valid_cel_palette",
    "quantize_band",
    "is_silhouette_edge",
    "temporally_coherent",
    "cfl_stable",
    "courant_sq",
    "wave_1d_step",
    "passive_energy_bound",
];

fn expr_uses_builtin(e: &LoweredExtExpr, pred: &dyn Fn(&str) -> bool) -> bool {
    match e {
        LoweredExtExpr::U64Lit(_)
        | LoweredExtExpr::I64Lit(_)
        | LoweredExtExpr::RatLit { .. }
        | LoweredExtExpr::BoolLit(_)
        | LoweredExtExpr::UnitLit
        | LoweredExtExpr::StrLit(_)
        | LoweredExtExpr::Var(_)
        | LoweredExtExpr::HyperField { .. } => false,
        LoweredExtExpr::Old(x)
        | LoweredExtExpr::UnOp { expr: x, .. }
        | LoweredExtExpr::Len(x)
        | LoweredExtExpr::Field { base: x, .. } => expr_uses_builtin(x, pred),
        LoweredExtExpr::BinOp { lhs: l, rhs: r, .. }
        | LoweredExtExpr::Index { base: l, idx: r }
        | LoweredExtExpr::LetIn {
            val: l, body: r, ..
        }
        | LoweredExtExpr::CausalDo {
            val: l, target: r, ..
        } => expr_uses_builtin(l, pred) || expr_uses_builtin(r, pred),
        LoweredExtExpr::Ite {
            cond: c,
            then_expr: t,
            else_expr: f,
        } => expr_uses_builtin(c, pred) || expr_uses_builtin(t, pred) || expr_uses_builtin(f, pred),
        LoweredExtExpr::StructLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_uses_builtin(v, pred))
        }
        LoweredExtExpr::ArrayLit(xs) => xs.iter().any(|x| expr_uses_builtin(x, pred)),
        LoweredExtExpr::EnumLit { args, .. } => args.iter().any(|x| expr_uses_builtin(x, pred)),
        LoweredExtExpr::Call { fn_name, args } => {
            pred(fn_name) || args.iter().any(|a| expr_uses_builtin(a, pred))
        }
        LoweredExtExpr::ForallRange { lo, hi, body, .. }
        | LoweredExtExpr::ExistsRange { lo, hi, body, .. }
        | LoweredExtExpr::SumRange { lo, hi, body, .. }
        | LoweredExtExpr::CountRange { lo, hi, body, .. } => {
            expr_uses_builtin(lo, pred)
                || expr_uses_builtin(hi, pred)
                || expr_uses_builtin(body, pred)
        }
        LoweredExtExpr::ForallTyped { body, .. } | LoweredExtExpr::ExistsTyped { body, .. } => {
            expr_uses_builtin(body, pred)
        }
    }
}

fn lvalue_uses_builtin(lv: &LoweredExtLValue, pred: &dyn Fn(&str) -> bool) -> bool {
    match lv {
        LoweredExtLValue::Var(_) => false,
        LoweredExtLValue::Index { base, idx } => {
            lvalue_uses_builtin(base, pred) || expr_uses_builtin(idx, pred)
        }
        LoweredExtLValue::Field { base, .. } => lvalue_uses_builtin(base, pred),
    }
}

fn stmt_uses_builtin(stmt: &LoweredExtStmt, pred: &dyn Fn(&str) -> bool) -> bool {
    match stmt {
        LoweredExtStmt::Req(c) | LoweredExtStmt::Ens(c) | LoweredExtStmt::ReplyOk(c) => {
            expr_uses_builtin(c, pred)
        }
        LoweredExtStmt::LetBind { val, .. } => expr_uses_builtin(val, pred),
        LoweredExtStmt::Pick {
            lo, hi, pred: p, ..
        } => {
            expr_uses_builtin(lo, pred) || expr_uses_builtin(hi, pred) || expr_uses_builtin(p, pred)
        }
        LoweredExtStmt::NextAssign { lv, val } => {
            lvalue_uses_builtin(lv, pred) || expr_uses_builtin(val, pred)
        }
        LoweredExtStmt::EmitEff { args, .. } => args.iter().any(|a| expr_uses_builtin(a, pred)),
        LoweredExtStmt::Declassify { expr, when_opt, .. } => {
            expr_uses_builtin(expr, pred)
                || when_opt
                    .as_ref()
                    .is_some_and(|w| expr_uses_builtin(w, pred))
        }
        LoweredExtStmt::PersistBarrier | LoweredExtStmt::ReplyReject => false,
        LoweredExtStmt::IfElse { cond, thens, elses } => {
            expr_uses_builtin(cond, pred)
                || thens.iter().any(|s| stmt_uses_builtin(s, pred))
                || elses.iter().any(|s| stmt_uses_builtin(s, pred))
        }
    }
}

fn machine_uses_builtin(m: &LoweredExtMachineSpec, pred: &dyn Fn(&str) -> bool) -> bool {
    m.params.iter().any(|p| expr_uses_builtin(&p.val, pred))
        || m.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
        || m.states
            .iter()
            .any(|s| s.init.as_ref().is_some_and(|e| expr_uses_builtin(e, pred)))
        || m.extern_ports
            .iter()
            .any(|ep| ep.assumptions.iter().any(|a| expr_uses_builtin(a, pred)))
        || m.invariants.iter().any(|e| expr_uses_builtin(e, pred))
        || m.hypers.iter().any(|h| expr_uses_builtin(&h.body, pred))
        || m.handlers
            .iter()
            .any(|h| h.stmts.iter().any(|s| stmt_uses_builtin(s, pred)))
}

fn spec_uses_builtin(spec: &LoweredExtendedSpec, pred: &dyn Fn(&str) -> bool) -> bool {
    match spec {
        LoweredExtendedSpec::Pure(p) => {
            p.params.iter().any(|x| expr_uses_builtin(&x.val, pred))
                || p.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
                || p.requires.iter().any(|e| expr_uses_builtin(e, pred))
                || p.ensures.iter().any(|e| expr_uses_builtin(e, pred))
                || p.hypers.iter().any(|h| expr_uses_builtin(&h.body, pred))
        }
        LoweredExtendedSpec::Machine(m) => machine_uses_builtin(m, pred),
        LoweredExtendedSpec::Stream(s) => {
            s.params.iter().any(|x| expr_uses_builtin(&x.val, pred))
                || s.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
                || s.states
                    .iter()
                    .any(|st| st.init.as_ref().is_some_and(|e| expr_uses_builtin(e, pred)))
                || s.invariants.iter().any(|e| expr_uses_builtin(e, pred))
                || s.chunk_stmts.iter().any(|st| stmt_uses_builtin(st, pred))
                || s.requires.iter().any(|e| expr_uses_builtin(e, pred))
                || s.ensures.iter().any(|e| expr_uses_builtin(e, pred))
                || s.hypers.iter().any(|h| expr_uses_builtin(&h.body, pred))
        }
        LoweredExtendedSpec::Relate(r) => {
            r.params.iter().any(|x| expr_uses_builtin(&x.val, pred))
                || r.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
                || r.requires.iter().any(|e| expr_uses_builtin(e, pred))
                || r.ensures.iter().any(|e| expr_uses_builtin(e, pred))
                || r.roundtrips
                    .iter()
                    .any(|rt| expr_uses_builtin(&rt.body, pred))
        }
        LoweredExtendedSpec::Protocol(p) => {
            p.params.iter().any(|x| expr_uses_builtin(&x.val, pred))
                || p.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
                || p.states
                    .iter()
                    .any(|st| st.init.as_ref().is_some_and(|e| expr_uses_builtin(e, pred)))
                || p.invariants.iter().any(|e| expr_uses_builtin(e, pred))
                || p.steps
                    .iter()
                    .any(|h| h.stmts.iter().any(|s| stmt_uses_builtin(s, pred)))
        }
        LoweredExtendedSpec::Compose(c) => {
            c.params.iter().any(|x| expr_uses_builtin(&x.val, pred))
                || c.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
                || c.children
                    .iter()
                    .any(|(_, ch)| machine_uses_builtin(ch, pred))
                || c.exposed_handlers
                    .iter()
                    .any(|eh| eh.arg_exprs.iter().any(|e| expr_uses_builtin(e, pred)))
                || c.invariants.iter().any(|e| expr_uses_builtin(e, pred))
                || c.ensures.iter().any(|e| expr_uses_builtin(e, pred))
        }
        LoweredExtendedSpec::Crn(crn) => {
            crn.params.iter().any(|x| expr_uses_builtin(&x.val, pred))
                || crn.defs.iter().any(|d| expr_uses_builtin(&d.body, pred))
                || crn
                    .states
                    .iter()
                    .any(|st| st.init.as_ref().is_some_and(|e| expr_uses_builtin(e, pred)))
                || crn.invariants.iter().any(|e| expr_uses_builtin(e, pred))
                || crn.ensures.iter().any(|e| expr_uses_builtin(e, pred))
                || crn
                    .handlers
                    .iter()
                    .any(|h| h.stmts.iter().any(|s| stmt_uses_builtin(s, pred)))
        }
    }
}

fn spec_has_physics_vocab(spec: &LoweredExtendedSpec) -> bool {
    let has_any = |vs: &[String]| vs.iter().any(|v| PHYSICS_VOCAB_NAMES.contains(&v.as_str()));
    match spec {
        LoweredExtendedSpec::Pure(s) => has_any(&s.vocabs),
        LoweredExtendedSpec::Machine(s) => has_any(&s.vocabs),
        LoweredExtendedSpec::Stream(s) => has_any(&s.vocabs),
        LoweredExtendedSpec::Relate(s) => has_any(&s.vocabs),
        LoweredExtendedSpec::Protocol(s) => has_any(&s.vocabs),
        LoweredExtendedSpec::Compose(s) => {
            has_any(&s.vocabs) || s.children.iter().any(|(_, ch)| has_any(&ch.vocabs))
        }
        LoweredExtendedSpec::Crn(s) => has_any(&s.vocabs),
    }
}

/// Computes the exact Lean `import` header and optional `DomainHooks` argument for `spec`
/// so core specs depend ONLY on `WrelaCore.Constitution.ExtendedSpec`, while Physics and CRN
/// specs wire `WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks` and/or
/// `WrelaTargets.Domains.PopulationCrn.crnDomainHooks` live into emitted challenges.
fn spec_domain_hooks_emit(spec: &LoweredExtendedSpec) -> (&'static str, &'static str) {
    let needs_physics = spec_has_physics_vocab(spec)
        || spec_uses_builtin(spec, &|name| PHYSICS_BUILTIN_NAMES.contains(&name));
    let needs_crn = matches!(spec, LoweredExtendedSpec::Crn(_))
        || spec_uses_builtin(spec, &|name| name == "crn_step");
    match (needs_physics, needs_crn) {
        (false, false) => ("import WrelaCore.Constitution.ExtendedSpec\n", ""),
        (true, false) => (
            "import WrelaCore.Constitution.ExtendedSpec\nimport WrelaTargets.Domains.PhysicsBridge\n",
            " WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks",
        ),
        (false, true) => (
            "import WrelaCore.Constitution.ExtendedSpec\nimport WrelaTargets.Domains.PopulationCrn\n",
            " WrelaTargets.Domains.PopulationCrn.crnDomainHooks",
        ),
        (true, true) => (
            "import WrelaCore.Constitution.ExtendedSpec\nimport WrelaTargets.Domains.PhysicsBridge\nimport WrelaTargets.Domains.PopulationCrn\n",
            " (WrelaCore.Constitution.ExtendedSpec.DomainHooks.compose WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks WrelaTargets.Domains.PopulationCrn.crnDomainHooks)",
        ),
    }
}

/// Emits a lossless extended `Challenge.lean` targeting `WrelaCore.Constitution.ExtendedSpec`,
/// binding `candidate_words` and `cost` against strictly separated `ExtSpec` and
/// `DeployBudgetExtSpec` and wiring live `WrelaTargets` `DomainHooks` for Physics / CRN specs.
pub fn emit_ext_challenge_lean(
    spec: &LoweredExtendedSpec,
    deploy: &DeployBudgetSpec,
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
    if candidate_words.len() > MAX_EXT_PROGRAM_WORDS {
        return Err(SpecError::InvalidProgram {
            message: format!(
                "candidate program length ({} words) exceeds v3 ABI limit ({MAX_EXT_PROGRAM_WORDS} words)",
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
            message: "DeployBudgetSpec contains an invalid zero denominator".to_string(),
        });
    }

    let (imports, hooks_arg) = spec_domain_hooks_emit(spec);
    let spec_term = emit_ext_spec_lean(spec);
    let deploy_term = emit_ext_deploy_budget_lean(deploy);
    let words_list = candidate_words
        .iter()
        .map(|w| format!("0x{w:08x}#32"))
        .collect::<Vec<_>>()
        .join(", ");
    let cost_literal = cost.to_lean_literal();

    Ok(format!(
        "{imports}\n\
def candidateWords : List (BitVec 32) := sorry\n\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\n\
theorem candidate_words_exact :\n\
    candidateWords = [{words_list}] := sorry\n\n\
theorem candidate_cost_exact :\n\
    candidateCostBound = {cost_literal} := sorry\n\n\
theorem candidate_total_correct :\n\
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) candidateWords candidateCostBound{hooks_arg} := sorry\n\n\
theorem candidate_budget_ok :\n\
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ({spec_term}) ({deploy_term}) candidateCostBound{hooks_arg} := sorry\n\n\
theorem spec_non_vacuous :\n\
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ({spec_term}){hooks_arg} := sorry\n"
    ))
}

/// Emits a lossless extended refutation `Challenge.lean` targeting
/// `WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt`.
pub fn emit_ext_refute_challenge_lean(spec: &LoweredExtendedSpec) -> String {
    let (imports, hooks_arg) = spec_domain_hooks_emit(spec);
    let spec_term = emit_ext_spec_lean(spec);
    format!(
        "{imports}\n\
theorem spec_impossible :\n\
    WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt ({spec_term}){hooks_arg} := sorry\n"
    )
}
