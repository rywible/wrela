//! Held-out procedural `.wrela` specification generator and pure Rust reference oracle.
//!
//! Used by `wrela eval-compiler` to defeat lookup-table / memorizing compilers with fresh
//! unseen bounds, randomized identifiers, comparators, and tie policies.

use wrela_spec::{BudgetExpr, CheckedSpec, CmpOp, LoweredSpec, TiePolicy, check_source};

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn gen_range(&mut self, low: u64, high_inclusive: u64) -> u64 {
        if low >= high_inclusive {
            return low;
        }
        let diff = high_inclusive - low;
        if diff == u64::MAX {
            return self.next_u64();
        }
        low + (self.next_u64() % (diff + 1))
    }

    fn choose<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        let idx = (self.next_u64() as usize) % slice.len();
        &slice[idx]
    }
}

/// Held-out procedural evaluation suite selector (`core` / legacy alias `v1`, `full` / legacy alias `v2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EvalSuite {
    /// Core 6 single-array pure families (`Argmin`, `Argmax`, `Contains`, `FirstIndex`, `CountPred`, `SumMod64`).
    Core,
    /// Full 9 families (Core + multi-array `DotProduct`, `BinarySearch`, stateful `BoundedCounterMachine`).
    Full,
}

impl EvalSuite {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "core" | "v1" => Ok(Self::Core),
            "full" | "v2" => Ok(Self::Full),
            other => Err(format!(
                "invalid --suite '{other}' (expected 'core', 'full', 'v1', or 'v2')"
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Full => "full",
        }
    }
}

/// Dispatches to `generate_specs` (`EvalSuite::Core`) or `generate_base_specs` (`EvalSuite::Full`).
pub fn generate_suite_specs(suite: EvalSuite, seed: u64, count: usize) -> Vec<GeneratedSpec> {
    match suite {
        EvalSuite::Core => generate_specs(seed, count),
        EvalSuite::Full => generate_base_specs(seed, count),
    }
}

/// Held-out procedural `.wrela` specification families used by `wrela eval-compiler`:
/// 6 classic single-array v1 families + 3 v2 families (multi-array `DotProduct`,
/// `require`-guarded sublinear `BinarySearch`, and stateful `BoundedCounterMachine`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProcgenFamily {
    Argmin(TiePolicy),
    Argmax(TiePolicy),
    Contains(CmpOp),
    FirstIndex(CmpOp),
    CountPred(CmpOp),
    SumMod64,
    DotProduct,
    BinarySearch,
    BoundedCounterMachine { capacity: u64 },
}

/// One generated held-out `.wrela` specification together with its reference family metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratedSpec {
    pub name: String,
    pub source: String,
    pub family: ProcgenFamily,
    pub min_len: u64,
    pub max_len: u64,
    pub budget: BudgetExpr,
}

/// Deterministic input vector for evaluating a pure RV64IM binary against the reference oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureTestInput {
    pub label: String,
    pub xs: Vec<u64>,
    pub arg: u64,
}

const ALL_CMPS: [CmpOp; 6] = [
    CmpOp::Eq,
    CmpOp::Ne,
    CmpOp::Lt,
    CmpOp::Le,
    CmpOp::Gt,
    CmpOp::Ge,
];

const ALL_TIES: [TiePolicy; 3] = [TiePolicy::Any, TiePolicy::Smallest, TiePolicy::Largest];

const ARR_NAMES: [&str; 6] = ["xs", "vals", "buf", "items", "nums", "data"];
const ARR2_NAMES: [&str; 6] = ["ys", "weights", "rhs", "other", "coeffs", "vec_b"];
const OUT_NAMES: [&str; 6] = ["res", "ans", "pos", "best", "val", "out"];
const IDX_NAMES: [&str; 5] = ["i", "j", "k", "m", "idx"];
const IDX2_NAMES: [&str; 4] = ["p", "q", "r", "t"];
const ARG_NAMES: [&str; 5] = ["target", "limit", "cut", "needle", "bound"];

const fn cmp_str(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    }
}

const fn tie_str(tie: TiePolicy) -> &'static str {
    match tie {
        TiePolicy::Any => "any",
        TiePolicy::Smallest => "smallest_index",
        TiePolicy::Largest => "largest_index",
    }
}

/// Generates `count` diverse, unseen `.wrela` pure specifications deterministically from `seed`.
///
/// The first 12 specs cycle across all 6 `ProcgenFamily` families (`Argmin`, `Argmax`, `Contains`,
/// `FirstIndex`, `CountPred`, `SumMod64`) while exercising diverse `CmpOp`s, `TiePolicy`s,
/// randomized identifiers, varied `min_len..max_len` bounds, and valid monotone budgets.
pub fn generate_specs(seed: u64, count: usize) -> Vec<GeneratedSpec> {
    let mut rng = SplitMix64::new(seed ^ 0xa5a5_5a5a_f00d_cafe);
    let mut out = Vec::with_capacity(count);

    for idx in 0..count {
        let name = format!("eval_task_{idx}");
        let arr = *rng.choose(&ARR_NAMES);
        let out_var = *rng.choose(&OUT_NAMES);
        let k_var = *rng.choose(&IDX_NAMES);
        let arg_var = *rng.choose(&ARG_NAMES);

        let min_len = rng.gen_range(1, 8);
        let max_len = rng.gen_range(min_len.max(8), 256);
        let per_n = rng.gen_range(12, 48);
        let const_s = rng.gen_range(24, 160);
        let budget = BudgetExpr {
            lin_num: per_n,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: const_s,
        };

        let family = match idx % 6 {
            0 => ProcgenFamily::Argmin(ALL_TIES[(idx / 6 + (rng.next_u64() as usize)) % 3]),
            1 => ProcgenFamily::Argmax(ALL_TIES[(idx / 6 + (rng.next_u64() as usize)) % 3]),
            2 => ProcgenFamily::Contains(ALL_CMPS[(idx / 6 + (rng.next_u64() as usize)) % 6]),
            3 => ProcgenFamily::FirstIndex(ALL_CMPS[(idx / 6 + (rng.next_u64() as usize)) % 6]),
            4 => ProcgenFamily::CountPred(ALL_CMPS[(idx / 6 + (rng.next_u64() as usize)) % 6]),
            _ => ProcgenFamily::SumMod64,
        };

        let source = render_pure_spec(
            &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
        );
        out.push(GeneratedSpec {
            name,
            source,
            family,
            min_len,
            max_len,
            budget,
        });
    }

    out
}

/// Generates `count` diverse, unseen v2 `.wrela` specifications deterministically from `seed`
/// covering ALL 9 families: the 6 single-array pure families PLUS multi-array `DotProduct`,
/// `require`-guarded sublinear `BinarySearch`, and stateful `BoundedCounterMachine` specs.
pub fn generate_base_specs(seed: u64, count: usize) -> Vec<GeneratedSpec> {
    let mut rng = SplitMix64::new(seed ^ 0x517c_c1b7_2722_0a95);
    let mut out = Vec::with_capacity(count);

    for idx in 0..count {
        let name = format!("eval_base_task_{idx}");
        let arr = *rng.choose(&ARR_NAMES);
        let arr2 = *rng.choose(&ARR2_NAMES);
        let out_var = *rng.choose(&OUT_NAMES);
        let k_var = *rng.choose(&IDX_NAMES);
        let j_var = *rng.choose(&IDX2_NAMES);
        let arg_var = *rng.choose(&ARG_NAMES);

        let min_len = rng.gen_range(1, 8);
        let max_len = rng.gen_range(min_len.max(8), 256);

        let (family, budget, source) = match idx % 9 {
            0 => {
                let family =
                    ProcgenFamily::Argmin(ALL_TIES[(idx / 9 + (rng.next_u64() as usize)) % 3]);
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(12, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 160),
                };
                let src = render_pure_spec(
                    &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
                );
                (family, budget, src)
            }
            1 => {
                let family =
                    ProcgenFamily::Argmax(ALL_TIES[(idx / 9 + (rng.next_u64() as usize)) % 3]);
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(12, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 160),
                };
                let src = render_pure_spec(
                    &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
                );
                (family, budget, src)
            }
            2 => {
                let family =
                    ProcgenFamily::Contains(ALL_CMPS[(idx / 9 + (rng.next_u64() as usize)) % 6]);
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(12, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 160),
                };
                let src = render_pure_spec(
                    &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
                );
                (family, budget, src)
            }
            3 => {
                let family =
                    ProcgenFamily::FirstIndex(ALL_CMPS[(idx / 9 + (rng.next_u64() as usize)) % 6]);
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(12, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 160),
                };
                let src = render_pure_spec(
                    &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
                );
                (family, budget, src)
            }
            4 => {
                let family =
                    ProcgenFamily::CountPred(ALL_CMPS[(idx / 9 + (rng.next_u64() as usize)) % 6]);
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(12, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 160),
                };
                let src = render_pure_spec(
                    &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
                );
                (family, budget, src)
            }
            5 => {
                let family = ProcgenFamily::SumMod64;
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(12, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 160),
                };
                let src = render_pure_spec(
                    &name, arr, out_var, k_var, arg_var, min_len, max_len, family, budget,
                );
                (family, budget, src)
            }
            6 => {
                let family = ProcgenFamily::DotProduct;
                let budget = BudgetExpr {
                    lin_num: rng.gen_range(16, 48),
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(24, 128),
                };
                let src = format!(
                    "spec {name} {{\n\
                     \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
                     \x20 input {arr2}: Array<U64>[{min_len}..{max_len}]\n\
                     \x20 output {out_var}: U64\n\
                     \x20 require len({arr}) == len({arr2})\n\
                     \x20 ensure {out_var} == sum({k_var} in 0..len({arr}): {arr}[{k_var}] * {arr2}[{k_var}])\n\
                     \x20 budget steps <= {} * len({arr}) + {}\n\
                     }}\n",
                    budget.lin_num, budget.const_val
                );
                (family, budget, src)
            }
            7 => {
                let family = ProcgenFamily::BinarySearch;
                let budget = BudgetExpr {
                    lin_num: 0,
                    lin_den: 1,
                    log_mul: rng.gen_range(16, 40),
                    quad_mul: 0,
                    const_val: rng.gen_range(32, 96),
                };
                let src = format!(
                    "spec {name} {{\n\
                     \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
                     \x20 input {arg_var}: U64\n\
                     \x20 output {out_var}: U64\n\
                     \x20 require forall {k_var} in 0..len({arr}): forall {j_var} in {k_var}..len({arr}): {arr}[{k_var}] <= {arr}[{j_var}]\n\
                     \x20 ensure {out_var} <= len({arr})\n\
                     \x20 ensure ({out_var} < len({arr})) -> ({arr}[{out_var}] == {arg_var})\n\
                     \x20 ensure ({out_var} == len({arr})) -> (forall {j_var} in 0..len({arr}): {arr}[{j_var}] != {arg_var})\n\
                     \x20 budget steps <= {} * log2(len({arr})) + {}\n\
                     }}\n",
                    budget.log_mul, budget.const_val
                );
                (family, budget, src)
            }
            _ => {
                let capacity = rng.gen_range(16, 1024);
                let family = ProcgenFamily::BoundedCounterMachine { capacity };
                let budget = BudgetExpr {
                    lin_num: 0,
                    lin_den: 1,
                    log_mul: 0,
                    quad_mul: 0,
                    const_val: rng.gen_range(96, 256),
                };
                let src = format!(
                    "machine {name} {{\n\
                     \x20 param cap : U64 = {capacity}\n\
                     \x20 state durable count : U64 = 0\n\
                     \x20 invariant count <= cap\n\
                     \x20 on add(delta : U64) -> Result<U64, Reject> {{\n\
                     \x20   require delta <= cap - count\n\
                     \x20   next count = count + delta\n\
                     \x20   reply ok(count)\n\
                     \x20 }}\n\
                     \x20 on sub(delta : U64) -> Result<U64, Reject> {{\n\
                     \x20   require delta <= count\n\
                     \x20   next count = count - delta\n\
                     \x20   reply ok(count)\n\
                     \x20 }}\n\
                     }}\n\n\
                     deploy {name} {{\n\
                     \x20 budget steps <= {}\n\
                     }}\n",
                    budget.const_val
                );
                (family, budget, src)
            }
        };

        out.push(GeneratedSpec {
            name,
            source,
            family,
            min_len,
            max_len,
            budget,
        });
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn render_pure_spec(
    name: &str,
    arr: &str,
    out_var: &str,
    k_var: &str,
    arg_var: &str,
    min_len: u64,
    max_len: u64,
    family: ProcgenFamily,
    budget: BudgetExpr,
) -> String {
    let b_line = format!(
        "  budget steps <= {} * len({arr}) + {}",
        budget.lin_num, budget.const_val
    );
    match family {
        ProcgenFamily::Argmin(tie) => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 output {out_var}: U64\n\
             \x20 ensure {out_var} < len({arr})\n\
             \x20 ensure forall {k_var} in 0..len({arr}): {arr}[{out_var}] <= {arr}[{k_var}]\n\
             \x20 tie {}\n\
             {b_line}\n\
             }}\n",
            tie_str(tie)
        ),
        ProcgenFamily::Argmax(tie) => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 output {out_var}: U64\n\
             \x20 ensure {out_var} < len({arr})\n\
             \x20 ensure forall {k_var} in 0..len({arr}): {arr}[{k_var}] <= {arr}[{out_var}]\n\
             \x20 tie {}\n\
             {b_line}\n\
             }}\n",
            tie_str(tie)
        ),
        ProcgenFamily::Contains(op) => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 input {arg_var}: U64\n\
             \x20 output {out_var}: Bool\n\
             \x20 ensure {out_var} <-> exists {k_var} in 0..len({arr}): {arr}[{k_var}] {} {arg_var}\n\
             {b_line}\n\
             }}\n",
            cmp_str(op)
        ),
        ProcgenFamily::FirstIndex(op) => {
            let op_s = cmp_str(op);
            let neg_s = cmp_str(op.negate());
            format!(
                "spec {name} {{\n\
                 \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
                 \x20 input {arg_var}: U64\n\
                 \x20 output {out_var}: U64\n\
                 \x20 ensure ({out_var} < len({arr}) && {arr}[{out_var}] {op_s} {arg_var} && forall {k_var} in 0..{out_var}: {arr}[{k_var}] {neg_s} {arg_var})\n\
                 \x20     || ({out_var} == len({arr}) && forall {k_var} in 0..len({arr}): {arr}[{k_var}] {neg_s} {arg_var})\n\
                 {b_line}\n\
                 }}\n"
            )
        }
        ProcgenFamily::CountPred(op) => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 input {arg_var}: U64\n\
             \x20 output {out_var}: U64\n\
             \x20 ensure {out_var} == count({k_var} in 0..len({arr}): {arr}[{k_var}] {} {arg_var})\n\
             {b_line}\n\
             }}\n",
            cmp_str(op)
        ),
        ProcgenFamily::SumMod64 => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 output {out_var}: U64\n\
             \x20 ensure {out_var} == sum({arr})\n\
             {b_line}\n\
             }}\n"
        ),
        ProcgenFamily::DotProduct
        | ProcgenFamily::BinarySearch
        | ProcgenFamily::BoundedCounterMachine { .. } => String::new(),
    }
}

/// Checks a generated spec via `wrela_spec::check_source` and confirms it lowers cleanly to
/// the expected v2 `LoweredSpec` (`Pure`, multi-array `Pure`, `require`-guarded `Pure`, or `Machine`).
pub fn check_generated_spec(
    generated: &GeneratedSpec,
    defaults_bytes: &[u8],
) -> Result<CheckedSpec, String> {
    let checked = check_source(&generated.source, defaults_bytes).map_err(|e| {
        format!(
            "generated spec '{}' failed check_source: {e}",
            generated.name
        )
    })?;
    match generated.family {
        ProcgenFamily::BoundedCounterMachine { capacity } => {
            let LoweredSpec::Machine(ref m) = checked.lowered else {
                return Err(format!(
                    "generated machine spec '{}' did not lower to LoweredSpec::Machine",
                    generated.name
                ));
            };
            if capacity == 0 || m.budget != generated.budget {
                return Err(format!(
                    "generated machine spec '{}' lowered capacity/budget mismatch",
                    generated.name
                ));
            }
        }
        ProcgenFamily::DotProduct => {
            let LoweredSpec::Pure(ref p) = checked.lowered else {
                return Err(format!(
                    "generated DotProduct spec '{}' did not lower to LoweredSpec::Pure",
                    generated.name
                ));
            };
            if p.array_bounds
                != vec![
                    (generated.min_len, generated.max_len),
                    (generated.min_len, generated.max_len),
                ]
                || p.requires.is_empty()
                || p.budget != generated.budget
            {
                return Err(format!(
                    "generated DotProduct spec '{}' lowered bounds/requires/budget mismatch",
                    generated.name
                ));
            }
        }
        ProcgenFamily::BinarySearch => {
            let LoweredSpec::Pure(ref p) = checked.lowered else {
                return Err(format!(
                    "generated BinarySearch spec '{}' did not lower to LoweredSpec::Pure",
                    generated.name
                ));
            };
            if p.array_bounds != vec![(generated.min_len, generated.max_len)]
                || p.requires.is_empty()
                || p.budget != generated.budget
            {
                return Err(format!(
                    "generated BinarySearch spec '{}' lowered bounds/requires/budget mismatch",
                    generated.name
                ));
            }
        }
        _ => {
            let LoweredSpec::Pure(ref p) = checked.lowered else {
                return Err(format!(
                    "generated spec '{}' did not lower to LoweredSpec::Pure",
                    generated.name
                ));
            };
            if p.array_bounds != vec![(generated.min_len, generated.max_len)]
                || p.budget != generated.budget
            {
                return Err(format!(
                    "generated spec '{}' lowered bounds/budget mismatch",
                    generated.name
                ));
            }
        }
    }
    Ok(checked)
}

const fn eval_cmp(op: CmpOp, lhs: u64, rhs: u64) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

/// Computes a canonical valid reference output for a procedurally generated pure spec.
pub fn eval_pure_reference(generated: &GeneratedSpec, xs: &[u64], arg: u64) -> Result<u64, String> {
    let n = xs.len() as u64;
    if n < generated.min_len || n > generated.max_len {
        return Err(format!(
            "input length {n} outside spec domain [{}..{}]",
            generated.min_len, generated.max_len
        ));
    }

    let ans = match generated.family {
        ProcgenFamily::Argmin(tie) => {
            let mut best_i = 0usize;
            for i in 1..xs.len() {
                let take = match tie {
                    TiePolicy::Any | TiePolicy::Smallest => xs[i] < xs[best_i],
                    TiePolicy::Largest => xs[i] <= xs[best_i],
                };
                if take {
                    best_i = i;
                }
            }
            best_i as u64
        }
        ProcgenFamily::Argmax(tie) => {
            let mut best_i = 0usize;
            for i in 1..xs.len() {
                let take = match tie {
                    TiePolicy::Any | TiePolicy::Smallest => xs[i] > xs[best_i],
                    TiePolicy::Largest => xs[i] >= xs[best_i],
                };
                if take {
                    best_i = i;
                }
            }
            best_i as u64
        }
        ProcgenFamily::Contains(op) => u64::from(xs.iter().any(|&x| eval_cmp(op, x, arg))),
        ProcgenFamily::FirstIndex(op) => xs
            .iter()
            .position(|&x| eval_cmp(op, x, arg))
            .unwrap_or(xs.len()) as u64,
        ProcgenFamily::CountPred(op) => xs.iter().filter(|&&x| eval_cmp(op, x, arg)).count() as u64,
        ProcgenFamily::SumMod64 => xs.iter().fold(0u64, |acc, &x| acc.wrapping_add(x)),
        ProcgenFamily::BinarySearch => eval_binary_search_reference(xs, arg)?,
        ProcgenFamily::DotProduct => {
            return Err(
                "DotProduct requires two arrays; use eval_dot_product_reference".to_string(),
            );
        }
        ProcgenFamily::BoundedCounterMachine { .. } => {
            return Err(
                "BoundedCounterMachine is stateful; use eval_bounded_counter_trace".to_string(),
            );
        }
    };
    Ok(ans)
}

/// Reference oracle for modular 64-bit `DotProduct` over two equal-length arrays.
pub fn eval_dot_product_reference(a: &[u64], b: &[u64]) -> Result<u64, String> {
    if a.len() != b.len() {
        return Err(format!(
            "DotProduct precondition violated: len(a)={} != len(b)={}",
            a.len(),
            b.len()
        ));
    }
    Ok(a.iter()
        .zip(b.iter())
        .fold(0u64, |acc, (&x, &y)| acc.wrapping_add(x.wrapping_mul(y))))
}

/// Reference oracle for `BinarySearch` over a non-decreasing sorted array.
pub fn eval_binary_search_reference(xs: &[u64], target: u64) -> Result<u64, String> {
    if xs.windows(2).any(|w| w[0] > w[1]) {
        return Err("BinarySearch precondition violated: input array is not sorted".to_string());
    }
    match xs.binary_search(&target) {
        Ok(idx) => Ok(idx as u64),
        Err(_) => Ok(xs.len() as u64),
    }
}

/// Reference oracle for `BoundedCounterMachine`: executes `(op_tag, delta)` sequence where
/// `op_tag == 0` is `add(delta)` and `op_tag == 1` is `sub(delta)`.
/// Returns `(post_count, reply_result)` per step.
pub fn eval_bounded_counter_trace(capacity: u64, ops: &[(u8, u64)]) -> Vec<(u64, Result<u64, ()>)> {
    let mut count = 0u64;
    let mut trace = Vec::with_capacity(ops.len());
    for &(op, delta) in ops {
        match op {
            0 => {
                if delta <= capacity.saturating_sub(count) {
                    count += delta;
                    trace.push((count, Ok(count)));
                } else {
                    trace.push((count, Err(())));
                }
            }
            1 => {
                if delta <= count {
                    count -= delta;
                    trace.push((count, Ok(count)));
                } else {
                    trace.push((count, Err(())));
                }
            }
            _ => trace.push((count, Err(()))),
        }
    }
    trace
}

/// Verifies whether `actual` satisfies the mathematical postcondition of a generated pure spec
/// (honoring non-deterministic `TiePolicy::Any` for `Argmin`/`Argmax`).
pub fn verify_pure_output(
    generated: &GeneratedSpec,
    xs: &[u64],
    arg: u64,
    actual: u64,
) -> Result<bool, String> {
    let n = xs.len() as u64;
    if n < generated.min_len || n > generated.max_len {
        return Err(format!(
            "input length {n} outside spec domain [{}..{}]",
            generated.min_len, generated.max_len
        ));
    }

    let ok = match generated.family {
        ProcgenFamily::Argmin(TiePolicy::Any) => {
            if (actual as usize) >= xs.len() {
                false
            } else {
                let chosen = xs[actual as usize];
                xs.iter().all(|&x| chosen <= x)
            }
        }
        ProcgenFamily::Argmax(TiePolicy::Any) => {
            if (actual as usize) >= xs.len() {
                false
            } else {
                let chosen = xs[actual as usize];
                xs.iter().all(|&x| x <= chosen)
            }
        }
        ProcgenFamily::BinarySearch => {
            if xs.windows(2).any(|w| w[0] > w[1]) {
                return Err(
                    "BinarySearch precondition violated: input array is not sorted".to_string(),
                );
            }
            if (actual as usize) < xs.len() {
                xs[actual as usize] == arg
            } else if (actual as usize) == xs.len() {
                !xs.contains(&arg)
            } else {
                false
            }
        }
        _ => eval_pure_reference(generated, xs, arg)? == actual,
    };
    Ok(ok)
}

/// Generates deterministic edge-case and random test inputs within `[min_len..=max_len]`.
pub fn generate_pure_test_inputs(min_len: usize, max_len: usize, seed: u64) -> Vec<PureTestInput> {
    let mut rng = SplitMix64::new(seed ^ 0x1234_5678_9abc_def0);
    let mut cases = Vec::new();
    let min_l = min_len.max(1);
    let max_l = max_len.max(min_l);

    // 1. All zeros at min_len
    cases.push(PureTestInput {
        label: "all_zeros_min".to_string(),
        xs: vec![0u64; min_l],
        arg: 0,
    });

    // 2. All u64::MAX at min_len
    cases.push(PureTestInput {
        label: "all_max_min".to_string(),
        xs: vec![u64::MAX; min_l],
        arg: u64::MAX,
    });

    // 3. Signed/unsigned boundary mix (catches signed vs unsigned bugs like SLT vs SLTU!)
    let boundary_vals = [
        0u64,
        1,
        i64::MAX as u64,
        i64::MIN as u64,
        u64::MAX - 1,
        u64::MAX,
    ];
    let b_len = max_l.min(min_l.max(boundary_vals.len()));
    let xs_boundary: Vec<u64> = (0..b_len)
        .map(|i| boundary_vals[i % boundary_vals.len()])
        .collect();
    cases.push(PureTestInput {
        label: "u64_boundaries".to_string(),
        xs: xs_boundary,
        arg: i64::MIN as u64,
    });

    // 4. All-equal ties
    let tie_len = max_l.min(min_l.max(7));
    cases.push(PureTestInput {
        label: "all_ties".to_string(),
        xs: vec![42u64; tie_len],
        arg: 42,
    });

    // 5. Strictly ascending & descending
    let ramp_len = max_l.min(min_l.max(9));
    cases.push(PureTestInput {
        label: "ascending".to_string(),
        xs: (0..ramp_len as u64).map(|i| i * 10 + 5).collect(),
        arg: 35,
    });
    cases.push(PureTestInput {
        label: "descending".to_string(),
        xs: (0..ramp_len as u64).rev().map(|i| i * 10 + 5).collect(),
        arg: 35,
    });

    // 6. Max-length test case
    let xs_max: Vec<u64> = (0..max_l).map(|_| rng.next_u64()).collect();
    let max_arg = xs_max[max_l / 2];
    cases.push(PureTestInput {
        label: "max_len_random".to_string(),
        xs: xs_max,
        arg: max_arg,
    });

    // 7. Random cases (mix of present and fresh targets)
    for r in 0..6 {
        let len = rng.gen_range(min_l as u64, max_l as u64) as usize;
        let xs: Vec<u64> = (0..len)
            .map(|_| match rng.next_u64() % 5 {
                0 => 0,
                1 => u64::MAX,
                2 => i64::MIN as u64,
                3 => rng.next_u64() % 16,
                _ => rng.next_u64(),
            })
            .collect();
        let arg = if r % 2 == 0 {
            xs[(rng.next_u64() as usize) % xs.len()]
        } else {
            rng.next_u64() % 20
        };
        cases.push(PureTestInput {
            label: format!("random_{r}"),
            xs,
            arg,
        });
    }

    cases
}
