//! Held-out procedural `.wrela` specification generator and pure Rust reference oracle.
//!
//! Used by `wrela eval-compiler` to defeat lookup-table / memorizing compilers with fresh
//! unseen bounds, randomized identifiers, comparators, and tie policies.

use wrela_spec::{
    BudgetSpec, CheckedSpec, CmpOp, LoweredSpec, PureTask, TiePolicy, check_source,
};
#[cfg(test)]
use wrela_spec::MachineTask;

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
        let span = high_inclusive - low + 1;
        low + (self.next_u64() % span)
    }

    fn choose<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        let idx = (self.next_u64() as usize) % slice.len();
        &slice[idx]
    }
}

/// One generated held-out `.wrela` specification together with its expected `LoweredSpec`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratedSpec {
    pub name: String,
    pub source: String,
    pub expected_lowered: LoweredSpec,
}

/// Deterministic input vector for evaluating a pure RV64IM binary against the reference oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureTestInput {
    pub label: String,
    pub xs: Vec<u64>,
    pub arg: u64,
}

/// Reference output for a stateful machine handler transition.
#[cfg(test)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineRefOutput {
    pub status: u64,
    pub reply: u64,
    pub post_state: Vec<u64>,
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
const OUT_NAMES: [&str; 6] = ["res", "ans", "pos", "best", "val", "out"];
const IDX_NAMES: [&str; 5] = ["i", "j", "k", "m", "idx"];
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
/// The first 12 specs cycle across all 6 `PureTask` families (`Argmin`, `Argmax`, `Contains`,
/// `FirstIndex`, `CountPred`, `SumMod64`) while exercising diverse `CmpOp`s, `TiePolicy`s,
/// randomized identifiers, varied `min_len..max_len` bounds, and valid linear budgets.
pub fn generate_specs(seed: u64, count: usize) -> Vec<GeneratedSpec> {
    let mut rng = SplitMix64::new(seed ^ 0xa5a5_5a5a_f00d_cafe);
    let mut out = Vec::with_capacity(count);

    for idx in 0..count {
        let name = format!("proc_{seed}_{idx}");
        let arr = *rng.choose(&ARR_NAMES);
        let out_var = *rng.choose(&OUT_NAMES);
        let k_var = *rng.choose(&IDX_NAMES);
        let arg_var = *rng.choose(&ARG_NAMES);

        let min_len = rng.gen_range(1, 8);
        let max_len = rng.gen_range(min_len.max(8), 256);
        let per_n = rng.gen_range(12, 48);
        let const_s = rng.gen_range(24, 160);
        let budget = BudgetSpec {
            max_steps_per_n: per_n,
            max_steps_const: const_s,
        };

        let task = match idx % 6 {
            0 => PureTask::Argmin(ALL_TIES[(idx / 6 + (rng.next_u64() as usize)) % 3]),
            1 => PureTask::Argmax(ALL_TIES[(idx / 6 + (rng.next_u64() as usize)) % 3]),
            2 => PureTask::Contains(ALL_CMPS[(idx / 6 + (rng.next_u64() as usize)) % 6]),
            3 => PureTask::FirstIndex(ALL_CMPS[(idx / 6 + (rng.next_u64() as usize)) % 6]),
            4 => PureTask::CountPred(ALL_CMPS[(idx / 6 + (rng.next_u64() as usize)) % 6]),
            _ => PureTask::SumMod64,
        };

        let source = render_pure_spec(
            &name, arr, out_var, k_var, arg_var, min_len, max_len, task, budget,
        );
        let expected_lowered = LoweredSpec::Pure {
            name: name.clone(),
            min_len,
            max_len,
            task,
            budget,
        };
        out.push(GeneratedSpec {
            name,
            source,
            expected_lowered,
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
    task: PureTask,
    budget: BudgetSpec,
) -> String {
    let b_line = format!(
        "  budget steps <= {} * len({arr}) + {}",
        budget.max_steps_per_n, budget.max_steps_const
    );
    match task {
        PureTask::Argmin(tie) => format!(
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
        PureTask::Argmax(tie) => format!(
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
        PureTask::Contains(op) => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 input {arg_var}: U64\n\
             \x20 output {out_var}: Bool\n\
             \x20 ensure {out_var} <-> exists {k_var} in 0..len({arr}): {arr}[{k_var}] {} {arg_var}\n\
             {b_line}\n\
             }}\n",
            cmp_str(op)
        ),
        PureTask::FirstIndex(op) => {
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
        PureTask::CountPred(op) => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 input {arg_var}: U64\n\
             \x20 output {out_var}: U64\n\
             \x20 ensure {out_var} == count({k_var} in 0..len({arr}): {arr}[{k_var}] {} {arg_var})\n\
             {b_line}\n\
             }}\n",
            cmp_str(op)
        ),
        PureTask::SumMod64 => format!(
            "spec {name} {{\n\
             \x20 input {arr}: Array<U64>[{min_len}..{max_len}]\n\
             \x20 output {out_var}: U64\n\
             \x20 ensure {out_var} == sum({arr})\n\
             {b_line}\n\
             }}\n"
        ),
    }
}

/// Checks a generated spec via `wrela_spec::check_source` and confirms it lowers cleanly.
pub fn check_generated_spec(
    generated: &GeneratedSpec,
    defaults_bytes: &[u8],
) -> Result<CheckedSpec, String> {
    let checked = check_source(&generated.source, defaults_bytes)
        .map_err(|e| format!("generated spec '{}' failed check_source: {e}", generated.name))?;
    if checked.lowered.as_ref() != Some(&generated.expected_lowered) {
        return Err(format!(
            "generated spec '{}' lowered to {:?}, expected {:?}",
            generated.name, checked.lowered, generated.expected_lowered
        ));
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

/// Computes a canonical valid reference output for a `LoweredSpec::Pure`.
pub fn eval_pure_reference(spec: &LoweredSpec, xs: &[u64], arg: u64) -> Result<u64, String> {
    let LoweredSpec::Pure {
        min_len,
        max_len,
        task,
        ..
    } = spec
    else {
        return Err("expected pure spec for eval_pure_reference".to_string());
    };
    let n = xs.len() as u64;
    if n < *min_len || n > *max_len {
        return Err(format!(
            "input length {n} outside spec domain [{min_len}..{max_len}]"
        ));
    }

    let ans = match *task {
        PureTask::Argmin(tie) => {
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
        PureTask::Argmax(tie) => {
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
        PureTask::Contains(op) => u64::from(xs.iter().any(|&x| eval_cmp(op, x, arg))),
        PureTask::FirstIndex(op) => xs
            .iter()
            .position(|&x| eval_cmp(op, x, arg))
            .unwrap_or(xs.len()) as u64,
        PureTask::CountPred(op) => xs.iter().filter(|&&x| eval_cmp(op, x, arg)).count() as u64,
        PureTask::SumMod64 => xs.iter().fold(0u64, |acc, &x| acc.wrapping_add(x)),
    };
    Ok(ans)
}

/// Verifies whether `actual` satisfies the mathematical postcondition of a pure spec
/// (honoring non-deterministic `TiePolicy::Any` for `Argmin`/`Argmax`).
pub fn verify_pure_output(
    spec: &LoweredSpec,
    xs: &[u64],
    arg: u64,
    actual: u64,
) -> Result<bool, String> {
    let LoweredSpec::Pure {
        min_len,
        max_len,
        task,
        ..
    } = spec
    else {
        return Err("expected pure spec for verify_pure_output".to_string());
    };
    let n = xs.len() as u64;
    if n < *min_len || n > *max_len {
        return Err(format!(
            "input length {n} outside spec domain [{min_len}..{max_len}]"
        ));
    }

    let ok = match *task {
        PureTask::Argmin(TiePolicy::Any) => {
            if (actual as usize) >= xs.len() {
                false
            } else {
                let chosen = xs[actual as usize];
                xs.iter().all(|&x| chosen <= x)
            }
        }
        PureTask::Argmax(TiePolicy::Any) => {
            if (actual as usize) >= xs.len() {
                false
            } else {
                let chosen = xs[actual as usize];
                xs.iter().all(|&x| x <= chosen)
            }
        }
        _ => eval_pure_reference(spec, xs, arg)? == actual,
    };
    Ok(ok)
}

/// Evaluates the pure reference semantics of a `MachineTask` transition.
#[cfg(test)]
pub fn eval_machine_reference(
    task: MachineTask,
    state: &[u64],
    cmd: u64,
    args: [u64; 3],
) -> Result<MachineRefOutput, String> {
    match task {
        MachineTask::Seats { cap } => {
            if state.len() != 1 {
                return Err(format!(
                    "seats machine expects 1 state word, got {}",
                    state.len()
                ));
            }
            let taken = state[0];
            match cmd {
                0 => {
                    // reserve: pick smallest free seat in 0..cap
                    for seat in 0..cap {
                        if ((taken >> seat) & 1) == 0 {
                            return Ok(MachineRefOutput {
                                status: 0,
                                reply: seat,
                                post_state: vec![taken | (1u64 << seat)],
                            });
                        }
                    }
                    Ok(MachineRefOutput {
                        status: 1,
                        reply: 0,
                        post_state: vec![taken],
                    })
                }
                1 => {
                    // release(seat = args[0])
                    let seat = args[0];
                    if seat < cap && ((taken >> seat) & 1) == 1 {
                        Ok(MachineRefOutput {
                            status: 0,
                            reply: 0,
                            post_state: vec![taken & !(1u64 << seat)],
                        })
                    } else {
                        Ok(MachineRefOutput {
                            status: 1,
                            reply: 0,
                            post_state: vec![taken],
                        })
                    }
                }
                _ => Ok(MachineRefOutput {
                    status: 1,
                    reply: 0,
                    post_state: vec![taken],
                }),
            }
        }
        MachineTask::Ledger { accounts } => {
            if state.len() != accounts as usize {
                return Err(format!(
                    "ledger machine expects {accounts} state words, got {}",
                    state.len()
                ));
            }
            if cmd != 0 {
                return Ok(MachineRefOutput {
                    status: 1,
                    reply: 0,
                    post_state: state.to_vec(),
                });
            }
            let from = args[0];
            let to = args[1];
            let amt = args[2];
            if from < accounts && to < accounts && from != to {
                let f = from as usize;
                let t = to as usize;
                if amt <= state[f]
                    && let Some(new_dst) = state[t].checked_add(amt)
                {
                    let mut post = state.to_vec();
                    post[f] -= amt;
                    post[t] = new_dst;
                    return Ok(MachineRefOutput {
                        status: 0,
                        reply: 0,
                        post_state: post,
                    });
                }
            }
            Ok(MachineRefOutput {
                status: 1,
                reply: 0,
                post_state: state.to_vec(),
            })
        }
    }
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
    let boundary_vals = [0u64, 1, i64::MAX as u64, i64::MIN as u64, u64::MAX - 1, u64::MAX];
    let b_len = max_l.min(min_l.max(boundary_vals.len()));
    let xs_boundary: Vec<u64> = (0..b_len)
        .map(|i| boundary_vals[i % boundary_vals.len()])
        .collect();
    cases.push(PureTestInput {
        label: "u64_boundaries".to_string(),
        xs: xs_boundary.clone(),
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
        xs: (0..ramp_len as u64)
            .rev()
            .map(|i| i * 10 + 5)
            .collect(),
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    const DEFAULTS: &[u8] = include_bytes!("../../../wrela/defaults.wrela");

    #[test]
    fn generates_diverse_specs_that_all_check_and_lower() {
        let specs = generate_specs(2026, 18);
        assert_eq!(specs.len(), 18);

        let mut families = HashSet::new();
        let mut behavior_ids = HashSet::new();

        for generated in &specs {
            let checked = check_generated_spec(generated, DEFAULTS)
                .expect("every procedurally generated spec must parse, check, and lower");
            behavior_ids.insert(checked.behavior_id);
            match checked.lowered.expect("lowered must be Some") {
                LoweredSpec::Pure { task, min_len, max_len, .. } => {
                    let fam = match task {
                        PureTask::Argmin(_) => "argmin",
                        PureTask::Argmax(_) => "argmax",
                        PureTask::Contains(_) => "contains",
                        PureTask::FirstIndex(_) => "first_index",
                        PureTask::CountPred(_) => "count_pred",
                        PureTask::SumMod64 => "sum_mod64",
                    };
                    families.insert(fam);

                    // Reference oracle works on all generated test inputs
                    let inputs = generate_pure_test_inputs(min_len as usize, max_len as usize, 99);
                    assert!(inputs.len() >= 10);
                    for tc in &inputs {
                        let expected = eval_pure_reference(
                            &generated.expected_lowered,
                            &tc.xs,
                            tc.arg,
                        )
                        .expect("reference eval");
                        assert!(
                            verify_pure_output(&generated.expected_lowered, &tc.xs, tc.arg, expected)
                                .unwrap()
                        );
                    }
                }
                LoweredSpec::Machine { .. } => {}
            }
        }

        // All 6 PureTask families must be covered.
        assert_eq!(families.len(), 6);
        assert_eq!(behavior_ids.len(), 18);
    }

    #[test]
    fn reference_oracle_handles_tie_any_and_machines() {
        let spec = LoweredSpec::Pure {
            name: "argmin_any".to_string(),
            min_len: 1,
            max_len: 16,
            task: PureTask::Argmin(TiePolicy::Any),
            budget: BudgetSpec {
                max_steps_per_n: 20,
                max_steps_const: 40,
            },
        };
        let xs = [5, 1, 9, 1, 7];
        assert!(verify_pure_output(&spec, &xs, 0, 1).unwrap());
        assert!(verify_pure_output(&spec, &xs, 0, 3).unwrap());
        assert!(!verify_pure_output(&spec, &xs, 0, 0).unwrap());
        assert!(!verify_pure_output(&spec, &xs, 0, 5).unwrap());

        // Seats machine reserve + release + reject
        let r0 = eval_machine_reference(MachineTask::Seats { cap: 2 }, &[0], 0, [0, 0, 0]).unwrap();
        assert_eq!((r0.status, r0.reply, r0.post_state), (0, 0, vec![1]));
        let r1 = eval_machine_reference(MachineTask::Seats { cap: 2 }, &[3], 0, [0, 0, 0]).unwrap();
        assert_eq!((r1.status, r1.post_state), (1, vec![3]));

        // Ledger machine overflow guard
        let l_ov = eval_machine_reference(
            MachineTask::Ledger { accounts: 2 },
            &[10, u64::MAX - 5],
            0,
            [0, 1, 8],
        )
        .unwrap();
        assert_eq!(l_ov.status, 1);
        assert_eq!(l_ov.post_state, vec![10, u64::MAX - 5]);
    }
}
