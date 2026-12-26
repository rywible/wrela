use std::collections::HashSet;
use wrela_policy::procgen::*;
use wrela_spec::{BudgetExpr, TiePolicy};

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

        let fam = match generated.family {
            ProcgenFamily::Argmin(_) => "argmin",
            ProcgenFamily::Argmax(_) => "argmax",
            ProcgenFamily::Contains(_) => "contains",
            ProcgenFamily::FirstIndex(_) => "first_index",
            ProcgenFamily::CountPred(_) => "count_pred",
            ProcgenFamily::SumMod64 => "sum_mod64",
            ProcgenFamily::DotProduct => "dot_product",
            ProcgenFamily::BinarySearch => "binary_search",
            ProcgenFamily::BoundedCounterMachine { .. } => "bounded_counter",
        };
        families.insert(fam);

        let inputs = generate_pure_test_inputs(
            generated.min_len as usize,
            generated.max_len as usize,
            99,
        );
        assert!(inputs.len() >= 10);
        for tc in &inputs {
            let expected = eval_pure_reference(generated, &tc.xs, tc.arg).expect("reference eval");
            assert!(verify_pure_output(generated, &tc.xs, tc.arg, expected).unwrap());
        }
    }

    assert_eq!(families.len(), 6);
    assert_eq!(behavior_ids.len(), 18);
}

#[test]
fn reference_oracle_handles_tie_any() {
    let generated = GeneratedSpec {
        name: "argmin_any".to_string(),
        source: String::new(),
        family: ProcgenFamily::Argmin(TiePolicy::Any),
        min_len: 1,
        max_len: 16,
        budget: BudgetExpr {
            lin_num: 20,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 40,
        },
    };
    let xs = [5, 1, 9, 1, 7];
    assert!(verify_pure_output(&generated, &xs, 0, 1).unwrap());
    assert!(verify_pure_output(&generated, &xs, 0, 3).unwrap());
    assert!(!verify_pure_output(&generated, &xs, 0, 0).unwrap());
    assert!(!verify_pure_output(&generated, &xs, 0, 5).unwrap());
}

#[test]
fn audit_l10_splitmix_gen_range_full_u64_no_overflow() {
    let mut rng = SplitMix64::new(12345);
    for _ in 0..32 {
        let _ = rng.gen_range(0, u64::MAX);
        let v = rng.gen_range(1, u64::MAX);
        assert!(v >= 1);
        assert_eq!(rng.gen_range(u64::MAX, u64::MAX), u64::MAX);
    }
}

#[test]
fn eval_suite_core_and_full_parse_and_generate() {
    assert_eq!(EvalSuite::parse("core").unwrap(), EvalSuite::Core);
    assert_eq!(EvalSuite::parse("v1").unwrap(), EvalSuite::Core);
    assert_eq!(EvalSuite::parse("full").unwrap(), EvalSuite::Full);
    assert_eq!(EvalSuite::parse("v2").unwrap(), EvalSuite::Full);
    assert!(EvalSuite::parse("unknown").is_err());

    let core_specs = generate_suite_specs(EvalSuite::Core, 77, 6);
    let full_specs = generate_suite_specs(EvalSuite::Full, 77, 9);
    assert_eq!(core_specs.len(), 6);
    assert_eq!(full_specs.len(), 9);
    for s in core_specs.iter().chain(full_specs.iter()) {
        assert!(check_generated_spec(s, DEFAULTS).is_ok());
    }
}
