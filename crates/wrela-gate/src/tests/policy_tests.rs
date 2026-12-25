use super::*;
use wrela_spec::sha256;

#[test]
fn monotone_dominance_rejects_alu_for_muldiv_tradeoff() {
    let old = CostVec {
        alu: 10,
        mem: 4,
        branch: 2,
        mul_div: 0,
    };
    // Strictly better on ALU, equal elsewhere -> dominates.
    let better = CostVec {
        alu: 8,
        mem: 4,
        branch: 2,
        mul_div: 0,
    };
    assert_eq!(compare_runtime_cost(better, old), DominanceVerdict::Dominates);
    assert_eq!(compare_runtime_cost(old, better), DominanceVerdict::Dominated);
    assert_eq!(compare_runtime_cost(old, old), DominanceVerdict::Equal);

    // Fewer ALU ops, but introduced 1 mul_div -> INCOMPARABLE (anti-goodharting).
    let tradeoff = CostVec {
        alu: 2,
        mem: 4,
        branch: 2,
        mul_div: 1,
    };
    assert_eq!(
        compare_runtime_cost(tradeoff, old),
        DominanceVerdict::Incomparable
    );
}

#[test]
fn pareto_frontier_5d_preserves_incomparable_and_drops_dominated() {
    let c1 = CandidateMetrics::from_constant_cost(
        sha256(b"c1"),
        CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
        32,
    );
    let c2 = CandidateMetrics::from_constant_cost(
        sha256(b"c2"),
        CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
        40, // strictly dominated by c1 on both alu and code_bytes
    );
    let c3 = CandidateMetrics::from_constant_cost(
        sha256(b"c3"),
        CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
        64, // faster alu than c1, larger code -> Pareto incomparable
    );
    let c4 = CandidateMetrics::from_constant_cost(
        sha256(b"c4"),
        CostVec { alu: 10, mem: 3, branch: 2, mul_div: 0 },
        32, // strictly dominates c1 (fewer mem, same else)
    );

    let frontier = pareto_frontier(&[c1.clone(), c2.clone(), c3.clone(), c4.clone()]);
    assert_eq!(frontier.len(), 2);
    assert!(frontier.contains(&c3.receipt_id));
    assert!(frontier.contains(&c4.receipt_id));
    assert!(!frontier.contains(&c1.receipt_id));
    assert!(!frontier.contains(&c2.receipt_id));
}

#[test]
fn map_elites_classifies_rv64im_words_and_updates_cells() {
    // Branchless RV64I tiny program: 2 instructions (8 bytes)
    let addi = 0x00100513u32; // addi a0, x0, 1
    let ret = 0x00008067u32;  // jalr x0, ra, 0
    let n1 = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Standalone);
    assert_eq!(n1.control_style, ControlStyle::Branchless);
    assert_eq!(n1.isa_profile, IsaProfile::Rv64I);
    assert_eq!(n1.size_bucket, SizeBucket::Tiny);
    assert_eq!(n1.reuse_bucket, ReuseBucket::Standalone);
    assert_eq!(n1.composition_style, CompositionStyle::Standalone);

    // Branching RV64IM small program: 10 instructions (40 bytes) with BEQ (0x63) + MUL (op=0x33, f7=1)
    let beq = 0x00050463u32;
    let mul = (0x01 << 25) | 0x33;
    let mut prog = vec![addi; 8];
    prog.push(beq);
    prog.push(mul);
    let n2 = classify_rv64_niche(&prog, true, CompositionStyle::Modular);
    assert_eq!(n2.control_style, ControlStyle::Branching);
    assert_eq!(n2.isa_profile, IsaProfile::Rv64IM);
    assert_eq!(n2.size_bucket, SizeBucket::Small);
    assert_eq!(n2.reuse_bucket, ReuseBucket::StdlibBacked);
    assert_eq!(n2.composition_style, CompositionStyle::Modular);

    // Distinct CompositionStyle occupies its own MAP-Elites cell and round-trips JSON/Display.
    let n_fused = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Fused);
    assert_ne!(n1, n_fused);
    assert_eq!(n_fused.to_string(), "branchless/rv64i/tiny/standalone/fused");
    assert_eq!(NicheKey::from_json(&n_fused.to_json()).unwrap(), n_fused);
    assert_eq!("standalone".parse::<CompositionStyle>().unwrap(), CompositionStyle::Standalone);
    assert_eq!("modular".parse::<CompositionStyle>().unwrap(), CompositionStyle::Modular);
    assert_eq!("fused".parse::<CompositionStyle>().unwrap(), CompositionStyle::Fused);
    assert!("bogus".parse::<CompositionStyle>().is_err());

    let mut archive = MapElitesArchive::new();
    let e1 = CandidateMetrics::from_constant_cost(
        sha256(b"e1"),
        CostVec { alu: 10, mem: 2, branch: 1, mul_div: 0 },
        16,
    );
    assert_eq!(archive.record(n1, e1.clone()), ArchiveInsertOutcome::InsertedNewNiche);

    // Equal runtime cost, smaller code -> replaces in cell
    let e2 = CandidateMetrics::from_constant_cost(sha256(b"e2"), e1.cost, 8);
    assert_eq!(archive.record(n1, e2.clone()), ArchiveInsertOutcome::ReplacedSmallerCode);
    assert_eq!(archive.cells[&n1].receipt_id, e2.receipt_id);

    // Incomparable runtime cost -> does not overwrite cell, but kept on Pareto frontier!
    let e3 = CandidateMetrics::from_constant_cost(
        sha256(b"e3"),
        CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
        12,
    );
    assert_eq!(archive.record(n1, e3.clone()), ArchiveInsertOutcome::KeptExisting);
    assert_eq!(archive.cells[&n1].receipt_id, e2.receipt_id);
    assert!(archive.pareto.iter().any(|p| p.receipt_id == e3.receipt_id));
}

#[test]
fn mdl_distill_accepts_compression_and_blocks_gaming() {
    let shared_body = "\
theorem loop_inv_step (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) :\n\
    a + b <= c + d := by\n\
  have h13 : a <= c := Nat.le_trans h1 h2\n\
  have h24 : b <= d := Nat.le_trans h2 h3\n\
  exact Nat.add_le_add h13 h24\n";
    let baseline_1 = format!(
        "-- huge fake comment padding\n/- nested /- block -/ comment -/\n{shared_body}\
             theorem spec1 (x y z w : Nat) (hx : x <= y) (hy : y <= z) (hz : z <= w) : x + y <= z + w := loop_inv_step x y z w hx hy hz\n"
    );
    let baseline_2 = format!(
        "{shared_body}\
             theorem spec2 (p q r s : Nat) (hp : p <= q) (hq : q <= r) (hr : r <= s) : p + q <= r + s := loop_inv_step p q r s hp hq hr\n"
    );
    let ref_1 = "import SharedLib\ntheorem spec1 (x y z w : Nat) (hx : x <= y) (hy : y <= z) (hz : z <= w) : x + y <= z + w := SharedLib.loop_inv_step x y z w hx hy hz\n";
    let ref_2 = "import SharedLib\ntheorem spec2 (p q r s : Nat) (hp : p <= q) (hq : q <= r) (hr : r <= s) : p + q <= r + s := SharedLib.loop_inv_step p q r s hp hq hr\n";

    let b1 = BehaviorId(sha256(b"spec1"));
    let b2 = BehaviorId(sha256(b"spec2"));

    // Comment padding must NOT change normalized size.
    assert_eq!(
        normalized_proof_size(shared_body),
        normalized_proof_size(&format!("-- comment\n/- nested /- x -/ -/\n   {shared_body}   "))
    );

    // Real compression across 2 distinct specs succeeds.
    let report = check_mdl_distill(
        "SharedLib",
        shared_body,
        &[
            DistillPair {
                behavior_id: b1,
                baseline_proof: baseline_1.clone(),
                refactored_proof: ref_1.to_string(),
            },
            DistillPair {
                behavior_id: b2,
                baseline_proof: baseline_2.clone(),
                refactored_proof: ref_2.to_string(),
            },
        ],
    )
    .expect("real MDL compression must succeed");
    assert!(report.after_total < report.before_total);
    assert_eq!(report.spec_count, 2);

    // Single spec rejected.
    assert!(matches!(
        check_mdl_distill(
            "SharedLib",
            shared_body,
            &[DistillPair {
                behavior_id: b1,
                baseline_proof: baseline_1.clone(),
                refactored_proof: ref_1.to_string(),
            }]
        ),
        Err(PolicyError::InsufficientSpecs { found: 1, required: 2 })
    ));

    // Duplicate behavior_id rejected.
    assert!(matches!(
        check_mdl_distill(
            "SharedLib",
            shared_body,
            &[
                DistillPair {
                    behavior_id: b1,
                    baseline_proof: baseline_1.clone(),
                    refactored_proof: ref_1.to_string(),
                },
                DistillPair {
                    behavior_id: b1,
                    baseline_proof: baseline_2.clone(),
                    refactored_proof: ref_2.to_string(),
                },
            ]
        ),
        Err(PolicyError::DuplicateBehaviorId { .. })
    ));

    // Spam library mentioned only in comment rejected.
    assert!(matches!(
        check_mdl_distill(
            "SharedLib",
            shared_body,
            &[
                DistillPair {
                    behavior_id: b1,
                    baseline_proof: baseline_1.clone(),
                    refactored_proof: "-- import SharedLib\ntheorem spec1 : True := trivial".to_string(),
                },
                DistillPair {
                    behavior_id: b2,
                    baseline_proof: baseline_2.clone(),
                    refactored_proof: ref_2.to_string(),
                },
            ]
        ),
        Err(PolicyError::UnusedLibrary { .. })
    ));

    // No compression (bloated library) rejected.
    let bloated_lib = format!("{shared_body}\n{shared_body}\n{shared_body}\n");
    assert!(matches!(
        check_mdl_distill(
            "SharedLib",
            &bloated_lib,
            &[
                DistillPair {
                    behavior_id: b1,
                    baseline_proof: baseline_1,
                    refactored_proof: ref_1.to_string(),
                },
                DistillPair {
                    behavior_id: b2,
                    baseline_proof: baseline_2,
                    refactored_proof: ref_2.to_string(),
                },
            ]
        ),
        Err(PolicyError::NoMdlCompression { .. })
    ));
}

#[test]
fn c1_strip_comments_handles_char_literals_and_proof_uses_library_blocks_spoofing() {
    // Char literals `'\"'`, `'"'`, `'\\'`, `'\''` must NEVER open a string literal.
    let src_with_chars = "\
def q1 : Char := '\\\"' -- comment after escaped quote
def q2 : Char := '\"'  -- comment after raw quote
def bs : Char := '\\\\' /- block comment -/
def sq : Char := '\\'' -- comment after escaped single quote
theorem prime' (x' : Nat) : x' = x' := rfl -- comment after prime ident
";
    let stripped = strip_lean_comments(src_with_chars);
    assert!(!stripped.contains("comment after"), "got:\n{stripped}");
    assert!(!stripped.contains("block comment"), "got:\n{stripped}");
    assert!(stripped.contains("'\\\"'"));
    assert!(stripped.contains("'\"'"));
    assert!(stripped.contains("'\\\\'"));
    assert!(stripped.contains("'\\''"));
    assert!(stripped.contains("theorem prime'"));

    let shared_lib_src = "namespace SharedLib\ntheorem helper : Nat := 0\nend SharedLib\n";

    // String literal `"Init."` or `"SharedLib.foo"` must NOT count as library usage!
    assert!(!proof_uses_library(
        "import SharedLib\ndef s := \"SharedLib.helper\"\n",
        "SharedLib",
        shared_lib_src,
    ));
    assert!(!proof_uses_library(
        "import Init\ndef s := \"Init.foo\"\n",
        "Init",
        "def foo : Nat := 0\n",
    ));

    // Bare `import SharedLib` without any code usage MUST be rejected!
    assert!(!proof_uses_library(
        "import SharedLib\ntheorem p : True := trivial\n",
        "SharedLib",
        shared_lib_src,
    ));

    // Qualified reference without `import SharedLib` MUST be rejected!
    assert!(!proof_uses_library(
        "theorem p : Nat := SharedLib.helper\n",
        "SharedLib",
        shared_lib_src,
    ));

    // Char literal `'\"'` cannot be used to smuggle commented-out `SharedLib.helper`!
    assert!(!proof_uses_library(
        "import SharedLib\ndef c := '\\\"'\n-- SharedLib.helper\n",
        "SharedLib",
        shared_lib_src,
    ));

    // Bare `open SharedLib` with zero code usage (or only string literal) MUST be rejected!
    assert!(!proof_uses_library(
        "import SharedLib\nopen SharedLib\n",
        "SharedLib",
        shared_lib_src,
    ));
    assert!(!proof_uses_library(
        "import SharedLib\nopen SharedLib\ndef s := \"helper\"\n",
        "SharedLib",
        shared_lib_src,
    ));

    // Valid `import` + qualified `<Lib>.<ident>` succeeds.
    assert!(proof_uses_library(
        "import SharedLib\ntheorem p : Nat := SharedLib.helper\n",
        "SharedLib",
        shared_lib_src,
    ));

    // Valid `import` + `open <Lib>` + real code usage of declared name succeeds.
    assert!(proof_uses_library(
        "import SharedLib\nopen SharedLib\ntheorem p : Nat := by\n  exact helper\n",
        "SharedLib",
        shared_lib_src,
    ));
}

#[test]
fn h4_raw_strings_guillemets_and_unused_open_junk_lib_spoofing_blocked() {
    // 1. Raw strings (`r#"\"#` and `r#"\""#`): `\` does NOT escape `"`!
    let raw_str_src = "def a := r#\"\\\"# -- trailing comment 1\ndef b := r#\"\\\"\"# /- block -/\ndef c := r\"\\\"\n";
    let stripped_raw = strip_lean_comments(raw_str_src);
    assert!(
        !stripped_raw.contains("trailing comment"),
        "raw string `r#\"\\\"#` must close before comment, got:\n{stripped_raw}"
    );
    assert!(
        !stripped_raw.contains("block"),
        "raw string `r#\"\\\"\"#` must close before block comment, got:\n{stripped_raw}"
    );
    assert!(stripped_raw.contains("r#\"\\\"#"));
    assert!(stripped_raw.contains("r#\"\\\"\"#"));

    // Normalized proof size must NOT inflate via comments after `r#"\"#` or `r#"\""#`!
    let base_raw = "def a := r#\"\\\"#\ndef b := r#\"\\\"\"#\n";
    let padded_raw = "def a := r#\"\\\"# -- huge comment padding 1234567890\ndef b := r#\"\\\"\"# /- huge block comment -/\n";
    assert_eq!(normalized_proof_size(base_raw), normalized_proof_size(padded_raw));

    // 2. French guillemet identifiers (`«"»`, `«-- x»`): `"` inside `«...»` must NOT start a string!
    let guil_src = "def «\"» : Nat := 1 -- comment after guillemet quote\ndef «-- not comment» : Nat := 2\n";
    let stripped_guil = strip_lean_comments(guil_src);
    assert!(
        !stripped_guil.contains("comment after guillemet"),
        "guillemet `«\"»` must not open string literal, got:\n{stripped_guil}"
    );
    assert!(stripped_guil.contains("«-- not comment»"));

    let base_guil = "def «\"» : Nat := 1\n";
    let padded_guil = "def «\"» : Nat := 1 -- massive fake padding for MDL gaming\n";
    assert_eq!(normalized_proof_size(base_guil), normalized_proof_size(padded_guil));

    // 3. Raw strings and guillemets CANNOT smuggle fake library usage!
    let junk_lib_src = "\
namespace JunkLib
private theorem secret_only : True := trivial
theorem unused_helper : True := trivial
end JunkLib
";
    assert!(!proof_uses_library(
        "import JunkLib\ndef s := r#\"\\\"#\n-- JunkLib.unused_helper\n",
        "JunkLib",
        junk_lib_src,
    ));
    assert!(!proof_uses_library(
        "import JunkLib\ndef s := r#\"JunkLib.unused_helper\"#\n",
        "JunkLib",
        junk_lib_src,
    ));
    assert!(!proof_uses_library(
        "import JunkLib\ndef «\"» := 1\n-- JunkLib.unused_helper\n",
        "JunkLib",
        junk_lib_src,
    ));

    // 4. Unused `open JunkLib` with ordinary code identifiers (e.g. `trivial`, `Nat.add`) MUST be rejected!
    assert!(!proof_uses_library(
        "import JunkLib\nopen JunkLib\ntheorem p : True := trivial\n",
        "JunkLib",
        junk_lib_src,
    ));
    assert!(!proof_uses_library(
        "import JunkLib\nopen JunkLib\ntheorem p (x : Nat) : x = x := by\n  exact rfl\n",
        "JunkLib",
        junk_lib_src,
    ));
    // Referencing a `private` declaration from JunkLib does NOT count!
    assert!(!proof_uses_library(
        "import JunkLib\nopen JunkLib\ntheorem p : True := secret_only\n",
        "JunkLib",
        junk_lib_src,
    ));
    // Referencing a real public declaration from JunkLib DOES succeed!
    assert!(proof_uses_library(
        "import JunkLib\nopen JunkLib\ntheorem p : True := unused_helper\n",
        "JunkLib",
        junk_lib_src,
    ));
}

#[test]
fn stage3_string_literal_cap_cfg_niche_and_5d_pareto_dedup() {
    // 1. String literal size capping blocks 5KB baseline padding in both standard and raw strings.
    let small_pad = "def _mdl_pad : String := \"A\"\ntheorem ok : True := trivial\n";
    let huge_pad = format!(
        "def _mdl_pad : String := \"{}\"\ntheorem ok : True := trivial\n",
        "A".repeat(5000)
    );
    let huge_raw_pad = format!(
        "def _mdl_pad : String := r#\"{}\"#\ntheorem ok : True := trivial\n",
        "B".repeat(5000)
    );
    assert_eq!(normalized_proof_size(small_pad), normalized_proof_size(&huge_pad));
    assert_eq!(normalized_proof_size(small_pad), normalized_proof_size(&huge_raw_pad));

    // 2. CFG-reachable `classify_rv64_niche`:
    //    a) JALR loop (with zero 0x63 B-type branches) is classified as Branching.
    let auipc_t0_0 = 0x0000_0297u32; // auipc t0, 0
    let jalr_x0_t0 = 0x0002_8067u32; // jalr x0, t0, 0 (NOT ret!)
    let n_jalr = classify_rv64_niche(&[auipc_t0_0, jalr_x0_t0], false, CompositionStyle::Standalone);
    assert_eq!(n_jalr.control_style, ControlStyle::Branching);
    assert_eq!(n_jalr.isa_profile, IsaProfile::Rv64I);

    //    b) JAL loop is classified as Branching.
    let jal_self = 0x0000_006fu32; // jal x0, 0
    let n_jal = classify_rv64_niche(&[jal_self], false, CompositionStyle::Standalone);
    assert_eq!(n_jal.control_style, ControlStyle::Branching);

    //    c) Dead unreachable MUL placed after `ret` (0x0000_8067) is ignored -> Rv64I + Branchless!
    let addi = 0x0010_0513u32;
    let ret = 0x0000_8067u32;
    let mul = (0x01 << 25) | 0x33;
    let n_dead_mul = classify_rv64_niche(&[addi, ret, mul], false, CompositionStyle::Standalone);
    assert_eq!(n_dead_mul.control_style, ControlStyle::Branchless);
    assert_eq!(n_dead_mul.isa_profile, IsaProfile::Rv64I);

    //    d) Reachable MUL via conditional branch IS classified as Branching + Rv64IM!
    let beq_plus8 = 0x0000_0463u32; // beq x0, x0, +8 -> jumps to word 2 (mul)
    let n_live_mul = classify_rv64_niche(&[beq_plus8, ret, mul, ret], false, CompositionStyle::Standalone);
    assert_eq!(n_live_mul.control_style, ControlStyle::Branching);
    assert_eq!(n_live_mul.isa_profile, IsaProfile::Rv64IM);

    // 3. 5D-metric Pareto deduplication prevents equal-cost duplicate receipts piling up.
    let mut archive = MapElitesArchive::new();
    let cost = CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 };
    let niche = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Standalone);
    for i in 0u8..5 {
        archive.record(
            niche,
            CandidateMetrics::from_constant_cost(sha256(&[b'd', i]), cost, 32),
        );
    }
    assert_eq!(
        archive.pareto.len(),
        1,
        "identical 5D metric tuples must deduplicate to 1 Pareto entry"
    );

    // 4. Unified CostBound dominance rejects n=1 regressions even when n=max improves,
    //    and handles rational/logarithmic bounds via exact u128 `dominates_range_with_rep`!
    let old_b = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0);
    let reg_b = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0); // 3.2x ALU regression at n=1!
    assert_eq!(
        compare_5d_cost_bound_range(&reg_b, 56, &old_b, 56, 1, 1024, 1024),
        DominanceVerdict::Incomparable
    );
    assert_eq!(
        compare_cost_bound_range_with_rep(&reg_b, &old_b, 1, 1024, 1024),
        DominanceVerdict::Incomparable
    );
    let better_b = CostBound::parse("alu=3/2*n+0,mem=1*n+0,branch=2*n+0,mul_div=0").unwrap();
    assert_eq!(
        compare_5d_cost_bound_range(&better_b, 56, &old_b, 56, 1, 1024, 1024),
        DominanceVerdict::Dominates
    );
    assert_eq!(
        compare_cost_bound_range_with_rep(&better_b, &old_b, 1, 1024, 1024),
        DominanceVerdict::Dominates
    );

    // Modular vs Fused coexist in distinct MAP-Elites cells without overwriting each other.
    let n_mod = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Modular);
    let n_fus = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Fused);
    let mut comp_archive = MapElitesArchive::new();
    assert_eq!(
        comp_archive.record(
            n_mod,
            CandidateMetrics::from_constant_cost(
                sha256(b"mod"),
                CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
                64,
            ),
        ),
        ArchiveInsertOutcome::InsertedNewNiche
    );
    assert_eq!(
        comp_archive.record(
            n_fus,
            CandidateMetrics::from_constant_cost(
                sha256(b"fus"),
                CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
                96,
            ),
        ),
        ArchiveInsertOutcome::InsertedNewNiche
    );
    assert_eq!(comp_archive.cells.len(), 2);
    assert_eq!(comp_archive.pareto.len(), 2);
}

#[test]
fn audit_m8_5d_range_dominance_and_archive_n1_regression_blocking() {
    // 1. compare_5d_cost_bound_range: `new <= old` everywhere across [1..=1024], strictly
    //    smaller at n=1, EQUAL at rep_n=1024, and equal code_bytes -> Incomparable (not Dominates!).
    let old_eq_rep = CostBound::from_linear(1, 1024, 1, 0, 1, 0, 0, 0); // alu(1)=1025, alu(1024)=2048
    let new_eq_rep = CostBound::from_linear(2, 0, 1, 0, 1, 0, 0, 0); // alu(1)=2, alu(1024)=2048
    assert_eq!(
        compare_cost_bound_range_with_rep(&new_eq_rep, &old_eq_rep, 1, 1024, 1024),
        DominanceVerdict::Incomparable
    );
    assert_eq!(
        compare_5d_cost_bound_range(&new_eq_rep, 64, &old_eq_rep, 64, 1, 1024, 1024),
        DominanceVerdict::Incomparable
    );
    assert_eq!(
        compare_5d_cost_bound_range(&old_eq_rep, 64, &new_eq_rep, 64, 1, 1024, 1024),
        DominanceVerdict::Incomparable
    );
    // With strictly smaller code_bytes, `new` DOES strictly dominate on axis 5!
    assert_eq!(
        compare_5d_cost_bound_range(&new_eq_rep, 60, &old_eq_rep, 64, 1, 1024, 1024),
        DominanceVerdict::Dominates
    );
    assert_eq!(
        compare_5d_cost_bound_range(&old_eq_rep, 64, &new_eq_rep, 60, 1, 1024, 1024),
        DominanceVerdict::Dominated
    );

    // 2. MapElitesArchive full [min_n..=max_n] dominance blocks n=1 regression!
    let addi = 0x0010_0513u32;
    let ret = 0x0000_8067u32;
    let niche = classify_rv64_niche(&[addi, ret], false, CompositionStyle::Standalone);
    let base_bound = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0); // n=1: alu=5; n=1024: alu=5120
    let reg_bound = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0); // n=1: alu=16 (>5!); n=1024: alu=3085
    let dom_bound = CostBound::from_linear(3, 0, 1, 0, 2, 0, 0, 0); // dominates at EVERY n in 1..=1024

    let base_entry = ArchiveEntry::from_cost_bound(sha256(b"base"), base_bound, 1, 1024, 56);
    let reg_entry = ArchiveEntry::from_cost_bound(sha256(b"reg"), reg_bound, 1, 1024, 56);
    let dom_entry = ArchiveEntry::from_cost_bound(sha256(b"dom"), dom_bound, 1, 1024, 56);

    let mut archive = MapElitesArchive::new();
    assert_eq!(
        archive.record(niche, base_entry.clone()),
        ArchiveInsertOutcome::InsertedNewNiche
    );
    // n=1 regression MUST NOT replace cell and MUST NOT evict baseline from Pareto frontier!
    assert_eq!(
        archive.record(niche, reg_entry.clone()),
        ArchiveInsertOutcome::KeptExisting
    );
    assert_eq!(archive.cells[&niche].receipt_id, base_entry.receipt_id);
    assert_eq!(archive.pareto.len(), 2);
    assert!(archive.pareto.iter().any(|p| p.receipt_id == base_entry.receipt_id));
    assert!(archive.pareto.iter().any(|p| p.receipt_id == reg_entry.receipt_id));

    // JSON round-trip preserves full CostBound, min_n, and max_n!
    let roundtrip = MapElitesArchive::from_json(&archive.to_json()).unwrap();
    assert_eq!(roundtrip, archive);
    assert_eq!(roundtrip.cells[&niche].cost_bound, base_bound);
    assert_eq!(roundtrip.cells[&niche].min_n, 1);
    assert_eq!(roundtrip.cells[&niche].max_n, 1024);

    // Truly dominating bound across ALL n in 1..=1024 DOES replace cell and evicts BOTH others!
    assert_eq!(
        archive.record(niche, dom_entry.clone()),
        ArchiveInsertOutcome::ReplacedDominated
    );
    assert_eq!(archive.cells[&niche].receipt_id, dom_entry.receipt_id);
    assert_eq!(archive.pareto.len(), 1);
    assert_eq!(archive.pareto[0].receipt_id, dom_entry.receipt_id);
}
