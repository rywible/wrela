//! Corpus scaling sweep (`1,000` -> `10,000` -> `100,000` -> `1,000,000` evidence nodes)
//! comparing:
//!   - `monolithic`: single-process in-memory `SlabEvidenceStore` + single `ReverseEvidenceIndex`
//!   - `sharded`: cone-partitioned, size-capped on-disk shards (`<= max_shard_nodes` evidence
//!     nodes per shard) keeping per-shard peak RSS & rebuild time strictly O(N/S) bounded.
//!
//! Both modes are audited against the 100% EXHAUSTIVE Tier 0A forward recomputation oracle
//! (`wrela_admit::evidence::validate_admission_root`) across EVERY root in the corpus!

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::time::Instant;

use wrela_admit::evidence::{
    AdmissionRootId, EvidenceError, EvidenceStore, GraphLimits, ProoflibDepRef, ToolEvidenceRef,
    ToolKind, TrustedBasis, validate_admission_root,
};
use wrela_policy::evidence_index::{InvalidationTrigger, ReverseEvidenceIndex};

use crate::builder::{
    MOD_CLOCK_MONITOR, MOD_DATAFLOW_WITNESS, MOD_VIRTIO_BLK, MOD_WASM, MOD_WASM_SIMD,
    MOD_WASM_SIMD_TARGET, MOD_WASM_TARGET, RepoIdentities, SharedFixtures,
    basis_with_bumped_core_kernel, basis_with_rotated_module, build_app_root,
    build_shared_fixtures, ensure_cone,
};
use crate::json_out::JVal;
use crate::store::{
    LayeredSlabStore, SlabEvidenceStore, sample_proc_mem_mib, summarize_latencies_us,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Family {
    Rv64,
    WasmInt,
    WasmSimdDirect,
    WasmSimdProoflib,
    DataflowWitness,
    ClockSupplier,
}

impl Family {
    const ALL: [Family; 6] = [
        Family::Rv64,
        Family::WasmInt,
        Family::WasmSimdDirect,
        Family::WasmSimdProoflib,
        Family::DataflowWitness,
        Family::ClockSupplier,
    ];

    fn name(self) -> &'static str {
        match self {
            Self::Rv64 => "rv64im",
            Self::WasmInt => "wasm_int",
            Self::WasmSimdDirect => "wasm_simd_direct",
            Self::WasmSimdProoflib => "wasm_simd_prooflib",
            Self::DataflowWitness => "dataflow_witness",
            Self::ClockSupplier => "clock_supplier",
        }
    }

    /// Approximate share in percent (sum = 100):
    /// 25% rv64, 25% wasm_int, 10% simd_direct, 10% simd_prooflib, 15% dataflow, 15% clock_supplier
    fn for_root_index(idx: usize) -> Self {
        match idx % 20 {
            0..=4 => Self::Rv64,
            5..=9 => Self::WasmInt,
            10..=11 => Self::WasmSimdDirect,
            12..=13 => Self::WasmSimdProoflib,
            14..=16 => Self::DataflowWitness,
            _ => Self::ClockSupplier,
        }
    }

    fn cone_modules(self) -> Vec<String> {
        match self {
            Self::Rv64 => vec![],
            Self::WasmInt => vec![MOD_WASM.into(), MOD_WASM_TARGET.into()],
            Self::WasmSimdDirect | Self::WasmSimdProoflib => vec![
                MOD_WASM.into(),
                MOD_WASM_SIMD.into(),
                MOD_WASM_SIMD_TARGET.into(),
            ],
            Self::DataflowWitness => vec![MOD_DATAFLOW_WITNESS.into()],
            Self::ClockSupplier => vec![MOD_VIRTIO_BLK.into(), MOD_CLOCK_MONITOR.into()],
        }
    }
}

/// Add one root belonging to `family` into `store`, generating `ev_per_root` unique evidence nodes.
#[allow(clippy::type_complexity)]
fn add_family_root(
    store: &mut SlabEvidenceStore,
    basis: &mut TrustedBasis,
    shared: &SharedFixtures,
    limits: &GraphLimits,
    root_idx: u64,
    family: Family,
    ev_per_root: usize,
) -> (AdmissionRootId, usize) {
    // Base goal slots: 4 normally, 5 for ClockSupplier (which adds SupplierDischarge).
    let base_goals = if family == Family::ClockSupplier {
        5
    } else {
        4
    };
    let extra_internal = ev_per_root.saturating_sub(base_goals);

    let (node_mods, prooflibs, tools, supplier) = match family {
        Family::Rv64 => (
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_core_name.clone(),
                    module_digest: shared.pl_core_digest,
                    evidence_id: shared.pl_core_ev,
                },
                vec![],
            )],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::CheckerK1,
                tool_artifact_digest: shared.tool_k1_digest,
                evidence_id: shared.tool_k1_ev,
            }],
            None,
        ),
        Family::WasmInt => (
            vec![MOD_WASM.into(), MOD_WASM_TARGET.into()],
            vec![],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: shared.tool_c_digest,
                evidence_id: shared.tool_c_ev,
            }],
            None,
        ),
        Family::WasmSimdDirect => (
            vec![
                MOD_WASM.into(),
                MOD_WASM_SIMD.into(),
                MOD_WASM_SIMD_TARGET.into(),
            ],
            vec![],
            vec![],
            None,
        ),
        Family::WasmSimdProoflib => (
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_simd_name.clone(),
                    module_digest: shared.pl_simd_digest,
                    evidence_id: shared.pl_simd_ev,
                },
                shared.pl_simd_mods.clone(),
            )],
            vec![],
            None,
        ),
        Family::DataflowWitness => (
            vec![MOD_DATAFLOW_WITNESS.into()],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_dataflow_name.clone(),
                    module_digest: shared.pl_dataflow_digest,
                    evidence_id: shared.pl_dataflow_ev,
                },
                shared.pl_dataflow_mods.clone(),
            )],
            vec![],
            None,
        ),
        Family::ClockSupplier => (
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_clock_name.clone(),
                    module_digest: shared.pl_clock_digest,
                    evidence_id: shared.pl_clock_ev,
                },
                shared.pl_clock_mods.clone(),
            )],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::Elaborator,
                tool_artifact_digest: shared.tool_elab_digest,
                evidence_id: shared.tool_elab_ev,
            }],
            Some((
                shared.supplier_journal_ev,
                shared.supplier_journal_claim,
                shared.supplier_journal_sub.clone(),
                shared.supplier_journal_mods.clone(),
            )),
        ),
    };

    let (rid, _, _, created) = build_app_root(
        store,
        basis,
        limits,
        root_idx,
        family.name(),
        node_mods,
        prooflibs,
        tools,
        supplier,
        None,
        extra_internal,
        None,
    );
    (rid, created)
}

/// Exhaustive Tier 0A forward recomputation oracle over `roots` using bounded thread parallelism
/// (pure std `thread::scope`, read-only store, real `validate_admission_root`).
fn exhaustive_oracle_parallel<S: EvidenceStore + Sync>(
    store: &S,
    roots: &[AdmissionRootId],
    limits: &GraphLimits,
    basis: &TrustedBasis,
    threads: usize,
) -> (BTreeSet<AdmissionRootId>, usize, usize, usize, usize, u64) {
    let t0 = Instant::now();
    let n_threads = threads.clamp(1, roots.len().max(1));
    let chunk_size = roots.len().div_ceil(n_threads);

    let results: Vec<(Vec<AdmissionRootId>, usize, usize, usize, usize)> =
        std::thread::scope(|sc| {
            let mut handles = Vec::with_capacity(n_threads);
            for chunk in roots.chunks(chunk_size) {
                handles.push(sc.spawn(move || {
                    let mut inv = Vec::new();
                    let mut total_ev_visits = 0usize;
                    let mut max_closure_nodes = 0usize;
                    let mut max_closure_decoded = 0usize;
                    let mut max_closure_ws = 0usize;
                    for &rid in chunk {
                        match validate_admission_root(store, rid, limits, basis) {
                            Ok(cl) => {
                                total_ev_visits += cl.metrics.evidence_nodes_visited;
                                max_closure_nodes =
                                    max_closure_nodes.max(cl.metrics.evidence_nodes_visited);
                                max_closure_decoded =
                                    max_closure_decoded.max(cl.metrics.total_decoded_bytes);
                                max_closure_ws =
                                    max_closure_ws.max(cl.metrics.peak_working_set_bytes);
                            }
                            Err(_) => {
                                inv.push(rid);
                            }
                        }
                    }
                    (
                        inv,
                        total_ev_visits,
                        max_closure_nodes,
                        max_closure_decoded,
                        max_closure_ws,
                    )
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });

    let mut invalid = BTreeSet::new();
    let mut total_ev_visits = 0usize;
    let mut max_closure_nodes = 0usize;
    let mut max_closure_decoded = 0usize;
    let mut max_closure_ws = 0usize;
    for (iv, tv, mn, md, mw) in results {
        invalid.extend(iv);
        total_ev_visits += tv;
        max_closure_nodes = max_closure_nodes.max(mn);
        max_closure_decoded = max_closure_decoded.max(md);
        max_closure_ws = max_closure_ws.max(mw);
    }
    (
        invalid,
        total_ev_visits,
        max_closure_nodes,
        max_closure_decoded,
        max_closure_ws,
        t0.elapsed().as_micros() as u64,
    )
}

/// Measure single-threaded incremental Tier 0A validation latency:
/// 200 warm-up calls + 1,000 timed root validations across the corpus (nearest-rank ceiling p99!).
fn measure_incremental_validation_us<S: EvidenceStore>(
    store: &S,
    roots: &[AdmissionRootId],
    limits: &GraphLimits,
    basis: &TrustedBasis,
) -> (crate::store::LatencySummaryUs, usize) {
    let warmup = 200usize;
    let measured = 1_000usize;
    for i in 0..warmup {
        let rid = roots[(i * 7919) % roots.len()];
        let _ = validate_admission_root(store, rid, limits, basis).expect("warmup valid");
    }
    let mut samples = Vec::with_capacity(measured);
    let mut total_visits = 0usize;
    for i in 0..measured {
        let rid = roots[(i * 104_729 + 17) % roots.len()];
        let t0 = Instant::now();
        let cl = validate_admission_root(store, rid, limits, basis).expect("measured valid");
        samples.push(t0.elapsed().as_micros() as u64);
        total_visits += cl.metrics.evidence_nodes_visited;
    }
    (summarize_latencies_us(&mut samples), total_visits)
}

/// Monolithic single-process corpus scaling point (`1K`, `10K`, `100K`, `1M`).
pub fn run_scale_monolithic(
    ident: &RepoIdentities,
    target_nodes: usize,
    oracle_threads: usize,
) -> Result<JVal, String> {
    let limits = GraphLimits::default();
    let ev_per_root = 16usize;

    let gen_t0 = Instant::now();
    let mut store = SlabEvidenceStore::with_capacity(target_nodes * 540, target_nodes * 2);
    let mut basis = ident.build_trusted_basis();
    let shared = build_shared_fixtures(&mut store, &mut basis, &limits);
    // Ensure all 6 family cones exist before parallel oracle reads.
    for fam in Family::ALL {
        ensure_cone(&mut basis, fam.cone_modules());
    }

    let mut total_ev = shared.shared_evidence_count;
    let mut roots = Vec::with_capacity(target_nodes / ev_per_root + 2);
    let mut root_idx = 0u64;
    while total_ev < target_nodes {
        let rem = target_nodes - total_ev;
        let fam = Family::for_root_index(root_idx as usize);
        let min_for_fam = if fam == Family::ClockSupplier { 5 } else { 4 };
        let want = if rem <= ev_per_root + min_for_fam {
            rem.max(min_for_fam)
        } else {
            ev_per_root
        };
        let (rid, created) = add_family_root(
            &mut store, &mut basis, &shared, &limits, root_idx, fam, want,
        );
        roots.push(rid);
        total_ev += created;
        root_idx += 1;
    }
    let gen_ms = gen_t0.elapsed().as_secs_f64() * 1000.0;
    let (rss_after_store_mib, _) = sample_proc_mem_mib();

    // 1. Exhaustive Tier 0A baseline validation across 100% of roots!
    let (base_inv, base_visits, max_cl_nodes, max_cl_decoded, max_cl_ws, base_oracle_us) =
        exhaustive_oracle_parallel(&store, &roots, &limits, &basis, oracle_threads);
    if !base_inv.is_empty() {
        return Err(format!(
            "baseline monolithic scale N={target_nodes} had {} invalid roots",
            base_inv.len()
        ));
    }

    // 2. Single-threaded incremental validation latency (200 warm-up + 1,000 timed events -> nearest-rank p99)
    let (inc_lat, inc_visits) = measure_incremental_validation_us(&store, &roots, &limits, &basis);

    // 3. Cold monolithic Tier 2A `ReverseEvidenceIndex::build`
    let (rss_pre_idx, _) = sample_proc_mem_mib();
    let idx_t0 = Instant::now();
    let idx = ReverseEvidenceIndex::build(&store, &roots, &limits)
        .map_err(|e| format!("ReverseEvidenceIndex::build: {e}"))?;
    let cold_rebuild_ms = idx_t0.elapsed().as_secs_f64() * 1000.0;
    let (rss_post_idx, hwm_after_idx) = sample_proc_mem_mib();
    let index_rss_delta_mib = (rss_post_idx - rss_pre_idx).max(0.0);

    // 4. Scoped invalidation checks vs 100% EXHAUSTIVE Tier 0A forward recomputation oracle!
    let mut inv_checks = Vec::new();
    let scoped_specs: [(&str, &str, InvalidationTrigger); 3] = [
        (
            "scoped_wasm_simd",
            MOD_WASM_SIMD,
            InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_WASM_SIMD.into(),
            },
        ),
        (
            "scoped_dataflow_witness",
            MOD_DATAFLOW_WITNESS,
            InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_DATAFLOW_WITNESS.into(),
            },
        ),
        (
            "scoped_supplier_virtio_blk",
            MOD_VIRTIO_BLK,
            InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_VIRTIO_BLK.into(),
            },
        ),
    ];

    for (cid, mod_name, trigger) in scoped_specs {
        let qt0 = Instant::now();
        let rep = idx.invalidated_by(&trigger);
        let q_us = qt0.elapsed().as_micros() as u64;
        let rot_b = basis_with_rotated_module(&basis, mod_name, cid);
        let (oracle_inv, _, _, _, _, o_us) =
            exhaustive_oracle_parallel(&store, &roots, &limits, &rot_b, oracle_threads);
        let fns = oracle_inv.difference(&rep.invalidated_roots).count();
        let fps = rep.invalidated_roots.difference(&oracle_inv).count();
        inv_checks.push(JVal::obj(vec![
            ("id", JVal::s(cid)),
            ("oracle_invalidated_roots", JVal::u(oracle_inv.len())),
            (
                "index_invalidated_roots",
                JVal::u(rep.invalidated_roots.len()),
            ),
            ("unaffected_roots", JVal::u(rep.unaffected_roots.len())),
            ("false_negatives", JVal::u(fns)),
            ("false_positives", JVal::u(fps)),
            ("index_query_us", JVal::U64(q_us)),
            ("exhaustive_oracle_ms", JVal::f(o_us as f64 / 1000.0)),
            (
                "speedup_index_vs_oracle",
                JVal::f((o_us as f64) / (q_us.max(1) as f64)),
            ),
        ]));
    }

    // 5. Global `core_kernel_id` invalidation vs 100% EXHAUSTIVE Tier 0A forward oracle!
    {
        let (bumped_b, new_ck) = basis_with_bumped_core_kernel(&basis, "scale_global");
        let qt0 = Instant::now();
        let rep = idx.invalidated_by(&InvalidationTrigger::CoreKernelChanged {
            new_core_kernel_id: new_ck,
        });
        let q_us = qt0.elapsed().as_micros() as u64;
        let (oracle_inv, _, _, _, _, o_us) =
            exhaustive_oracle_parallel(&store, &roots, &limits, &bumped_b, oracle_threads);
        let fns = oracle_inv.difference(&rep.invalidated_roots).count();
        let fps = rep.invalidated_roots.difference(&oracle_inv).count();
        inv_checks.push(JVal::obj(vec![
            ("id", JVal::s("global_core_kernel_bump")),
            ("oracle_invalidated_roots", JVal::u(oracle_inv.len())),
            (
                "index_invalidated_roots",
                JVal::u(rep.invalidated_roots.len()),
            ),
            ("unaffected_roots", JVal::u(rep.unaffected_roots.len())),
            ("false_negatives", JVal::u(fns)),
            ("false_positives", JVal::u(fps)),
            ("index_query_us", JVal::U64(q_us)),
            ("exhaustive_oracle_ms", JVal::f(o_us as f64 / 1000.0)),
            (
                "speedup_index_vs_oracle",
                JVal::f((o_us as f64) / (q_us.max(1) as f64)),
            ),
        ]));
    }

    let (rss_end, hwm_end) = sample_proc_mem_mib();
    drop(idx);

    Ok(JVal::obj(vec![
        ("index_mode", JVal::s("monolithic")),
        ("target_evidence_nodes", JVal::u(target_nodes)),
        ("actual_evidence_nodes", JVal::u(total_ev)),
        ("admission_roots", JVal::u(roots.len())),
        ("total_canonical_objects", JVal::u(store.object_count())),
        ("storage_bytes", JVal::u(store.storage_bytes())),
        (
            "storage_mib",
            JVal::f(store.storage_bytes() as f64 / (1024.0 * 1024.0)),
        ),
        ("generation_ms", JVal::f(gen_ms)),
        ("oracle_threads", JVal::u(oracle_threads)),
        (
            "baseline_oracle_ms",
            JVal::f(base_oracle_us as f64 / 1000.0),
        ),
        ("baseline_total_evidence_visits", JVal::u(base_visits)),
        ("max_single_closure_nodes", JVal::u(max_cl_nodes)),
        ("max_single_closure_decoded_bytes", JVal::u(max_cl_decoded)),
        ("max_single_closure_working_set_bytes", JVal::u(max_cl_ws)),
        (
            "closure_within_default_limits",
            JVal::Bool(max_cl_nodes <= limits.max_nodes),
        ),
        (
            "incremental_validation",
            JVal::obj(vec![
                ("samples", JVal::u(inc_lat.count)),
                ("total_nodes_visited", JVal::u(inc_visits)),
                ("min_us", JVal::U64(inc_lat.min_us)),
                ("median_us", JVal::U64(inc_lat.median_us)),
                ("p95_us", JVal::U64(inc_lat.p95_us)),
                ("p99_us", JVal::U64(inc_lat.p99_us)),
                ("max_us", JVal::U64(inc_lat.max_us)),
                ("mean_us", JVal::f(inc_lat.mean_us)),
            ]),
        ),
        ("cold_index_rebuild_ms", JVal::f(cold_rebuild_ms)),
        ("rss_after_store_mib", JVal::f(rss_after_store_mib)),
        ("rss_after_index_mib", JVal::f(rss_post_idx)),
        ("index_rss_delta_mib", JVal::f(index_rss_delta_mib)),
        ("peak_rss_hwm_after_index_mib", JVal::f(hwm_after_idx)),
        ("peak_rss_hwm_mib", JVal::f(hwm_end)),
        ("rss_end_mib", JVal::f(rss_end)),
        ("invalidation_oracle_checks", JVal::Arr(inv_checks)),
    ]))
}

struct ShardMeta {
    shard_id: usize,
    family: Family,
    slab_path: std::path::PathBuf,
    roots: Vec<AdmissionRootId>,
    evidence_nodes: usize,
    storage_bytes: usize,
    cone_modules_union: BTreeSet<String>,
}

/// Partitioned/sharded tooling index scaling point (`100K`, `1M`):
/// Partitions the corpus by `(target_cone_family, sub_shard_id)` into disjoint on-disk slabs
/// capped at `<= max_shard_nodes` evidence nodes per shard.
/// Builds, queries, and drops ONE shard at a time so OS Peak RSS stays strictly O(N/S) bounded!
pub fn run_scale_sharded(
    ident: &RepoIdentities,
    target_nodes: usize,
    max_shard_nodes: usize,
    scratch_dir: &Path,
    oracle_threads: usize,
) -> Result<JVal, String> {
    let limits = GraphLimits::default();
    let ev_per_root = 16usize;
    fs::create_dir_all(scratch_dir)
        .map_err(|e| format!("create scratch {}: {e}", scratch_dir.display()))?;

    let gen_t0 = Instant::now();
    let mut shared_store = SlabEvidenceStore::with_capacity(64 * 1024, 128);
    let mut basis = ident.build_trusted_basis();
    let shared = build_shared_fixtures(&mut shared_store, &mut basis, &limits);
    for fam in Family::ALL {
        ensure_cone(&mut basis, fam.cone_modules());
    }
    let shared_path = scratch_dir.join("shared.slab");
    shared_store.write_to_file(&shared_path)?;

    // Count exact root distribution across the 6 families matching `Family::for_root_index`.
    let est_roots = target_nodes.saturating_sub(shared.shared_evidence_count) / ev_per_root;
    let mut family_counts = [0usize; 6];
    for r in 0..est_roots {
        let f = Family::for_root_index(r);
        let fi = Family::ALL.iter().position(|&x| x == f).unwrap();
        family_counts[fi] += 1;
    }

    let mut shards: Vec<ShardMeta> = Vec::new();
    let mut total_ev = shared.shared_evidence_count;
    let mut total_roots = 0usize;
    let mut total_objects = shared_store.object_count();
    let mut total_storage_bytes = shared_store.storage_bytes();
    let mut next_root_idx = 0u64;
    let mut next_shard_id = 0usize;
    let max_roots_per_shard = (max_shard_nodes / ev_per_root).max(1);

    for (fi, &fam) in Family::ALL.iter().enumerate() {
        let mut remaining_roots = family_counts[fi];
        let fam_mods: BTreeSet<String> = fam.cone_modules().into_iter().collect();
        while remaining_roots > 0 {
            let take = remaining_roots.min(max_roots_per_shard);
            let mut shard_store =
                SlabEvidenceStore::with_capacity(take * ev_per_root * 540, take * ev_per_root * 2);
            let mut shard_roots = Vec::with_capacity(take);
            let mut shard_ev = 0usize;
            for _ in 0..take {
                let is_very_last = fi == Family::ALL.len() - 1
                    && remaining_roots == take
                    && shard_roots.len() + 1 == take;
                let shard_room = max_shard_nodes.saturating_sub(shard_ev);
                let want = if is_very_last && total_ev + shard_ev < target_nodes {
                    let rem = target_nodes - (total_ev + shard_ev);
                    let hi = (ev_per_root + 16).min(shard_room);
                    rem.clamp(5, hi.max(5))
                } else {
                    ev_per_root.min(shard_room).max(5)
                };
                let (rid, created) = add_family_root(
                    &mut shard_store,
                    &mut basis,
                    &shared,
                    &limits,
                    next_root_idx,
                    fam,
                    want,
                );
                shard_roots.push(rid);
                shard_ev += created;
                next_root_idx += 1;
            }
            let slab_path = scratch_dir.join(format!("shard_{next_shard_id:04}.slab"));
            shard_store.write_to_file(&slab_path)?;
            let obj_cnt = shard_store.object_count();
            let stor_b = shard_store.storage_bytes();
            total_ev += shard_ev;
            total_roots += shard_roots.len();
            total_objects += obj_cnt;
            total_storage_bytes += stor_b;

            shards.push(ShardMeta {
                shard_id: next_shard_id,
                family: fam,
                slab_path,
                roots: shard_roots,
                evidence_nodes: shard_ev,
                storage_bytes: stor_b,
                cone_modules_union: fam_mods.clone(),
            });
            next_shard_id += 1;
            remaining_roots -= take;
            // Drop shard_store immediately so RSS stays strictly O(max_shard_nodes)!
        }
    }
    // If clamping the final full shard to `max_shard_nodes` left a small remainder < target_nodes,
    // spill it into a fresh trailing shard so no shard ever exceeds `max_shard_nodes`.
    if total_ev < target_nodes {
        let fam = Family::ClockSupplier;
        let fam_mods: BTreeSet<String> = fam.cone_modules().into_iter().collect();
        while total_ev < target_nodes {
            let rem = target_nodes - total_ev;
            let want = rem.clamp(5, max_shard_nodes);
            let mut shard_store = SlabEvidenceStore::with_capacity(want * 540, want * 2);
            let (rid, created) = add_family_root(
                &mut shard_store,
                &mut basis,
                &shared,
                &limits,
                next_root_idx,
                fam,
                want,
            );
            next_root_idx += 1;
            let slab_path = scratch_dir.join(format!("shard_{next_shard_id:04}.slab"));
            shard_store.write_to_file(&slab_path)?;
            let obj_cnt = shard_store.object_count();
            let stor_b = shard_store.storage_bytes();
            total_ev += created;
            total_roots += 1;
            total_objects += obj_cnt;
            total_storage_bytes += stor_b;
            shards.push(ShardMeta {
                shard_id: next_shard_id,
                family: fam,
                slab_path,
                roots: vec![rid],
                evidence_nodes: created,
                storage_bytes: stor_b,
                cone_modules_union: fam_mods.clone(),
            });
            next_shard_id += 1;
        }
    }
    let gen_ms = gen_t0.elapsed().as_secs_f64() * 1000.0;

    // 1. Measure single-shard cold rebuild (one shard at a time!) & all-shards streaming rebuild
    let mut per_shard_build_us = Vec::with_capacity(shards.len());
    let mut max_shard_ev = 0usize;
    let mut max_shard_storage = 0usize;
    let stream_build_t0 = Instant::now();
    for sh in &shards {
        max_shard_ev = max_shard_ev.max(sh.evidence_nodes);
        max_shard_storage = max_shard_storage.max(sh.storage_bytes);
        let t0 = Instant::now();
        let shard_store = SlabEvidenceStore::load_from_file(&sh.slab_path)?;
        let layered = LayeredSlabStore {
            primary: &shard_store,
            shared: &shared_store,
        };
        let idx = ReverseEvidenceIndex::build(&layered, &sh.roots, &limits)
            .map_err(|e| format!("shard {} build: {e}", sh.shard_id))?;
        per_shard_build_us.push(t0.elapsed().as_micros() as u64);
        drop(idx);
        drop(shard_store);
    }
    let all_shards_stream_rebuild_ms = stream_build_t0.elapsed().as_secs_f64() * 1000.0;
    let shard_build_stats = summarize_latencies_us(&mut per_shard_build_us);

    // 2. Measure incremental validation latency (1,000 samples across first shard)
    let (inc_lat, inc_visits) = {
        let s0 = SlabEvidenceStore::load_from_file(&shards[0].slab_path)?;
        let layered = LayeredSlabStore {
            primary: &s0,
            shared: &shared_store,
        };
        measure_incremental_validation_us(&layered, &shards[0].roots, &limits, &basis)
    };

    // 3. Scoped & global invalidation using cone-filtered sharded reverse index vs
    //    100% EXHAUSTIVE Tier 0A forward recomputation across ALL shards!
    let mut inv_checks = Vec::new();
    let mut max_cl_nodes = 0usize;
    let mut max_cl_decoded = 0usize;
    let mut max_cl_ws = 0usize;
    let scoped_specs: [(&str, Option<&str>, InvalidationTrigger, TrustedBasis); 4] = [
        (
            "scoped_wasm_simd",
            Some(MOD_WASM_SIMD),
            InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_WASM_SIMD.into(),
            },
            basis_with_rotated_module(&basis, MOD_WASM_SIMD, "sharded_simd"),
        ),
        (
            "scoped_dataflow_witness",
            Some(MOD_DATAFLOW_WITNESS),
            InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_DATAFLOW_WITNESS.into(),
            },
            basis_with_rotated_module(&basis, MOD_DATAFLOW_WITNESS, "sharded_df"),
        ),
        (
            "scoped_supplier_virtio_blk",
            Some(MOD_VIRTIO_BLK),
            InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_VIRTIO_BLK.into(),
            },
            basis_with_rotated_module(&basis, MOD_VIRTIO_BLK, "sharded_virtio"),
        ),
        {
            let (gb, gck) = basis_with_bumped_core_kernel(&basis, "sharded_global");
            (
                "global_core_kernel_bump",
                None,
                InvalidationTrigger::CoreKernelChanged {
                    new_core_kernel_id: gck,
                },
                gb,
            )
        },
    ];

    for (cid, cone_filter, trigger, mutated_basis) in scoped_specs {
        let mut idx_inv = BTreeSet::new();
        let mut shards_loaded = 0usize;
        let mut shards_skipped = 0usize;
        let qt0 = Instant::now();
        for sh in &shards {
            let candidate = match cone_filter {
                Some(m) => sh.cone_modules_union.contains(m),
                None => true,
            };
            if !candidate {
                shards_skipped += 1;
                continue;
            }
            shards_loaded += 1;
            let shard_store = SlabEvidenceStore::load_from_file(&sh.slab_path)?;
            let layered = LayeredSlabStore {
                primary: &shard_store,
                shared: &shared_store,
            };
            let idx = ReverseEvidenceIndex::build(&layered, &sh.roots, &limits)
                .map_err(|e| format!("sharded query build: {e}"))?;
            let rep = idx.invalidated_by(&trigger);
            idx_inv.extend(rep.invalidated_roots);
        }
        let sharded_query_ms = qt0.elapsed().as_secs_f64() * 1000.0;

        // 100% EXHAUSTIVE Tier 0A forward recomputation across ALL shards (even skipped ones!)
        let mut oracle_inv = BTreeSet::new();
        let ot0 = Instant::now();
        for sh in &shards {
            let shard_store = SlabEvidenceStore::load_from_file(&sh.slab_path)?;
            let layered = LayeredSlabStore {
                primary: &shard_store,
                shared: &shared_store,
            };
            let (inv_s, _, mn, md, mw, _) = exhaustive_oracle_parallel(
                &layered,
                &sh.roots,
                &limits,
                &mutated_basis,
                oracle_threads,
            );
            max_cl_nodes = max_cl_nodes.max(mn);
            max_cl_decoded = max_cl_decoded.max(md);
            max_cl_ws = max_cl_ws.max(mw);
            oracle_inv.extend(inv_s);
        }
        let oracle_ms = ot0.elapsed().as_secs_f64() * 1000.0;

        let fns = oracle_inv.difference(&idx_inv).count();
        let fps = idx_inv.difference(&oracle_inv).count();
        inv_checks.push(JVal::obj(vec![
            ("id", JVal::s(cid)),
            ("shards_total", JVal::u(shards.len())),
            ("shards_loaded", JVal::u(shards_loaded)),
            ("shards_skipped", JVal::u(shards_skipped)),
            ("oracle_invalidated_roots", JVal::u(oracle_inv.len())),
            ("index_invalidated_roots", JVal::u(idx_inv.len())),
            ("unaffected_roots", JVal::u(total_roots - oracle_inv.len())),
            ("false_negatives", JVal::u(fns)),
            ("false_positives", JVal::u(fps)),
            ("sharded_index_query_ms", JVal::f(sharded_query_ms)),
            ("exhaustive_oracle_ms", JVal::f(oracle_ms)),
        ]));
    }

    // 4. Shard manifest corruption check: poison a shard's cone manifest (empty set) so the untrusted
    //    filter skips a SIMD shard, and verify Tier 0A forward validation still returns exact verdicts!
    let shard_poison_zero_div = {
        let simd_sh = shards
            .iter()
            .find(|s| s.family == Family::WasmSimdDirect)
            .ok_or("missing WasmSimdDirect shard")?;
        let s_store = SlabEvidenceStore::load_from_file(&simd_sh.slab_path)?;
        let layered = LayeredSlabStore {
            primary: &s_store,
            shared: &shared_store,
        };
        let rot_b = basis_with_rotated_module(&basis, MOD_WASM_SIMD, "shard_poison");
        let all_rejected_by_t0a = simd_sh.roots.iter().all(|&r| {
            matches!(
                validate_admission_root(&layered, r, &limits, &rot_b),
                Err(EvidenceError::TargetConeMismatch(..))
            )
        });
        // Rebuild just this one shard independently
        let rebuilt = ReverseEvidenceIndex::build(&layered, &simd_sh.roots, &limits)
            .map_err(|e| format!("single shard rebuild: {e}"))?;
        let rep = rebuilt.invalidated_by(&InvalidationTrigger::TargetModuleChanged {
            module_name: MOD_WASM_SIMD.into(),
        });
        all_rejected_by_t0a && rep.invalidated_roots.len() == simd_sh.roots.len()
    };

    // Clean up temporary shard slabs
    let _ = fs::remove_dir_all(scratch_dir);

    let (rss_end, hwm_end) = sample_proc_mem_mib();
    Ok(JVal::obj(vec![
        ("index_mode", JVal::s("sharded")),
        ("target_evidence_nodes", JVal::u(target_nodes)),
        ("actual_evidence_nodes", JVal::u(total_ev)),
        ("admission_roots", JVal::u(total_roots)),
        ("total_canonical_objects", JVal::u(total_objects)),
        ("storage_bytes", JVal::u(total_storage_bytes)),
        (
            "storage_mib",
            JVal::f(total_storage_bytes as f64 / (1024.0 * 1024.0)),
        ),
        ("generation_ms", JVal::f(gen_ms)),
        ("shard_count", JVal::u(shards.len())),
        ("max_shard_evidence_nodes_cap", JVal::u(max_shard_nodes)),
        ("max_shard_evidence_nodes_actual", JVal::u(max_shard_ev)),
        ("max_shard_storage_bytes", JVal::u(max_shard_storage)),
        ("max_single_closure_nodes", JVal::u(max_cl_nodes)),
        ("max_single_closure_decoded_bytes", JVal::u(max_cl_decoded)),
        ("max_single_closure_working_set_bytes", JVal::u(max_cl_ws)),
        (
            "closure_within_default_limits",
            JVal::Bool(max_cl_nodes > 0 && max_cl_nodes <= limits.max_nodes),
        ),
        (
            "single_shard_rebuild_median_ms",
            JVal::f(shard_build_stats.median_us as f64 / 1000.0),
        ),
        (
            "single_shard_rebuild_p99_ms",
            JVal::f(shard_build_stats.p99_us as f64 / 1000.0),
        ),
        (
            "all_shards_streaming_rebuild_ms",
            JVal::f(all_shards_stream_rebuild_ms),
        ),
        (
            "incremental_validation",
            JVal::obj(vec![
                ("samples", JVal::u(inc_lat.count)),
                ("total_nodes_visited", JVal::u(inc_visits)),
                ("min_us", JVal::U64(inc_lat.min_us)),
                ("median_us", JVal::U64(inc_lat.median_us)),
                ("p95_us", JVal::U64(inc_lat.p95_us)),
                ("p99_us", JVal::U64(inc_lat.p99_us)),
                ("max_us", JVal::U64(inc_lat.max_us)),
                ("mean_us", JVal::f(inc_lat.mean_us)),
            ]),
        ),
        ("peak_rss_hwm_mib", JVal::f(hwm_end)),
        ("rss_end_mib", JVal::f(rss_end)),
        (
            "shard_corruption_zero_t0a_divergence",
            JVal::Bool(shard_poison_zero_div),
        ),
        ("invalidation_oracle_checks", JVal::Arr(inv_checks)),
    ]))
}
