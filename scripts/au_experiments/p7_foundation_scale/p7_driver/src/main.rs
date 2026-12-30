#![forbid(unsafe_code)]

//! Tier 2B standalone graph-stress, corpus-scaling, and invalidation-oracle driver for `AU-P7`
//! ("EXP-7: can the foundation scale without spreading trust?").
//!
//! Links the REAL compiled Tier 0A `wrela_admit::evidence::{records, codec, validator}` and
//! Tier 2A `wrela_policy::evidence_index` crates (ZERO mocks).

mod builder;
mod experiments;
mod json_out;
mod scale;
mod store;
mod topologies;

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use wrela_admit::evidence::{GraphLimits, HARD_LIMITS};

use crate::builder::RepoIdentities;
use crate::json_out::JVal;

fn main() -> ExitCode {
    match run() {
        Ok(json) => {
            println!("{}", json.to_json_string());
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("wrela-au-p7-driver error: {msg}");
            ExitCode::from(1)
        }
    }
}

fn run() -> Result<JVal, String> {
    let args: Vec<String> = env::args().collect();
    let mut repo_root = PathBuf::from(".");
    let mut mode = String::new();
    let mut nodes: usize = 1_000;
    let mut index_mode = String::from("monolithic");
    let mut max_shard_nodes: usize = 16_384;
    let mut oracle_threads: usize = 4;
    let mut scratch_dir: Option<PathBuf> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--repo-root" => {
                i += 1;
                repo_root = PathBuf::from(args.get(i).ok_or("--repo-root requires path")?);
            }
            "--mode" => {
                i += 1;
                mode = args.get(i).ok_or("--mode requires value")?.clone();
            }
            "--nodes" => {
                i += 1;
                nodes = args
                    .get(i)
                    .ok_or("--nodes requires integer")?
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --nodes: {e}"))?;
            }
            "--index-mode" => {
                i += 1;
                index_mode = args.get(i).ok_or("--index-mode requires value")?.clone();
            }
            "--max-shard-nodes" => {
                i += 1;
                max_shard_nodes = args
                    .get(i)
                    .ok_or("--max-shard-nodes requires integer")?
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --max-shard-nodes: {e}"))?;
            }
            "--oracle-threads" => {
                i += 1;
                oracle_threads = args
                    .get(i)
                    .ok_or("--oracle-threads requires integer")?
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --oracle-threads: {e}"))?;
            }
            "--scratch-dir" => {
                i += 1;
                scratch_dir = Some(PathBuf::from(
                    args.get(i).ok_or("--scratch-dir requires path")?,
                ));
            }
            other => {
                return Err(format!("unknown argument '{other}'"));
            }
        }
        i += 1;
    }

    if mode.is_empty() {
        return Err(
            "specify --mode <identities|topologies|experiments|dataflow|scale|selftest>".into(),
        );
    }

    let ident = RepoIdentities::compute_live(&repo_root)?;
    let def_lim = GraphLimits::default();

    match mode.as_str() {
        "identities" => Ok(JVal::obj(vec![
            ("core_kernel_id", JVal::s(ident.core_kernel_id.to_hex())),
            (
                "core_kernel_file_count",
                JVal::u(ident.core_kernel_file_count),
            ),
            ("runtime_id", JVal::s(ident.runtime_id.to_hex())),
            ("runtime_file_count", JVal::u(ident.runtime_file_count)),
            (
                "default_limits",
                JVal::obj(vec![
                    ("max_record_bytes", JVal::u(def_lim.max_record_bytes)),
                    ("max_nodes", JVal::u(def_lim.max_nodes)),
                    ("max_fanout", JVal::u(def_lim.max_fanout)),
                    ("max_depth", JVal::u(def_lim.max_depth)),
                    (
                        "max_total_decoded_bytes",
                        JVal::u(def_lim.max_total_decoded_bytes),
                    ),
                ]),
            ),
            (
                "hard_limits",
                JVal::obj(vec![
                    ("max_record_bytes", JVal::u(HARD_LIMITS.max_record_bytes)),
                    ("max_nodes", JVal::u(HARD_LIMITS.max_nodes)),
                    ("max_fanout", JVal::u(HARD_LIMITS.max_fanout)),
                    ("max_depth", JVal::u(HARD_LIMITS.max_depth)),
                    (
                        "max_total_decoded_bytes",
                        JVal::u(HARD_LIMITS.max_total_decoded_bytes),
                    ),
                ]),
            ),
        ])),
        "topologies" => Ok(topologies::run_all_topologies(&ident)),
        "experiments" => Ok(experiments::run_mandatory_experiments(&ident)),
        "dataflow" => experiments::run_dataflow_witness_exercise(&repo_root, &ident),
        "scale" => match index_mode.as_str() {
            "monolithic" => scale::run_scale_monolithic(&ident, nodes, oracle_threads),
            "sharded" => {
                let sdir = scratch_dir.unwrap_or_else(|| {
                    env::temp_dir().join(format!(
                        "wrela_p7_shards_{}_{}",
                        std::process::id(),
                        nodes
                    ))
                });
                scale::run_scale_sharded(&ident, nodes, max_shard_nodes, &sdir, oracle_threads)
            }
            other => Err(format!("unknown --index-mode '{other}'")),
        },
        "selftest" => experiments::run_driver_selftest(&repo_root, &ident),
        other => Err(format!("unknown --mode '{other}'")),
    }
}
