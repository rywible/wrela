//! Editable search program representation as data (`AU-L1` / Design Contract H).
//!
//! Exposes a search/proposal program or learning pipeline as content-addressed,
//! float-free, host-budget-bounded data so a miner can inspect and propose edits
//! to its own search procedure (parameter, structural AST/combinator, algorithmic,
//! learned-weight, and proof-library edits) through the ordinary proposal interface.
//! The host budget bounds execution without restricting the choice of algorithm.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use wrela_admit::json::JsonValue;
use wrela_admit::sha256::{Digest, Hasher};

pub const SEARCH_PROGRAM_SCHEMA_VERSION: &str = "wrela.au.search_program.v1";
const SEARCH_PROGRAM_HASH_DOMAIN: &str = "wrela.au.search_program.v1";
const WEIGHT_TABLE_HASH_DOMAIN: &str = "wrela.au.learned_weight_table.v1";

pub const MAX_SEARCH_AST_DEPTH: usize = 32;
pub const MAX_SEARCH_AST_NODES: usize = 256;

/// Errors returned when validating or editing `SearchProgramData`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchProgramError {
    UnsupportedSchemaVersion {
        expected: String,
        found: String,
    },
    InvalidField {
        field: String,
        detail: String,
    },
    AstDepthExceeded {
        depth: usize,
        max: usize,
    },
    AstNodeCountExceeded {
        nodes: usize,
        max: usize,
    },
    InvalidAstPath {
        path: Vec<usize>,
        detail: String,
    },
    BudgetExceedsSupervisorCeiling {
        field: String,
        requested: u64,
        ceiling: u64,
    },
    DigestMismatch {
        field: String,
        expected: Digest,
        actual: Digest,
    },
    NoOpEdit {
        program_id: Digest,
    },
    WeightTableNotFound {
        table_id: String,
    },
}

impl fmt::Display for SearchProgramError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedSchemaVersion { expected, found } => write!(
                f,
                "unsupported search program schema_version: expected '{expected}', found '{found}'"
            ),
            Self::InvalidField { field, detail } => {
                write!(f, "invalid search program field '{field}': {detail}")
            }
            Self::AstDepthExceeded { depth, max } => {
                write!(f, "search program AST depth {depth} exceeds limit {max}")
            }
            Self::AstNodeCountExceeded { nodes, max } => {
                write!(
                    f,
                    "search program AST node count {nodes} exceeds limit {max}"
                )
            }
            Self::InvalidAstPath { path, detail } => {
                write!(f, "invalid AST edit path {path:?}: {detail}")
            }
            Self::BudgetExceedsSupervisorCeiling {
                field,
                requested,
                ceiling,
            } => write!(
                f,
                "search program budget '{field}' ({requested}) exceeds supervisor ceiling ({ceiling})"
            ),
            Self::DigestMismatch {
                field,
                expected,
                actual,
            } => write!(
                f,
                "search program digest mismatch on '{field}': expected {expected}, computed {actual}"
            ),
            Self::NoOpEdit { program_id } => write!(
                f,
                "search program edit produced identical program_id {program_id} (no-op edit rejected)"
            ),
            Self::WeightTableNotFound { table_id } => {
                write!(f, "learned weight table '{table_id}' not found")
            }
        }
    }
}

impl std::error::Error for SearchProgramError {}

/// Host-enforced execution budget envelope.
///
/// The supervisor enforces this ceiling outside candidate control; an edited
/// successor program cannot raise its own budget above the supervisor ceiling.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostBudgetEnvelope {
    pub max_cpu_ms: u64,
    pub max_memory_mib: u64,
    pub max_proposals: u64,
    pub max_ast_eval_steps: u64,
}

impl HostBudgetEnvelope {
    pub fn validate(&self) -> Result<(), SearchProgramError> {
        if self.max_cpu_ms == 0 {
            return Err(SearchProgramError::InvalidField {
                field: "host_budget_envelope.max_cpu_ms".to_string(),
                detail: "must be > 0".to_string(),
            });
        }
        if self.max_memory_mib == 0 {
            return Err(SearchProgramError::InvalidField {
                field: "host_budget_envelope.max_memory_mib".to_string(),
                detail: "must be > 0".to_string(),
            });
        }
        if self.max_proposals == 0 {
            return Err(SearchProgramError::InvalidField {
                field: "host_budget_envelope.max_proposals".to_string(),
                detail: "must be > 0".to_string(),
            });
        }
        if self.max_ast_eval_steps == 0 {
            return Err(SearchProgramError::InvalidField {
                field: "host_budget_envelope.max_ast_eval_steps".to_string(),
                detail: "must be > 0".to_string(),
            });
        }
        Ok(())
    }

    pub fn check_within_ceiling(&self, ceiling: &Self) -> Result<(), SearchProgramError> {
        self.validate()?;
        if self.max_cpu_ms > ceiling.max_cpu_ms {
            return Err(SearchProgramError::BudgetExceedsSupervisorCeiling {
                field: "max_cpu_ms".to_string(),
                requested: self.max_cpu_ms,
                ceiling: ceiling.max_cpu_ms,
            });
        }
        if self.max_memory_mib > ceiling.max_memory_mib {
            return Err(SearchProgramError::BudgetExceedsSupervisorCeiling {
                field: "max_memory_mib".to_string(),
                requested: self.max_memory_mib,
                ceiling: ceiling.max_memory_mib,
            });
        }
        if self.max_proposals > ceiling.max_proposals {
            return Err(SearchProgramError::BudgetExceedsSupervisorCeiling {
                field: "max_proposals".to_string(),
                requested: self.max_proposals,
                ceiling: ceiling.max_proposals,
            });
        }
        if self.max_ast_eval_steps > ceiling.max_ast_eval_steps {
            return Err(SearchProgramError::BudgetExceedsSupervisorCeiling {
                field: "max_ast_eval_steps".to_string(),
                requested: self.max_ast_eval_steps,
                ceiling: ceiling.max_ast_eval_steps,
            });
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("max_cpu_ms", JsonValue::from(self.max_cpu_ms)),
            ("max_memory_mib", JsonValue::from(self.max_memory_mib)),
            ("max_proposals", JsonValue::from(self.max_proposals)),
            (
                "max_ast_eval_steps",
                JsonValue::from(self.max_ast_eval_steps),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, SearchProgramError> {
        let env = Self {
            max_cpu_ms: req_u64(v, "max_cpu_ms")?,
            max_memory_mib: req_u64(v, "max_memory_mib")?,
            max_proposals: req_u64(v, "max_proposals")?,
            max_ast_eval_steps: req_u64(v, "max_ast_eval_steps")?,
        };
        env.validate()?;
        Ok(env)
    }
}

/// Open-ended search algorithm family descriptor.
///
/// The `Custom(String)` variant guarantees the schema is never hardcoded to a
/// fixed set of algorithms: any producer or successor miner can introduce a new
/// algorithm bounded only by the host budget envelope.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SearchAlgorithmFamily {
    EnumerativeBeam,
    ConstraintGuidedSmt,
    EGraphRewriteSaturation,
    EvolutionaryMapElites,
    ParallelMcts,
    LearnedNeuralGuided,
    HybridPipeline,
    Custom(String),
}

impl SearchAlgorithmFamily {
    pub fn to_wire(&self) -> String {
        match self {
            Self::EnumerativeBeam => "enumerative_beam".to_string(),
            Self::ConstraintGuidedSmt => "constraint_guided_smt".to_string(),
            Self::EGraphRewriteSaturation => "egraph_rewrite_saturation".to_string(),
            Self::EvolutionaryMapElites => "evolutionary_map_elites".to_string(),
            Self::ParallelMcts => "parallel_mcts".to_string(),
            Self::LearnedNeuralGuided => "learned_neural_guided".to_string(),
            Self::HybridPipeline => "hybrid_pipeline".to_string(),
            Self::Custom(name) => format!("custom:{name}"),
        }
    }

    pub fn parse(s: &str) -> Result<Self, SearchProgramError> {
        match s {
            "enumerative_beam" => Ok(Self::EnumerativeBeam),
            "constraint_guided_smt" => Ok(Self::ConstraintGuidedSmt),
            "egraph_rewrite_saturation" => Ok(Self::EGraphRewriteSaturation),
            "evolutionary_map_elites" => Ok(Self::EvolutionaryMapElites),
            "parallel_mcts" => Ok(Self::ParallelMcts),
            "learned_neural_guided" => Ok(Self::LearnedNeuralGuided),
            "hybrid_pipeline" => Ok(Self::HybridPipeline),
            other => {
                if let Some(name) = other.strip_prefix("custom:")
                    && !name.trim().is_empty()
                {
                    Ok(Self::Custom(name.to_string()))
                } else {
                    Err(SearchProgramError::InvalidField {
                        field: "algorithm_family".to_string(),
                        detail: format!(
                            "unknown algorithm_family '{other}' (use a built-in family or 'custom:<name>')"
                        ),
                    })
                }
            }
        }
    }
}

/// Leaf operator kind inside a `SearchNode` AST.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OperatorKind {
    ProposeCandidate,
    RefuteCheap,
    TacticScript,
    EGraphRewrite,
    SubgoalDecompose,
    LemmaRetrieve,
    ScoreRank,
    MetaMutateProgram,
    CustomOp(String),
}

impl OperatorKind {
    pub fn to_wire(&self) -> String {
        match self {
            Self::ProposeCandidate => "propose_candidate".to_string(),
            Self::RefuteCheap => "refute_cheap".to_string(),
            Self::TacticScript => "tactic_script".to_string(),
            Self::EGraphRewrite => "egraph_rewrite".to_string(),
            Self::SubgoalDecompose => "subgoal_decompose".to_string(),
            Self::LemmaRetrieve => "lemma_retrieve".to_string(),
            Self::ScoreRank => "score_rank".to_string(),
            Self::MetaMutateProgram => "meta_mutate_program".to_string(),
            Self::CustomOp(name) => format!("custom_op:{name}"),
        }
    }

    pub fn parse(s: &str) -> Result<Self, SearchProgramError> {
        match s {
            "propose_candidate" => Ok(Self::ProposeCandidate),
            "refute_cheap" => Ok(Self::RefuteCheap),
            "tactic_script" => Ok(Self::TacticScript),
            "egraph_rewrite" => Ok(Self::EGraphRewrite),
            "subgoal_decompose" => Ok(Self::SubgoalDecompose),
            "lemma_retrieve" => Ok(Self::LemmaRetrieve),
            "score_rank" => Ok(Self::ScoreRank),
            "meta_mutate_program" => Ok(Self::MetaMutateProgram),
            other => {
                if let Some(name) = other.strip_prefix("custom_op:")
                    && !name.trim().is_empty()
                {
                    Ok(Self::CustomOp(name.to_string()))
                } else {
                    Err(SearchProgramError::InvalidField {
                        field: "operator.kind".to_string(),
                        detail: format!("unknown operator kind '{other}'"),
                    })
                }
            }
        }
    }
}

/// Weighted branch inside a `ParallelPortfolio` combinator node (exact integer basis points).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WeightedBranch {
    pub weight_bps: u64,
    pub node: SearchNode,
}

/// Compositional AST / combinator tree representing a search or learning pipeline as data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchNode {
    LeafOperator {
        op_id: String,
        kind: OperatorKind,
        params: BTreeMap<String, i64>,
    },
    Sequence {
        steps: Vec<SearchNode>,
    },
    ParallelPortfolio {
        branches: Vec<WeightedBranch>,
    },
    Conditional {
        predicate: String,
        on_true: Box<SearchNode>,
        on_false: Box<SearchNode>,
    },
    BoundedRepeat {
        max_iters: u64,
        body: Box<SearchNode>,
    },
}

impl SearchNode {
    pub fn node_count(&self) -> usize {
        match self {
            Self::LeafOperator { .. } => 1,
            Self::Sequence { steps } => 1 + steps.iter().map(Self::node_count).sum::<usize>(),
            Self::ParallelPortfolio { branches } => {
                1 + branches.iter().map(|b| b.node.node_count()).sum::<usize>()
            }
            Self::Conditional {
                on_true, on_false, ..
            } => 1 + on_true.node_count() + on_false.node_count(),
            Self::BoundedRepeat { body, .. } => 1 + body.node_count(),
        }
    }

    pub fn max_depth(&self) -> usize {
        match self {
            Self::LeafOperator { .. } => 1,
            Self::Sequence { steps } => 1 + steps.iter().map(Self::max_depth).max().unwrap_or(0),
            Self::ParallelPortfolio { branches } => {
                1 + branches
                    .iter()
                    .map(|b| b.node.max_depth())
                    .max()
                    .unwrap_or(0)
            }
            Self::Conditional {
                on_true, on_false, ..
            } => 1 + on_true.max_depth().max(on_false.max_depth()),
            Self::BoundedRepeat { body, .. } => 1 + body.max_depth(),
        }
    }

    pub fn validate_bounded(&self) -> Result<(), SearchProgramError> {
        let depth = self.max_depth();
        if depth > MAX_SEARCH_AST_DEPTH {
            return Err(SearchProgramError::AstDepthExceeded {
                depth,
                max: MAX_SEARCH_AST_DEPTH,
            });
        }
        let nodes = self.node_count();
        if nodes > MAX_SEARCH_AST_NODES {
            return Err(SearchProgramError::AstNodeCountExceeded {
                nodes,
                max: MAX_SEARCH_AST_NODES,
            });
        }
        self.validate_structure()
    }

    fn validate_structure(&self) -> Result<(), SearchProgramError> {
        match self {
            Self::LeafOperator { op_id, .. } => {
                if op_id.trim().is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "leaf_operator.op_id".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                Ok(())
            }
            Self::Sequence { steps } => {
                if steps.is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "sequence.steps".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                for step in steps {
                    step.validate_structure()?;
                }
                Ok(())
            }
            Self::ParallelPortfolio { branches } => {
                if branches.is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "parallel_portfolio.branches".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                let total_weight: u128 = branches.iter().map(|b| u128::from(b.weight_bps)).sum();
                if total_weight == 0 {
                    return Err(SearchProgramError::InvalidField {
                        field: "parallel_portfolio.branches".to_string(),
                        detail: "total branch weight_bps must be > 0".to_string(),
                    });
                }
                for b in branches {
                    if b.weight_bps == 0 {
                        return Err(SearchProgramError::InvalidField {
                            field: "parallel_portfolio.branch.weight_bps".to_string(),
                            detail: "each branch weight_bps must be > 0".to_string(),
                        });
                    }
                    b.node.validate_structure()?;
                }
                Ok(())
            }
            Self::Conditional {
                predicate,
                on_true,
                on_false,
            } => {
                if predicate.trim().is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "conditional.predicate".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                on_true.validate_structure()?;
                on_false.validate_structure()
            }
            Self::BoundedRepeat { max_iters, body } => {
                if *max_iters == 0 {
                    return Err(SearchProgramError::InvalidField {
                        field: "bounded_repeat.max_iters".to_string(),
                        detail: "must be > 0".to_string(),
                    });
                }
                body.validate_structure()
            }
        }
    }

    /// Replaces the subtree at `path` (empty path replaces the root).
    pub fn replace_at_path(
        &self,
        path: &[usize],
        replacement: Self,
    ) -> Result<Self, SearchProgramError> {
        if path.is_empty() {
            return Ok(replacement);
        }
        let idx = path[0];
        let rest = &path[1..];
        match self {
            Self::LeafOperator { .. } => Err(SearchProgramError::InvalidAstPath {
                path: path.to_vec(),
                detail: "cannot descend into LeafOperator".to_string(),
            }),
            Self::Sequence { steps } => {
                if idx >= steps.len() {
                    return Err(SearchProgramError::InvalidAstPath {
                        path: path.to_vec(),
                        detail: format!("sequence index {idx} out of bounds (len {})", steps.len()),
                    });
                }
                let mut next_steps = steps.clone();
                next_steps[idx] = steps[idx].replace_at_path(rest, replacement)?;
                Ok(Self::Sequence { steps: next_steps })
            }
            Self::ParallelPortfolio { branches } => {
                if idx >= branches.len() {
                    return Err(SearchProgramError::InvalidAstPath {
                        path: path.to_vec(),
                        detail: format!(
                            "portfolio branch index {idx} out of bounds (len {})",
                            branches.len()
                        ),
                    });
                }
                let mut next_branches = branches.clone();
                next_branches[idx].node = branches[idx].node.replace_at_path(rest, replacement)?;
                Ok(Self::ParallelPortfolio {
                    branches: next_branches,
                })
            }
            Self::Conditional {
                predicate,
                on_true,
                on_false,
            } => match idx {
                0 => Ok(Self::Conditional {
                    predicate: predicate.clone(),
                    on_true: Box::new(on_true.replace_at_path(rest, replacement)?),
                    on_false: on_false.clone(),
                }),
                1 => Ok(Self::Conditional {
                    predicate: predicate.clone(),
                    on_true: on_true.clone(),
                    on_false: Box::new(on_false.replace_at_path(rest, replacement)?),
                }),
                _ => Err(SearchProgramError::InvalidAstPath {
                    path: path.to_vec(),
                    detail: format!(
                        "conditional child index {idx} out of bounds (0=on_true, 1=on_false)"
                    ),
                }),
            },
            Self::BoundedRepeat { max_iters, body } => {
                if idx != 0 {
                    return Err(SearchProgramError::InvalidAstPath {
                        path: path.to_vec(),
                        detail: format!("bounded_repeat child index {idx} must be 0"),
                    });
                }
                Ok(Self::BoundedRepeat {
                    max_iters: *max_iters,
                    body: Box::new(body.replace_at_path(rest, replacement)?),
                })
            }
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::LeafOperator {
                op_id,
                kind,
                params,
            } => JsonValue::object(vec![
                ("node_type", JsonValue::from("leaf_operator")),
                ("op_id", JsonValue::from(op_id.as_str())),
                ("kind", JsonValue::from(kind.to_wire())),
                ("params", i64_map_to_json(params)),
            ]),
            Self::Sequence { steps } => JsonValue::object(vec![
                ("node_type", JsonValue::from("sequence")),
                (
                    "steps",
                    JsonValue::Array(steps.iter().map(Self::to_json).collect()),
                ),
            ]),
            Self::ParallelPortfolio { branches } => JsonValue::object(vec![
                ("node_type", JsonValue::from("parallel_portfolio")),
                (
                    "branches",
                    JsonValue::Array(
                        branches
                            .iter()
                            .map(|b| {
                                JsonValue::object(vec![
                                    ("weight_bps", JsonValue::from(b.weight_bps)),
                                    ("node", b.node.to_json()),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ]),
            Self::Conditional {
                predicate,
                on_true,
                on_false,
            } => JsonValue::object(vec![
                ("node_type", JsonValue::from("conditional")),
                ("predicate", JsonValue::from(predicate.as_str())),
                ("on_true", on_true.to_json()),
                ("on_false", on_false.to_json()),
            ]),
            Self::BoundedRepeat { max_iters, body } => JsonValue::object(vec![
                ("node_type", JsonValue::from("bounded_repeat")),
                ("max_iters", JsonValue::from(*max_iters)),
                ("body", body.to_json()),
            ]),
        }
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, SearchProgramError> {
        Self::from_json_depth(v, 1)
    }

    fn from_json_depth(v: &JsonValue, depth: usize) -> Result<Self, SearchProgramError> {
        if depth > MAX_SEARCH_AST_DEPTH {
            return Err(SearchProgramError::AstDepthExceeded {
                depth,
                max: MAX_SEARCH_AST_DEPTH,
            });
        }
        let node_type = req_str(v, "node_type")?;
        match node_type {
            "leaf_operator" => Ok(Self::LeafOperator {
                op_id: req_nonempty_str(v, "op_id")?,
                kind: OperatorKind::parse(req_str(v, "kind")?)?,
                params: i64_map_from_json(v, "params")?,
            }),
            "sequence" => {
                let raw_steps = req_array(v, "steps")?;
                let mut steps = Vec::with_capacity(raw_steps.len());
                for s in raw_steps {
                    steps.push(Self::from_json_depth(s, depth + 1)?);
                }
                Ok(Self::Sequence { steps })
            }
            "parallel_portfolio" => {
                let raw_branches = req_array(v, "branches")?;
                let mut branches = Vec::with_capacity(raw_branches.len());
                for b in raw_branches {
                    let weight_bps = req_u64(b, "weight_bps")?;
                    let node_v = req_object(b, "node")?;
                    branches.push(WeightedBranch {
                        weight_bps,
                        node: Self::from_json_depth(node_v, depth + 1)?,
                    });
                }
                Ok(Self::ParallelPortfolio { branches })
            }
            "conditional" => {
                let predicate = req_nonempty_str(v, "predicate")?;
                let on_true = Self::from_json_depth(req_object(v, "on_true")?, depth + 1)?;
                let on_false = Self::from_json_depth(req_object(v, "on_false")?, depth + 1)?;
                Ok(Self::Conditional {
                    predicate,
                    on_true: Box::new(on_true),
                    on_false: Box::new(on_false),
                })
            }
            "bounded_repeat" => {
                let max_iters = req_u64(v, "max_iters")?;
                let body = Self::from_json_depth(req_object(v, "body")?, depth + 1)?;
                Ok(Self::BoundedRepeat {
                    max_iters,
                    body: Box::new(body),
                })
            }
            other => Err(SearchProgramError::InvalidField {
                field: "node_type".to_string(),
                detail: format!("unknown search AST node_type '{other}'"),
            }),
        }
    }
}

/// Fixed-point integer learned-weight table (zero IEEE-754 floats).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LearnedWeightTable {
    pub table_id: String,
    pub scale_den: u64,
    pub weights: BTreeMap<String, i64>,
    pub weights_digest: Digest,
    pub training_provenance_digest: Digest,
}

impl LearnedWeightTable {
    pub fn new(
        table_id: impl Into<String>,
        scale_den: u64,
        weights: BTreeMap<String, i64>,
        training_provenance_digest: Digest,
    ) -> Result<Self, SearchProgramError> {
        let table_id = table_id.into();
        let mut table = Self {
            table_id,
            scale_den,
            weights,
            weights_digest: Digest::from_bytes([0u8; 32]),
            training_provenance_digest,
        };
        table.weights_digest = table.compute_weights_digest();
        table.validate()?;
        Ok(table)
    }

    pub fn compute_weights_digest(&self) -> Digest {
        let payload = JsonValue::object(vec![
            ("table_id", JsonValue::from(self.table_id.as_str())),
            ("scale_den", JsonValue::from(self.scale_den)),
            ("weights", i64_map_to_json(&self.weights)),
        ])
        .to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain(WEIGHT_TABLE_HASH_DOMAIN);
        h.update_len_prefixed(payload.as_bytes());
        h.finalize()
    }

    pub fn validate(&self) -> Result<(), SearchProgramError> {
        if self.table_id.trim().is_empty() {
            return Err(SearchProgramError::InvalidField {
                field: "learned_weights.table_id".to_string(),
                detail: "must be non-empty".to_string(),
            });
        }
        if self.scale_den == 0 {
            return Err(SearchProgramError::InvalidField {
                field: "learned_weights.scale_den".to_string(),
                detail: "must be > 0".to_string(),
            });
        }
        if self.training_provenance_digest == Digest::from_bytes([0u8; 32]) {
            return Err(SearchProgramError::InvalidField {
                field: "learned_weights.training_provenance_digest".to_string(),
                detail: "must be non-zero digest".to_string(),
            });
        }
        let expected = self.compute_weights_digest();
        if self.weights_digest != expected {
            return Err(SearchProgramError::DigestMismatch {
                field: format!("learned_weights[{}].weights_digest", self.table_id),
                expected,
                actual: self.weights_digest,
            });
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("table_id", JsonValue::from(self.table_id.as_str())),
            ("scale_den", JsonValue::from(self.scale_den)),
            ("weights", i64_map_to_json(&self.weights)),
            (
                "weights_digest",
                JsonValue::from(self.weights_digest.to_hex()),
            ),
            (
                "training_provenance_digest",
                JsonValue::from(self.training_provenance_digest.to_hex()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, SearchProgramError> {
        let table = Self {
            table_id: req_nonempty_str(v, "table_id")?,
            scale_den: req_u64(v, "scale_den")?,
            weights: i64_map_from_json(v, "weights")?,
            weights_digest: req_nonzero_digest(v, "weights_digest")?,
            training_provenance_digest: req_nonzero_digest(v, "training_provenance_digest")?,
        };
        table.validate()?;
        Ok(table)
    }
}

/// Pinned proof-library snapshot reference visible to a search program.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProoflibSnapshotRef {
    pub module_name: String,
    pub receipt_id: Digest,
    pub artifact_sha256: Digest,
    pub install_record_digest: Digest,
}

impl ProoflibSnapshotRef {
    pub fn validate(&self) -> Result<(), SearchProgramError> {
        if self.module_name.trim().is_empty() {
            return Err(SearchProgramError::InvalidField {
                field: "prooflib_refs.module_name".to_string(),
                detail: "must be non-empty".to_string(),
            });
        }
        let zero = Digest::from_bytes([0u8; 32]);
        if self.receipt_id == zero
            || self.artifact_sha256 == zero
            || self.install_record_digest == zero
        {
            return Err(SearchProgramError::InvalidField {
                field: format!("prooflib_refs[{}]", self.module_name),
                detail: "receipt_id, artifact_sha256, and install_record_digest must be non-zero"
                    .to_string(),
            });
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("module_name", JsonValue::from(self.module_name.as_str())),
            ("receipt_id", JsonValue::from(self.receipt_id.to_hex())),
            (
                "artifact_sha256",
                JsonValue::from(self.artifact_sha256.to_hex()),
            ),
            (
                "install_record_digest",
                JsonValue::from(self.install_record_digest.to_hex()),
            ),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, SearchProgramError> {
        let r = Self {
            module_name: req_nonempty_str(v, "module_name")?,
            receipt_id: req_nonzero_digest(v, "receipt_id")?,
            artifact_sha256: req_nonzero_digest(v, "artifact_sha256")?,
            install_record_digest: req_nonzero_digest(v, "install_record_digest")?,
        };
        r.validate()?;
        Ok(r)
    }
}

/// Complete editable search/proposal program or learning pipeline represented as data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchProgramData {
    pub schema_version: String,
    pub program_id: Digest,
    pub search_space_version: String,
    pub algorithm_family: SearchAlgorithmFamily,
    pub pipeline_ast: SearchNode,
    pub hyperparameters: BTreeMap<String, i64>,
    pub learned_weights: Vec<LearnedWeightTable>,
    pub prooflib_refs: Vec<ProoflibSnapshotRef>,
    pub host_budget_envelope: HostBudgetEnvelope,
}

/// Five first-class edit kinds supported over `SearchProgramData` (Design Contract H / AU-L1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchProgramEdit {
    ParameterEdit {
        key: String,
        old_value: Option<i64>,
        new_value: i64,
    },
    StructuralAstEdit {
        target_path: Vec<usize>,
        replacement_node: SearchNode,
        description: String,
    },
    AlgorithmicEdit {
        new_algorithm_family: SearchAlgorithmFamily,
        new_pipeline_ast: SearchNode,
        rationale: String,
    },
    LearnedWeightEdit {
        table_id: String,
        new_scale_den: u64,
        new_weights: BTreeMap<String, i64>,
        training_provenance_digest: Digest,
    },
    ProofLibraryEdit {
        add_refs: Vec<ProoflibSnapshotRef>,
        remove_modules: Vec<String>,
    },
}

impl SearchProgramEdit {
    pub const fn kind_name(&self) -> &'static str {
        match self {
            Self::ParameterEdit { .. } => "parameter_edit",
            Self::StructuralAstEdit { .. } => "structural_ast_edit",
            Self::AlgorithmicEdit { .. } => "algorithmic_edit",
            Self::LearnedWeightEdit { .. } => "learned_weight_edit",
            Self::ProofLibraryEdit { .. } => "proof_library_edit",
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::ParameterEdit {
                key,
                old_value,
                new_value,
            } => JsonValue::object(vec![
                ("edit_kind", JsonValue::from("parameter_edit")),
                ("key", JsonValue::from(key.as_str())),
                (
                    "old_value",
                    match old_value {
                        Some(v) => JsonValue::from(*v),
                        None => JsonValue::Null,
                    },
                ),
                ("new_value", JsonValue::from(*new_value)),
            ]),
            Self::StructuralAstEdit {
                target_path,
                replacement_node,
                description,
            } => JsonValue::object(vec![
                ("edit_kind", JsonValue::from("structural_ast_edit")),
                (
                    "target_path",
                    JsonValue::Array(target_path.iter().map(|&i| JsonValue::from(i)).collect()),
                ),
                ("replacement_node", replacement_node.to_json()),
                ("description", JsonValue::from(description.as_str())),
            ]),
            Self::AlgorithmicEdit {
                new_algorithm_family,
                new_pipeline_ast,
                rationale,
            } => JsonValue::object(vec![
                ("edit_kind", JsonValue::from("algorithmic_edit")),
                (
                    "new_algorithm_family",
                    JsonValue::from(new_algorithm_family.to_wire()),
                ),
                ("new_pipeline_ast", new_pipeline_ast.to_json()),
                ("rationale", JsonValue::from(rationale.as_str())),
            ]),
            Self::LearnedWeightEdit {
                table_id,
                new_scale_den,
                new_weights,
                training_provenance_digest,
            } => JsonValue::object(vec![
                ("edit_kind", JsonValue::from("learned_weight_edit")),
                ("table_id", JsonValue::from(table_id.as_str())),
                ("new_scale_den", JsonValue::from(*new_scale_den)),
                ("new_weights", i64_map_to_json(new_weights)),
                (
                    "training_provenance_digest",
                    JsonValue::from(training_provenance_digest.to_hex()),
                ),
            ]),
            Self::ProofLibraryEdit {
                add_refs,
                remove_modules,
            } => JsonValue::object(vec![
                ("edit_kind", JsonValue::from("proof_library_edit")),
                (
                    "add_refs",
                    JsonValue::Array(add_refs.iter().map(ProoflibSnapshotRef::to_json).collect()),
                ),
                (
                    "remove_modules",
                    JsonValue::Array(
                        remove_modules
                            .iter()
                            .map(|m| JsonValue::from(m.as_str()))
                            .collect(),
                    ),
                ),
            ]),
        }
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, SearchProgramError> {
        match req_str(v, "edit_kind")? {
            "parameter_edit" => {
                let key = req_nonempty_str(v, "key")?;
                let old_value = match v.get("old_value") {
                    None | Some(JsonValue::Null) => None,
                    Some(val) => {
                        Some(
                            val.as_i64()
                                .ok_or_else(|| SearchProgramError::InvalidField {
                                    field: "old_value".to_string(),
                                    detail: "must be integer or null".to_string(),
                                })?,
                        )
                    }
                };
                let new_value = req_i64(v, "new_value")?;
                Ok(Self::ParameterEdit {
                    key,
                    old_value,
                    new_value,
                })
            }
            "structural_ast_edit" => {
                let raw_path = req_array(v, "target_path")?;
                let mut target_path = Vec::with_capacity(raw_path.len());
                for (i, elem) in raw_path.iter().enumerate() {
                    let n = elem
                        .as_u64()
                        .ok_or_else(|| SearchProgramError::InvalidField {
                            field: format!("target_path[{i}]"),
                            detail: "must be non-negative integer".to_string(),
                        })?;
                    let idx = usize::try_from(n).map_err(|_| SearchProgramError::InvalidField {
                        field: format!("target_path[{i}]"),
                        detail: "index overflow".to_string(),
                    })?;
                    target_path.push(idx);
                }
                let replacement_node = SearchNode::from_json(req_object(v, "replacement_node")?)?;
                let description = req_nonempty_str(v, "description")?;
                Ok(Self::StructuralAstEdit {
                    target_path,
                    replacement_node,
                    description,
                })
            }
            "algorithmic_edit" => Ok(Self::AlgorithmicEdit {
                new_algorithm_family: SearchAlgorithmFamily::parse(req_str(
                    v,
                    "new_algorithm_family",
                )?)?,
                new_pipeline_ast: SearchNode::from_json(req_object(v, "new_pipeline_ast")?)?,
                rationale: req_nonempty_str(v, "rationale")?,
            }),
            "learned_weight_edit" => Ok(Self::LearnedWeightEdit {
                table_id: req_nonempty_str(v, "table_id")?,
                new_scale_den: req_u64(v, "new_scale_den")?,
                new_weights: i64_map_from_json(v, "new_weights")?,
                training_provenance_digest: req_nonzero_digest(v, "training_provenance_digest")?,
            }),
            "proof_library_edit" => {
                let raw_add = req_array(v, "add_refs")?;
                let mut add_refs = Vec::with_capacity(raw_add.len());
                for item in raw_add {
                    add_refs.push(ProoflibSnapshotRef::from_json(item)?);
                }
                let raw_rem = req_array(v, "remove_modules")?;
                let mut remove_modules = Vec::with_capacity(raw_rem.len());
                for (i, item) in raw_rem.iter().enumerate() {
                    let s = item
                        .as_str()
                        .ok_or_else(|| SearchProgramError::InvalidField {
                            field: format!("remove_modules[{i}]"),
                            detail: "must be string".to_string(),
                        })?;
                    if s.trim().is_empty() {
                        return Err(SearchProgramError::InvalidField {
                            field: format!("remove_modules[{i}]"),
                            detail: "must be non-empty".to_string(),
                        });
                    }
                    remove_modules.push(s.to_string());
                }
                Ok(Self::ProofLibraryEdit {
                    add_refs,
                    remove_modules,
                })
            }
            other => Err(SearchProgramError::InvalidField {
                field: "edit_kind".to_string(),
                detail: format!("unknown edit_kind '{other}'"),
            }),
        }
    }
}

impl SearchProgramData {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        search_space_version: impl Into<String>,
        algorithm_family: SearchAlgorithmFamily,
        pipeline_ast: SearchNode,
        hyperparameters: BTreeMap<String, i64>,
        learned_weights: Vec<LearnedWeightTable>,
        prooflib_refs: Vec<ProoflibSnapshotRef>,
        host_budget_envelope: HostBudgetEnvelope,
    ) -> Result<Self, SearchProgramError> {
        let mut prog = Self {
            schema_version: SEARCH_PROGRAM_SCHEMA_VERSION.to_string(),
            program_id: Digest::from_bytes([0u8; 32]),
            search_space_version: search_space_version.into(),
            algorithm_family,
            pipeline_ast,
            hyperparameters,
            learned_weights,
            prooflib_refs,
            host_budget_envelope,
        };
        prog.program_id = prog.compute_program_id();
        prog.validate(None)?;
        Ok(prog)
    }

    /// Computes canonical domain-separated SHA-256 over all fields excluding `program_id`.
    pub fn compute_program_id(&self) -> Digest {
        let body = JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            (
                "search_space_version",
                JsonValue::from(self.search_space_version.as_str()),
            ),
            (
                "algorithm_family",
                JsonValue::from(self.algorithm_family.to_wire()),
            ),
            ("pipeline_ast", self.pipeline_ast.to_json()),
            ("hyperparameters", i64_map_to_json(&self.hyperparameters)),
            (
                "learned_weights",
                JsonValue::Array(
                    self.learned_weights
                        .iter()
                        .map(LearnedWeightTable::to_json)
                        .collect(),
                ),
            ),
            (
                "prooflib_refs",
                JsonValue::Array(
                    self.prooflib_refs
                        .iter()
                        .map(ProoflibSnapshotRef::to_json)
                        .collect(),
                ),
            ),
            ("host_budget_envelope", self.host_budget_envelope.to_json()),
        ])
        .to_canonical_string();
        let mut h = Hasher::new();
        h.update_domain(SEARCH_PROGRAM_HASH_DOMAIN);
        h.update_len_prefixed(body.as_bytes());
        h.finalize()
    }

    /// Validates structure, AST bounds, weight/prooflib bindings, digest integrity, and optional supervisor ceiling.
    pub fn validate(
        &self,
        supervisor_ceiling: Option<&HostBudgetEnvelope>,
    ) -> Result<(), SearchProgramError> {
        if self.schema_version != SEARCH_PROGRAM_SCHEMA_VERSION {
            return Err(SearchProgramError::UnsupportedSchemaVersion {
                expected: SEARCH_PROGRAM_SCHEMA_VERSION.to_string(),
                found: self.schema_version.clone(),
            });
        }
        if self.search_space_version.trim().is_empty() {
            return Err(SearchProgramError::InvalidField {
                field: "search_space_version".to_string(),
                detail: "must be non-empty".to_string(),
            });
        }
        self.pipeline_ast.validate_bounded()?;
        match supervisor_ceiling {
            Some(c) => self.host_budget_envelope.check_within_ceiling(c)?,
            None => self.host_budget_envelope.validate()?,
        }
        let mut seen_tables = BTreeSet::new();
        for wt in &self.learned_weights {
            wt.validate()?;
            if !seen_tables.insert(wt.table_id.as_str()) {
                return Err(SearchProgramError::InvalidField {
                    field: "learned_weights".to_string(),
                    detail: format!("duplicate learned weight table_id '{}'", wt.table_id),
                });
            }
        }
        let mut seen_modules = BTreeSet::new();
        for pr in &self.prooflib_refs {
            pr.validate()?;
            if !seen_modules.insert(pr.module_name.as_str()) {
                return Err(SearchProgramError::InvalidField {
                    field: "prooflib_refs".to_string(),
                    detail: format!("duplicate prooflib module_name '{}'", pr.module_name),
                });
            }
        }
        let expected_id = self.compute_program_id();
        if self.program_id != expected_id {
            return Err(SearchProgramError::DigestMismatch {
                field: "program_id".to_string(),
                expected: expected_id,
                actual: self.program_id,
            });
        }
        Ok(())
    }

    /// Applies an edit deterministically and returns the new content-addressed `SearchProgramData`.
    ///
    /// Rejects no-op edits, invalid AST paths, AST cap violations, and budget ceiling breaches.
    pub fn apply_edit(
        &self,
        edit: &SearchProgramEdit,
        supervisor_ceiling: &HostBudgetEnvelope,
    ) -> Result<Self, SearchProgramError> {
        self.validate(Some(supervisor_ceiling))?;
        let mut next = self.clone();

        match edit {
            SearchProgramEdit::ParameterEdit {
                key,
                old_value,
                new_value,
            } => {
                if key.trim().is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "parameter_edit.key".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                if let Some(expected_old) = old_value
                    && next.hyperparameters.get(key) != Some(expected_old)
                {
                    return Err(SearchProgramError::InvalidField {
                        field: format!("parameter_edit.{key}"),
                        detail: format!(
                            "expected old_value {expected_old}, found {:?}",
                            next.hyperparameters.get(key)
                        ),
                    });
                }
                next.hyperparameters.insert(key.clone(), *new_value);
            }
            SearchProgramEdit::StructuralAstEdit {
                target_path,
                replacement_node,
                description,
            } => {
                if description.trim().is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "structural_ast_edit.description".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                next.pipeline_ast = self
                    .pipeline_ast
                    .replace_at_path(target_path, replacement_node.clone())?;
            }
            SearchProgramEdit::AlgorithmicEdit {
                new_algorithm_family,
                new_pipeline_ast,
                rationale,
            } => {
                if rationale.trim().is_empty() {
                    return Err(SearchProgramError::InvalidField {
                        field: "algorithmic_edit.rationale".to_string(),
                        detail: "must be non-empty".to_string(),
                    });
                }
                next.algorithm_family = new_algorithm_family.clone();
                next.pipeline_ast = new_pipeline_ast.clone();
            }
            SearchProgramEdit::LearnedWeightEdit {
                table_id,
                new_scale_den,
                new_weights,
                training_provenance_digest,
            } => {
                let updated = LearnedWeightTable::new(
                    table_id.clone(),
                    *new_scale_den,
                    new_weights.clone(),
                    *training_provenance_digest,
                )?;
                if let Some(slot) = next
                    .learned_weights
                    .iter_mut()
                    .find(|t| t.table_id == *table_id)
                {
                    *slot = updated;
                } else {
                    next.learned_weights.push(updated);
                }
            }
            SearchProgramEdit::ProofLibraryEdit {
                add_refs,
                remove_modules,
            } => {
                let mut seen_add = BTreeSet::new();
                for add in add_refs {
                    add.validate()?;
                    if !seen_add.insert(add.module_name.as_str()) {
                        return Err(SearchProgramError::InvalidField {
                            field: "proof_library_edit.add_refs".to_string(),
                            detail: format!(
                                "duplicate prooflib module_name '{}' in add_refs",
                                add.module_name
                            ),
                        });
                    }
                }
                next.prooflib_refs
                    .retain(|r| !remove_modules.iter().any(|m| m == &r.module_name));
                for add in add_refs {
                    next.prooflib_refs
                        .retain(|r| r.module_name != add.module_name);
                    next.prooflib_refs.push(add.clone());
                }
                next.prooflib_refs
                    .sort_by(|a, b| a.module_name.cmp(&b.module_name));
            }
        }

        next.program_id = next.compute_program_id();
        if next.program_id == self.program_id {
            return Err(SearchProgramError::NoOpEdit {
                program_id: self.program_id,
            });
        }
        next.validate(Some(supervisor_ceiling))?;
        Ok(next)
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            (
                "schema_version",
                JsonValue::from(self.schema_version.as_str()),
            ),
            ("program_id", JsonValue::from(self.program_id.to_hex())),
            (
                "search_space_version",
                JsonValue::from(self.search_space_version.as_str()),
            ),
            (
                "algorithm_family",
                JsonValue::from(self.algorithm_family.to_wire()),
            ),
            ("pipeline_ast", self.pipeline_ast.to_json()),
            ("hyperparameters", i64_map_to_json(&self.hyperparameters)),
            (
                "learned_weights",
                JsonValue::Array(
                    self.learned_weights
                        .iter()
                        .map(LearnedWeightTable::to_json)
                        .collect(),
                ),
            ),
            (
                "prooflib_refs",
                JsonValue::Array(
                    self.prooflib_refs
                        .iter()
                        .map(ProoflibSnapshotRef::to_json)
                        .collect(),
                ),
            ),
            ("host_budget_envelope", self.host_budget_envelope.to_json()),
        ])
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, SearchProgramError> {
        let schema_version = req_nonempty_str(v, "schema_version")?;
        if schema_version != SEARCH_PROGRAM_SCHEMA_VERSION {
            return Err(SearchProgramError::UnsupportedSchemaVersion {
                expected: SEARCH_PROGRAM_SCHEMA_VERSION.to_string(),
                found: schema_version,
            });
        }
        let program_id = req_nonzero_digest(v, "program_id")?;
        let search_space_version = req_nonempty_str(v, "search_space_version")?;
        let algorithm_family = SearchAlgorithmFamily::parse(req_str(v, "algorithm_family")?)?;
        let pipeline_ast = SearchNode::from_json(req_object(v, "pipeline_ast")?)?;
        let hyperparameters = i64_map_from_json(v, "hyperparameters")?;
        let raw_weights = req_array(v, "learned_weights")?;
        let mut learned_weights = Vec::with_capacity(raw_weights.len());
        for w in raw_weights {
            learned_weights.push(LearnedWeightTable::from_json(w)?);
        }
        let raw_prooflibs = req_array(v, "prooflib_refs")?;
        let mut prooflib_refs = Vec::with_capacity(raw_prooflibs.len());
        for p in raw_prooflibs {
            prooflib_refs.push(ProoflibSnapshotRef::from_json(p)?);
        }
        let host_budget_envelope =
            HostBudgetEnvelope::from_json(req_object(v, "host_budget_envelope")?)?;

        let prog = Self {
            schema_version,
            program_id,
            search_space_version,
            algorithm_family,
            pipeline_ast,
            hyperparameters,
            learned_weights,
            prooflib_refs,
            host_budget_envelope,
        };
        prog.validate(None)?;
        Ok(prog)
    }
}

fn i64_map_to_json(map: &BTreeMap<String, i64>) -> JsonValue {
    JsonValue::Object(
        map.iter()
            .map(|(k, &v)| (k.clone(), JsonValue::from(v)))
            .collect(),
    )
}

fn i64_map_from_json(
    v: &JsonValue,
    field: &str,
) -> Result<BTreeMap<String, i64>, SearchProgramError> {
    let obj =
        req_object(v, field)?
            .as_object()
            .ok_or_else(|| SearchProgramError::InvalidField {
                field: field.to_string(),
                detail: "must be JSON object".to_string(),
            })?;
    let mut out = BTreeMap::new();
    for (k, val) in obj {
        let n = val
            .as_i64()
            .ok_or_else(|| SearchProgramError::InvalidField {
                field: format!("{field}.{k}"),
                detail: "must be i64 integer".to_string(),
            })?;
        out.insert(k.clone(), n);
    }
    Ok(out)
}

fn req_str<'a>(v: &'a JsonValue, field: &str) -> Result<&'a str, SearchProgramError> {
    v.req_str(field)
        .map_err(|e| SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: e,
        })
}

fn req_nonempty_str(v: &JsonValue, field: &str) -> Result<String, SearchProgramError> {
    let s = req_str(v, field)?;
    if s.trim().is_empty() {
        return Err(SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: "must be non-empty".to_string(),
        });
    }
    Ok(s.to_string())
}

fn req_u64(v: &JsonValue, field: &str) -> Result<u64, SearchProgramError> {
    v.req_u64(field)
        .map_err(|e| SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: e,
        })
}

fn req_i64(v: &JsonValue, field: &str) -> Result<i64, SearchProgramError> {
    v.get(field)
        .and_then(JsonValue::as_i64)
        .ok_or_else(|| SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: format!("missing or non-i64 field '{field}'"),
        })
}

fn req_array<'a>(v: &'a JsonValue, field: &str) -> Result<&'a [JsonValue], SearchProgramError> {
    v.req_array(field)
        .map_err(|e| SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: e,
        })
}

fn req_object<'a>(v: &'a JsonValue, field: &str) -> Result<&'a JsonValue, SearchProgramError> {
    v.req_object(field)
        .map_err(|e| SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: e,
        })
}

fn req_nonzero_digest(v: &JsonValue, field: &str) -> Result<Digest, SearchProgramError> {
    let hex = req_str(v, field)?;
    let d = Digest::from_hex(hex).map_err(|e| SearchProgramError::InvalidField {
        field: field.to_string(),
        detail: e.to_string(),
    })?;
    if d == Digest::from_bytes([0u8; 32]) {
        return Err(SearchProgramError::InvalidField {
            field: field.to_string(),
            detail: "all-zero digest is forbidden".to_string(),
        });
    }
    Ok(d)
}
