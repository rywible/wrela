//! Distributed `deploy topology` placement and transport binding (`TopologyBinding`).
//!
//! Models cluster node startup bindings strictly inside `deploy` (`DeployId`) without
//! ever altering behavioral proofs (`BehaviorId`):
//! - `nodes` & per-service `replicas`,
//! - `failure_domains` (`distinct_zones(min = k)` / `single_zone` / custom),
//! - `placement` (`target_isa`, `durable_wal`, `colocate_with`, `zone`), and
//! - `transport` (`shared_mem_or_fused` for colocated services vs. `quic_mtls` cross-node).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use wrela_admit::json::{JsonValue, parse_json};
use wrela_spec::DeployTopologyConfig;

/// Inter-service transport binding selected by `deploy topology`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransportKind {
    /// Zero-copy shared memory or cross-boundary fused binary execution for colocated services.
    SharedMemOrFused,
    /// Authenticated encrypted cross-node QUIC mTLS transport with optional RTT budget.
    QuicMtls { max_rtt_ms: Option<u64> },
}

impl TransportKind {
    pub fn as_kind_str(&self) -> &'static str {
        match self {
            Self::SharedMemOrFused => "shared_mem_or_fused",
            Self::QuicMtls { .. } => "quic_mtls",
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::SharedMemOrFused => JsonValue::object(vec![
                ("kind", JsonValue::from("shared_mem_or_fused")),
                ("max_rtt_ms", JsonValue::Null),
            ]),
            Self::QuicMtls { max_rtt_ms } => JsonValue::object(vec![
                ("kind", JsonValue::from("quic_mtls")),
                (
                    "max_rtt_ms",
                    match max_rtt_ms {
                        Some(ms) => JsonValue::Uint(*ms),
                        None => JsonValue::Null,
                    },
                ),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if let Some(s) = val.as_str() {
            return match s {
                "shared_mem_or_fused" => Ok(Self::SharedMemOrFused),
                "quic_mtls" => Ok(Self::QuicMtls { max_rtt_ms: None }),
                other => Err(format!(
                    "unknown transport kind '{other}' (expected 'shared_mem_or_fused' or 'quic_mtls')"
                )),
            };
        }
        let entries = val
            .as_object()
            .ok_or_else(|| "transport binding must be a string or JSON object".to_string())?;
        const ALLOWED: &[&str] = &["kind", "max_rtt_ms"];
        for (k, _) in entries {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in transport binding"));
            }
        }
        let kind = val.req_str("kind")?;
        let max_rtt_ms = match val.get("max_rtt_ms") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_u64()
                    .ok_or_else(|| "transport 'max_rtt_ms' must be a u64 or null".to_string())?,
            ),
        };
        match kind {
            "shared_mem_or_fused" => {
                if max_rtt_ms.is_some() {
                    return Err(
                        "'shared_mem_or_fused' transport does not accept 'max_rtt_ms'".to_string(),
                    );
                }
                Ok(Self::SharedMemOrFused)
            }
            "quic_mtls" => Ok(Self::QuicMtls { max_rtt_ms }),
            other => Err(format!(
                "unknown transport kind '{other}' (expected 'shared_mem_or_fused' or 'quic_mtls')"
            )),
        }
    }
}

/// Failure-domain placement constraint for a deployed cluster.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FailureDomainPolicy {
    DistinctZones { min_zones: u32 },
    SingleZone,
    Custom(String),
}

impl FailureDomainPolicy {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::DistinctZones { min_zones } => JsonValue::object(vec![
                ("policy", JsonValue::from("distinct_zones")),
                ("min_zones", JsonValue::Uint(u64::from(*min_zones))),
            ]),
            Self::SingleZone => JsonValue::object(vec![
                ("policy", JsonValue::from("single_zone")),
                ("min_zones", JsonValue::Uint(1)),
            ]),
            Self::Custom(name) => JsonValue::object(vec![
                ("policy", JsonValue::from("custom")),
                ("name", JsonValue::from(name.as_str())),
            ]),
        }
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        if let Some(s) = val.as_str() {
            return match s {
                "single_zone" => Ok(Self::SingleZone),
                other if !other.is_empty() => Ok(Self::Custom(other.to_string())),
                _ => Err("failure_domains string must not be empty".to_string()),
            };
        }
        let entries = val
            .as_object()
            .ok_or_else(|| "failure_domains must be a string or JSON object".to_string())?;
        const ALLOWED: &[&str] = &["policy", "min_zones", "name"];
        for (k, _) in entries {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in failure_domains"));
            }
        }
        match val.req_str("policy")? {
            "distinct_zones" => {
                let min_raw = val.req_u64("min_zones")?;
                let min_zones = u32::try_from(min_raw)
                    .map_err(|_| "failure_domains 'min_zones' exceeds u32".to_string())?;
                Ok(Self::DistinctZones { min_zones })
            }
            "single_zone" => Ok(Self::SingleZone),
            "custom" => {
                let name = val.req_str("name")?;
                if name.is_empty() {
                    return Err("custom failure_domains 'name' must not be empty".to_string());
                }
                Ok(Self::Custom(name.to_string()))
            }
            other => Err(format!("unknown failure_domains policy '{other}'")),
        }
    }
}

/// Per-service placement directive inside `deploy topology { placement { ... } }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacementRule {
    pub service: String,
    pub target_isa: String,
    pub durable_wal: bool,
    pub colocate_with: Option<String>,
    pub zone: Option<String>,
}

impl PlacementRule {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("service", JsonValue::from(self.service.as_str())),
            ("target_isa", JsonValue::from(self.target_isa.as_str())),
            ("durable_wal", JsonValue::Bool(self.durable_wal)),
            (
                "colocate_with",
                match &self.colocate_with {
                    Some(s) => JsonValue::from(s.as_str()),
                    None => JsonValue::Null,
                },
            ),
            (
                "zone",
                match &self.zone {
                    Some(z) => JsonValue::from(z.as_str()),
                    None => JsonValue::Null,
                },
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries = val
            .as_object()
            .ok_or_else(|| "placement entry must be a JSON object".to_string())?;
        const ALLOWED: &[&str] = &[
            "service",
            "target_isa",
            "durable_wal",
            "colocate_with",
            "zone",
        ];
        for (k, _) in entries {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in placement rule"));
            }
        }
        let service = val.req_str("service")?.to_string();
        if service.is_empty() {
            return Err("placement 'service' must not be empty".to_string());
        }
        let target_isa = val.req_str("target_isa")?.to_string();
        if target_isa.is_empty() {
            return Err("placement 'target_isa' must not be empty".to_string());
        }
        let durable_wal = match val.get("durable_wal") {
            None => false,
            Some(v) => v
                .as_bool()
                .ok_or_else(|| "placement 'durable_wal' must be a bool".to_string())?,
        };
        let colocate_with = match val.get("colocate_with") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let s = v.as_str().ok_or_else(|| {
                    "placement 'colocate_with' must be a string or null".to_string()
                })?;
                if s.is_empty() {
                    return Err("placement 'colocate_with' must not be empty".to_string());
                }
                Some(s.to_string())
            }
        };
        let zone = match val.get("zone") {
            None | Some(JsonValue::Null) => None,
            Some(v) => {
                let s = v
                    .as_str()
                    .ok_or_else(|| "placement 'zone' must be a string or null".to_string())?;
                if s.is_empty() {
                    return Err("placement 'zone' must not be empty".to_string());
                }
                Some(s.to_string())
            }
        };
        Ok(Self {
            service,
            target_isa,
            durable_wal,
            colocate_with,
            zone,
        })
    }
}

/// Pair of colocated vs. cross-node transport selections for a cluster topology.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransportBinding {
    pub colocated: TransportKind,
    pub cross_node: TransportKind,
}

impl Default for TransportBinding {
    fn default() -> Self {
        Self {
            colocated: TransportKind::SharedMemOrFused,
            cross_node: TransportKind::QuicMtls {
                max_rtt_ms: Some(40),
            },
        }
    }
}

impl TransportBinding {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("colocated", self.colocated.to_json()),
            ("cross_node", self.cross_node.to_json()),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries = val
            .as_object()
            .ok_or_else(|| "transport must be a JSON object".to_string())?;
        const ALLOWED: &[&str] = &["colocated", "cross_node"];
        for (k, _) in entries {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in topology transport"));
            }
        }
        let colocated = match val.get("colocated") {
            Some(v) => TransportKind::from_json(v)?,
            None => TransportKind::SharedMemOrFused,
        };
        let cross_node = match val.get("cross_node") {
            Some(v) => TransportKind::from_json(v)?,
            None => TransportKind::QuicMtls {
                max_rtt_ms: Some(40),
            },
        };
        Ok(Self {
            colocated,
            cross_node,
        })
    }
}

/// Cluster placement and transport binding corresponding to `deploy topology`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TopologyBinding {
    pub cluster_name: String,
    pub nodes: u32,
    pub replicas: BTreeMap<String, u32>,
    pub failure_domains: FailureDomainPolicy,
    pub placement: Vec<PlacementRule>,
    pub transport: TransportBinding,
    pub local_node_id: Option<String>,
}

impl TopologyBinding {
    /// Validates structural invariants of the cluster topology before node startup:
    /// - `nodes >= 1` and every replica count >= 1,
    /// - `distinct_zones(min = k)` has `1 <= k <= nodes`,
    /// - no duplicate placement rules for the same service,
    /// - every `colocate_with` target exists and has no cycles.
    pub fn validate(&self) -> Result<(), String> {
        if self.cluster_name.is_empty() {
            return Err("topology 'cluster_name' must not be empty".to_string());
        }
        if self.nodes == 0 {
            return Err("topology 'nodes' must be >= 1".to_string());
        }
        for (svc, &count) in &self.replicas {
            if svc.is_empty() {
                return Err("topology replica service name must not be empty".to_string());
            }
            if count == 0 {
                return Err(format!("topology replica count for '{svc}' must be >= 1"));
            }
        }
        if let FailureDomainPolicy::DistinctZones { min_zones } = self.failure_domains {
            if min_zones == 0 {
                return Err("failure_domains distinct_zones min_zones must be >= 1".to_string());
            }
            if min_zones > self.nodes {
                return Err(format!(
                    "failure_domains distinct_zones(min={min_zones}) cannot be satisfied with only {} node(s)",
                    self.nodes
                ));
            }
        }

        let mut known_services: BTreeSet<&str> = self.replicas.keys().map(String::as_str).collect();
        let mut seen_placement = BTreeSet::new();
        for rule in &self.placement {
            if !seen_placement.insert(rule.service.as_str()) {
                return Err(format!(
                    "duplicate placement rule for service '{}'",
                    rule.service
                ));
            }
            known_services.insert(rule.service.as_str());
        }

        let colocate_map: BTreeMap<&str, &str> = self
            .placement
            .iter()
            .filter_map(|r| {
                r.colocate_with
                    .as_deref()
                    .map(|target| (r.service.as_str(), target))
            })
            .collect();

        for (&svc, &target) in &colocate_map {
            if !known_services.contains(target) {
                return Err(format!(
                    "placement rule for '{svc}' references unknown colocate_with target '{target}'"
                ));
            }
            // Detect self-cycles or transitive colocation cycles.
            let mut visited = BTreeSet::new();
            visited.insert(svc);
            let mut cur = target;
            while let Some(&next) = colocate_map.get(cur) {
                if !visited.insert(cur) {
                    return Err(format!(
                        "colocate_with cycle detected involving service '{svc}'"
                    ));
                }
                cur = next;
            }
            if !visited.insert(cur) {
                return Err(format!(
                    "colocate_with cycle detected involving service '{svc}'"
                ));
            }
        }

        // Validate explicit zone assignments against colocation rules and `failure_domains`.
        let mut group_zone: BTreeMap<&str, &str> = BTreeMap::new();
        let mut explicit_zones: BTreeSet<&str> = BTreeSet::new();
        let mut all_groups: BTreeSet<&str> = BTreeSet::new();
        for rule in &self.placement {
            let root = self.colocation_root(&rule.service);
            all_groups.insert(root);
            if let Some(ref z) = rule.zone {
                explicit_zones.insert(z.as_str());
                if let Some(&prev) = group_zone.get(root)
                    && prev != z.as_str()
                {
                    return Err(format!(
                        "colocated service '{}' (root '{}') assigned conflicting zones '{prev}' and '{z}'",
                        rule.service, root
                    ));
                }
                group_zone.insert(root, z.as_str());
            }
        }
        // Any service present in `replicas` without a placement rule is an unpinned group.
        for svc in self.replicas.keys() {
            all_groups.insert(self.colocation_root(svc.as_str()));
        }

        match self.failure_domains {
            FailureDomainPolicy::SingleZone => {
                if explicit_zones.len() > 1 {
                    return Err(format!(
                        "failure_domains single_zone violated: placement rules specify {} distinct zones ({:?})",
                        explicit_zones.len(),
                        explicit_zones
                    ));
                }
            }
            FailureDomainPolicy::DistinctZones { min_zones } => {
                let pinned_groups = group_zone.len();
                let unpinned_groups = all_groups.len().saturating_sub(pinned_groups);
                if !explicit_zones.is_empty() {
                    // 1. If every service/group has an explicit zone and distinct zones < min_zones, reject!
                    if unpinned_groups == 0 && explicit_zones.len() < min_zones as usize {
                        return Err(format!(
                            "failure_domains distinct_zones(min={min_zones}) violated: only {} distinct zone(s) ({:?}) assigned across all placed services",
                            explicit_zones.len(),
                            explicit_zones
                        ));
                    }
                    // 2. Pigeonhole bound: extra pinned groups forced into already-used zones reduce
                    //    the maximum distinct zones achievable across `self.nodes`.
                    let pinned_extra = pinned_groups.saturating_sub(explicit_zones.len());
                    let max_achievable = self.nodes.saturating_sub(pinned_extra as u32);
                    if max_achievable < min_zones {
                        return Err(format!(
                            "failure_domains distinct_zones(min={min_zones}) cannot be satisfied: {pinned_groups} placement group(s) pinned to {} zone(s) on {} node(s) allow at most {max_achievable} distinct zone(s)",
                            explicit_zones.len(),
                            self.nodes
                        ));
                    }
                }
            }
            FailureDomainPolicy::Custom(_) => {}
        }

        Ok(())
    }

    /// Validates this runtime `TopologyBinding` against a `.wrela` `deploy topology { ... }` block.
    pub fn validate_against_deploy_topology(
        &self,
        deploy: &DeployTopologyConfig,
    ) -> Result<(), String> {
        self.validate()?;
        if let Some(req_nodes) = deploy.nodes
            && u64::from(self.nodes) < req_nodes
        {
            return Err(format!(
                "topology nodes ({}) is below deploy topology requirement (nodes >= {req_nodes})",
                self.nodes
            ));
        }
        for (svc, req_replicas) in &deploy.replicas {
            let actual = self.replicas.get(svc).copied().unwrap_or(0);
            if u64::from(actual) < *req_replicas {
                return Err(format!(
                    "topology replicas for '{svc}' ({actual}) is below deploy topology requirement ({req_replicas})"
                ));
            }
        }
        if let Some(ref fd_raw) = deploy.failure_domains {
            let lower = fd_raw.to_ascii_lowercase();
            if lower.contains("distinct_zones") {
                let req_min = parse_distinct_zones_min(&lower).unwrap_or(2);
                match self.failure_domains {
                    FailureDomainPolicy::DistinctZones { min_zones } if min_zones >= req_min => {}
                    FailureDomainPolicy::DistinctZones { min_zones } => {
                        return Err(format!(
                            "topology failure_domains distinct_zones(min={min_zones}) is weaker than deploy topology requirement '{fd_raw}' (min >= {req_min})"
                        ));
                    }
                    _ => {
                        return Err(format!(
                            "topology failure_domains ({:?}) violates deploy topology requirement '{fd_raw}'",
                            self.failure_domains
                        ));
                    }
                }
            } else if lower.contains("single_zone")
                && !matches!(self.failure_domains, FailureDomainPolicy::SingleZone)
            {
                return Err(format!(
                    "topology failure_domains ({:?}) does not match deploy topology requirement 'single_zone'",
                    self.failure_domains
                ));
            }
        }
        for (svc, directive) in &deploy.placements {
            let lower = directive.to_ascii_lowercase();
            let rule = self.placement.iter().find(|r| r.service == *svc);
            if lower.contains("durable_wal") && !rule.is_some_and(|r| r.durable_wal) {
                return Err(format!(
                    "topology placement for '{svc}' violates deploy topology requirement 'durable_wal'"
                ));
            }
        }
        Ok(())
    }

    /// Returns the colocation group root for `service` by following `colocate_with` edges.
    pub fn colocation_root<'a>(&'a self, service: &'a str) -> &'a str {
        let mut cur = service;
        let mut steps = 0usize;
        while steps <= self.placement.len() {
            match self
                .placement
                .iter()
                .find(|r| r.service == cur)
                .and_then(|r| r.colocate_with.as_deref())
            {
                Some(next) => {
                    cur = next;
                    steps += 1;
                }
                None => break,
            }
        }
        cur
    }

    /// Returns `true` when `service_a` and `service_b` share the same colocation group.
    pub fn are_colocated(&self, service_a: &str, service_b: &str) -> bool {
        service_a == service_b || self.colocation_root(service_a) == self.colocation_root(service_b)
    }

    /// Selects the concrete transport binding (`shared_mem_or_fused` vs `quic_mtls`) between
    /// two services based on their colocation placement.
    pub fn resolve_transport(&self, from_service: &str, to_service: &str) -> TransportKind {
        if self.are_colocated(from_service, to_service) {
            self.transport.colocated.clone()
        } else {
            self.transport.cross_node.clone()
        }
    }

    /// Returns whether `service` requires `durable_wal = true` per its placement rule.
    pub fn requires_durable_wal(&self, service: &str) -> bool {
        self.placement
            .iter()
            .find(|r| r.service == service)
            .is_some_and(|r| r.durable_wal)
    }

    pub fn to_json(&self) -> JsonValue {
        let replica_entries: Vec<(String, JsonValue)> = self
            .replicas
            .iter()
            .map(|(k, &v)| (k.clone(), JsonValue::Uint(u64::from(v))))
            .collect();
        JsonValue::object(vec![
            ("cluster_name", JsonValue::from(self.cluster_name.as_str())),
            ("nodes", JsonValue::Uint(u64::from(self.nodes))),
            ("replicas", JsonValue::Object(replica_entries)),
            ("failure_domains", self.failure_domains.to_json()),
            (
                "placement",
                JsonValue::Array(self.placement.iter().map(PlacementRule::to_json).collect()),
            ),
            ("transport", self.transport.to_json()),
            (
                "local_node_id",
                match &self.local_node_id {
                    Some(id) => JsonValue::from(id.as_str()),
                    None => JsonValue::Null,
                },
            ),
        ])
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let entries = val
            .as_object()
            .ok_or_else(|| "topology binding must be a JSON object".to_string())?;
        const ALLOWED: &[&str] = &[
            "cluster_name",
            "nodes",
            "replicas",
            "failure_domains",
            "placement",
            "transport",
            "local_node_id",
        ];
        for (k, _) in entries {
            if !ALLOWED.contains(&k.as_str()) {
                return Err(format!("unknown key '{k}' in topology binding"));
            }
        }
        let cluster_name = val.req_str("cluster_name")?.to_string();
        let nodes = u32::try_from(val.req_u64("nodes")?)
            .map_err(|_| "topology 'nodes' exceeds u32".to_string())?;

        let mut replicas = BTreeMap::new();
        if let Some(rep_val) = val.get("replicas") {
            let rep_obj = rep_val
                .as_object()
                .ok_or_else(|| "topology 'replicas' must be a JSON object".to_string())?;
            for (svc, cnt_val) in rep_obj {
                let raw = cnt_val
                    .as_u64()
                    .ok_or_else(|| format!("topology replica count for '{svc}' must be a u64"))?;
                let cnt = u32::try_from(raw)
                    .map_err(|_| format!("topology replica count for '{svc}' exceeds u32"))?;
                replicas.insert(svc.clone(), cnt);
            }
        }

        let failure_domains = match val.get("failure_domains") {
            Some(v) => FailureDomainPolicy::from_json(v)?,
            None => FailureDomainPolicy::SingleZone,
        };

        let mut placement = Vec::new();
        if let Some(p_val) = val.get("placement") {
            let arr = p_val
                .as_array()
                .ok_or_else(|| "topology 'placement' must be a JSON array".to_string())?;
            for item in arr {
                placement.push(PlacementRule::from_json(item)?);
            }
        }

        let transport = match val.get("transport") {
            Some(v) => TransportBinding::from_json(v)?,
            None => TransportBinding::default(),
        };

        let local_node_id = match val.get("local_node_id") {
            None | Some(JsonValue::Null) => None,
            Some(v) => Some(
                v.as_str()
                    .ok_or_else(|| "topology 'local_node_id' must be a string or null".to_string())?
                    .to_string(),
            ),
        };

        let binding = Self {
            cluster_name,
            nodes,
            replicas,
            failure_domains,
            placement,
            transport,
            local_node_id,
        };
        binding.validate()?;
        Ok(binding)
    }

    pub fn from_file(path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(path)
            .map_err(|e| format!("failed to read topology file {}: {e}", path.display()))?;
        let val = parse_json(&text)
            .map_err(|e| format!("malformed topology JSON {}: {e}", path.display()))?;
        Self::from_json(&val)
    }
}

fn parse_distinct_zones_min(lower: &str) -> Option<u32> {
    let digits: String = lower
        .chars()
        .skip_while(|c| !c.is_ascii_digit())
        .take_while(|c| c.is_ascii_digit())
        .collect();
    if digits.is_empty() {
        None
    } else {
        digits.parse::<u32>().ok()
    }
}
