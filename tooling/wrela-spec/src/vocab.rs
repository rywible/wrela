use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::{SpecError, SpecFile, TopItem, VocabBlock, VocabItem};
use crate::parser::parse_source;
use crate::token::Span;

/// Standard built-in domain vocabulary contracts (Postgres, RabbitMQ, OpticsPBR, Acoustics, CelStyle)
/// available automatically when `check_source` is called without a filesystem `vocab_dir`.
const BUILTIN_VOCAB_POSTGRES: &str = r#"
vocab Postgres {
  enum PgCommitOutcome {
    Committed,
    Deadlocked,
    TimeoutAmbiguous
  }

  struct PgRow {
    key : U64,
    val : U64
  }

  extern port pg_db {
    effect pg_begin(tx_id : U64)
    effect pg_upsert_if_absent(tx_id : U64, dedup_key : U64, payload : U64)
    effect pg_commit(tx_id : U64)
    effect pg_rollback(tx_id : U64)

    event pg_commit_result(tx_id : U64, outcome : PgCommitOutcome)

    assume "every pg_commit(tx_id) eventually returns a commit outcome":
      forall tx in 1..1000000:
        always(
          pg_commit(tx) -> eventually(
            pg_commit_result(tx, PgCommitOutcome::Committed)
            || pg_commit_result(tx, PgCommitOutcome::Deadlocked)
            || pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous)
          )
        )

    assume "Committed outcome guarantees durable persistence before callback":
      forall tx in 1..1000000:
        always(
          pg_commit_result(tx, PgCommitOutcome::Committed)
          -> happens_before(pg_commit(tx), pg_commit_result(tx, PgCommitOutcome::Committed))
        )

    assume "Deadlocked outcome rolls back all writes of tx_id with zero durable effect":
      forall tx in 1..1000000:
        always(
          pg_commit_result(tx, PgCommitOutcome::Deadlocked)
          -> !pg_commit_result(tx, PgCommitOutcome::Committed)
        )

    assume "TimeoutAmbiguous may have durably committed or rolled back, requiring idempotent upsert":
      forall tx in 1..1000000:
        always(
          pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous)
          -> happens_before(pg_commit(tx), pg_commit_result(tx, PgCommitOutcome::TimeoutAmbiguous))
        )
  }
}
"#;

const BUILTIN_VOCAB_RABBITMQ: &str = r#"
vocab RabbitMQ {
  struct RmqDelivery {
    delivery_tag : U64,
    msg_id : U64,
    payload : U64
  }

  extern port rmq_broker {
    effect rmq_ack(delivery_tag : U64)
    effect rmq_nack_requeue(delivery_tag : U64)

    event rmq_deliver(delivery_tag : U64, msg_id : U64, payload : U64)

    assume "every delivered message carries a positive delivery_tag":
      forall tag in 0..1000000:
        forall msg in 0..64:
          forall payload in 0..1000000:
            always(rmq_deliver(tag, msg, payload) -> (tag > 0))

    assume "at-least-once delivery guarantees un-ACKed messages are eventually ACKed or redelivered under some tag":
      forall tag1 in 1..1000000:
        forall msg in 0..64:
          forall payload in 0..1000000:
            always(
              (rmq_deliver(tag1, msg, payload) && !rmq_ack(tag1))
              -> eventually(
                rmq_ack(tag1)
                || (exists tag2 in 1..1000000: (tag2 != tag1 && rmq_deliver(tag2, msg, payload)))
              )
            )

    assume "nack_requeue returns the message to the broker for future redelivery":
      forall tag in 1..1000000:
        always(
          rmq_nack_requeue(tag) -> !rmq_ack(tag)
        )
  }
}
"#;

const BUILTIN_VOCAB_PHYSICS: &str = r#"
vocab OpticsPBR {
  param UNIT_ONE : Fixed<65536> = fixed_raw(65536)

  struct Vec3 {
    x : Fixed<65536>,
    y : Fixed<65536>,
    z : Fixed<65536>
  }

  struct SpectrumRGB {
    r : Fixed<65536>,
    g : Fixed<65536>,
    b : Fixed<65536>
  }

  struct MaterialPBR {
    albedo : SpectrumRGB,
    roughness : Fixed<65536>,
    metallic : Fixed<65536>
  }

  def dot3(a : Vec3, b : Vec3) -> Fixed<65536> =
    a.x * b.x + a.y * b.y + a.z * b.z

  def clamp_nonneg(v : Fixed<65536>) -> Fixed<65536> =
    if v < fixed_raw(0) then fixed_raw(0) else v

  def unit_channel(c : Fixed<65536>) -> Bool =
    c >= fixed_raw(0) && c <= UNIT_ONE

  def energy_conserving_brdf(mat : MaterialPBR) -> Bool =
    unit_channel(mat.albedo.r)
    && unit_channel(mat.albedo.g)
    && unit_channel(mat.albedo.b)
    && mat.roughness >= fixed_raw(1024)
    && mat.roughness <= UNIT_ONE
    && unit_channel(mat.metallic)

  def lambert_radiance(albedo : SpectrumRGB, incident : SpectrumRGB, ndotl : Fixed<65536>) -> SpectrumRGB =
    let cos_pos = clamp_nonneg(ndotl) in
    SpectrumRGB {
      r: (albedo.r * incident.r) * cos_pos,
      g: (albedo.g * incident.g) * cos_pos,
      b: (albedo.b * incident.b) * cos_pos
    }

  def kajiya_radiance_bound(out_rad : SpectrumRGB, exact_rad : SpectrumRGB, eps : Rat) -> Bool =
    abs(to_real(out_rad.r) - to_real(exact_rad.r)) <= eps
    && abs(to_real(out_rad.g) - to_real(exact_rad.g)) <= eps
    && abs(to_real(out_rad.b) - to_real(exact_rad.b)) <= eps

  def luminance(c : SpectrumRGB) -> Fixed<65536> =
    (c.r * 2126 + c.g * 7152 + c.b * 722) / 10000
}

vocab Acoustics {
  param SAMPLE_RATE_HZ : U64 = 48000
  param ACOUSTIC_SCALE : U64 = 65536
  param ACOUSTIC_ONE : Fixed<65536> = fixed_raw(65536)
  param PCM24_MAX : I64 = 8388607
  param PCM24_MIN : I64 = -8388608

  struct AcousticMedium {
    wave_speed : Fixed<65536>,
    grid_dx : Fixed<65536>,
    dt : Fixed<65536>,
    damping : Fixed<65536>
  }

  def cfl_stable(m : AcousticMedium) -> Bool =
    m.wave_speed > fixed_raw(0)
    && m.grid_dx > fixed_raw(0)
    && m.dt > fixed_raw(0)
    && (m.wave_speed * m.dt) <= m.grid_dx
    && m.damping >= fixed_raw(0)
    && m.damping < ACOUSTIC_ONE

  def courant_sq(m : AcousticMedium) -> Fixed<65536> =
    let r = (m.wave_speed * m.dt) / m.grid_dx in
    r * r

  def wave_1d_step(
    p_prev : I64,
    p_curr : I64,
    p_left : I64,
    p_right : I64,
    r2 : Fixed<65536>,
    damp : Fixed<65536>
  ) -> I64 =
    let laplacian = p_left - 2 * p_curr + p_right in
    let vel = p_curr - p_prev in
    let accel = to_i64(r2 * laplacian) in
    let loss = to_i64(damp * vel) in
    p_curr + vel + accel - loss

  def passive_energy_bound(energy_next : U64, energy_prev : U64) -> Bool =
    energy_next <= energy_prev
}

vocab CelStyle {
  use vocab OpticsPBR

  struct CelPalette {
    band_count : U64,
    thresholds : Array<Fixed<65536>>[4],
    palette : Array<SpectrumRGB>[4],
    rim_edge_cutoff : Fixed<65536>,
    hysteresis : Fixed<65536>
  }

  def valid_cel_palette(pal : CelPalette) -> Bool =
    pal.band_count >= 2
    && pal.band_count <= 4
    && pal.rim_edge_cutoff > fixed_raw(0)
    && pal.rim_edge_cutoff < fixed_raw(32768)
    && pal.hysteresis >= fixed_raw(0)
    && pal.hysteresis <= fixed_raw(4096)
    && (forall i in 0..pal.band_count:
          unit_channel(pal.palette[i].r)
          && unit_channel(pal.palette[i].g)
          && unit_channel(pal.palette[i].b))
    && (forall i in 0..pal.band_count:
          (i + 1 < pal.band_count) -> (pal.thresholds[i] < pal.thresholds[i + 1]))

  def quantize_band(lum : Fixed<65536>, pal : CelPalette) -> U64 =
    count(i in 0..pal.band_count: lum >= pal.thresholds[i])

  def is_silhouette_edge(ndotv : Fixed<65536>, pal : CelPalette) -> Bool =
    ndotv >= fixed_raw(0) && ndotv <= pal.rim_edge_cutoff

  def temporally_coherent(
    prev_band : U64,
    next_band : U64,
    lum_delta : Fixed<65536>,
    pal : CelPalette
  ) -> Bool =
    (abs(lum_delta) < pal.hysteresis) -> (next_band == prev_band)
}
"#;

/// Deterministic collection of external vocabularies resolved for a `SpecFile` (either from
/// sibling `vocab_*.wrela` files on disk in `vocab_dir` or from the embedded standard vocabs).
#[derive(Debug, Clone, Default)]
pub struct ResolvedVocabs {
    /// Externally resolved `vocab` blocks (NOT inline in the main `SpecFile`), in topological
    /// dependency order so dependencies appear before dependents.
    pub external_vocabs: Vec<VocabBlock>,
    /// Map from vocab name to block (external only) for O(log n) lookup.
    pub by_name: BTreeMap<String, VocabBlock>,
    /// Sorted unique disk `vocab_*.wrela` source files actually referenced by external vocabs.
    pub disk_source_paths: Vec<PathBuf>,
}

/// Scans `dir` (and adjacent `vocabs/` directories) for `vocab_*.wrela` files, parsing every
/// `vocab` block into a deterministic `BTreeMap`.
///
/// Precedence order (first match wins via `entry(...).or_insert(...)`):
/// 1. `dir` itself (sibling overrides in tests and standalone directories win),
/// 2. `dir.join("vocabs")` (when `dir` is a spec root such as `specs/`),
/// 3. `dir.parent().map(|p| p.join("vocabs"))` (when `dir` is a domain folder such as
///    `specs/machines/` or `specs/streams/`, resolving `specs/vocabs/vocab_*.wrela`).
fn load_disk_vocabs_from_dir(
    dir: &Path,
) -> Result<BTreeMap<String, (VocabBlock, PathBuf)>, SpecError> {
    let mut found = BTreeMap::new();
    let mut search_dirs: Vec<PathBuf> = vec![dir.to_path_buf(), dir.join("vocabs")];
    if let Some(parent) = dir.parent() {
        search_dirs.push(parent.join("vocabs"));
    }

    for candidate_dir in search_dirs {
        let Ok(entries) = fs::read_dir(&candidate_dir) else {
            continue;
        };
        let mut paths: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.is_file()
                    && p.extension().and_then(|s| s.to_str()) == Some("wrela")
                    && p.file_name()
                        .and_then(|s| s.to_str())
                        .is_some_and(|n| n.starts_with("vocab_"))
            })
            .collect();
        paths.sort();

        for path in paths {
            let Ok(src) = fs::read_to_string(&path) else {
                continue;
            };
            let parsed = parse_source(&src)?;
            for item in parsed.items {
                if let TopItem::Vocab(vb) = item {
                    found
                        .entry(vb.name.node.clone())
                        .or_insert((vb, path.clone()));
                }
            }
        }
    }
    Ok(found)
}

fn load_builtin_vocabs() -> Result<BTreeMap<String, VocabBlock>, SpecError> {
    let mut map = BTreeMap::new();
    for src in [
        BUILTIN_VOCAB_POSTGRES,
        BUILTIN_VOCAB_RABBITMQ,
        BUILTIN_VOCAB_PHYSICS,
    ] {
        let parsed = parse_source(src)?;
        for item in parsed.items {
            if let TopItem::Vocab(vb) = item {
                map.insert(vb.name.node.clone(), vb);
            }
        }
    }
    Ok(map)
}

/// Collects every vocabulary name referenced via `import` or `use vocab` anywhere in `file`.
pub fn collect_requested_vocab_names(file: &SpecFile) -> Vec<(String, Span)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |name: &str, span: Span| {
        if seen.insert(name.to_string()) {
            out.push((name.to_string(), span));
        }
    };
    for item in &file.items {
        match item {
            TopItem::Import(imp) => push(&imp.name.node, imp.span),
            TopItem::UseVocab(uv) => push(&uv.name.node, uv.span),
            TopItem::Vocab(vb) => {
                for vi in &vb.items {
                    if let VocabItem::UseVocab(uv) = vi {
                        push(&uv.name.node, uv.span);
                    }
                }
            }
            TopItem::Pure(p) => {
                for uv in &p.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            TopItem::Machine(m) => {
                for uv in &m.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            TopItem::Stream(s) => {
                for uv in &s.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            TopItem::Relate(r) => {
                for uv in &r.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            TopItem::Protocol(pr) => {
                for uv in &pr.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            TopItem::Compose(c) => {
                for uv in &c.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            TopItem::Crn(crn) => {
                for uv in &crn.vocab_uses {
                    push(&uv.name.node, uv.span);
                }
            }
            _ => {}
        }
    }
    out
}

/// Resolves all transitively referenced external `vocab` contracts for `file`.
///
/// Lookup order for each requested vocabulary name:
/// 1. Inline `vocab Name { ... }` already defined inside `file` (checked for cycles, not duplicated).
/// 2. Sibling `vocab_*.wrela` files inside `vocab_dir` (when `vocab_dir` is `Some`).
/// 3. Built-in standard vocab contracts (`Postgres`, `RabbitMQ`, `OpticsPBR`, `Acoustics`, `CelStyle`).
///
/// Detects and rejects cyclic `use vocab` dependencies (`InvalidDomain`).
pub fn resolve_vocabs_for_file(
    file: &SpecFile,
    vocab_dir: Option<&Path>,
) -> Result<ResolvedVocabs, SpecError> {
    let requested = collect_requested_vocab_names(file);
    if requested.is_empty() {
        return Ok(ResolvedVocabs::default());
    }

    let mut inline_vocabs: BTreeMap<String, &VocabBlock> = BTreeMap::new();
    for item in &file.items {
        if let TopItem::Vocab(vb) = item {
            inline_vocabs.insert(vb.name.node.clone(), vb);
        }
    }

    let disk_vocabs = match vocab_dir {
        Some(dir) => load_disk_vocabs_from_dir(dir)?,
        None => BTreeMap::new(),
    };
    let builtin_vocabs = load_builtin_vocabs()?;

    let mut resolved = ResolvedVocabs::default();
    let mut visiting = BTreeSet::new();
    let mut visited = BTreeSet::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        name: &str,
        span: Span,
        inline_vocabs: &BTreeMap<String, &VocabBlock>,
        disk_vocabs: &BTreeMap<String, (VocabBlock, PathBuf)>,
        builtin_vocabs: &BTreeMap<String, VocabBlock>,
        visiting: &mut BTreeSet<String>,
        visited: &mut BTreeSet<String>,
        resolved: &mut ResolvedVocabs,
    ) -> Result<(), SpecError> {
        if visited.contains(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            return Err(SpecError::InvalidDomain {
                span,
                message: format!("cyclic 'use vocab' dependency involving '{name}'"),
            });
        }

        let block_opt: Option<(&VocabBlock, bool, Option<&Path>)> =
            if let Some(&ib) = inline_vocabs.get(name) {
                Some((ib, true, None))
            } else if let Some((db, dp)) = disk_vocabs.get(name) {
                Some((db, false, Some(dp.as_path())))
            } else {
                builtin_vocabs.get(name).map(|bb| (bb, false, None))
            };

        if let Some((block, is_inline, disk_path)) = block_opt {
            for vi in &block.items {
                if let VocabItem::UseVocab(dep) = vi {
                    dfs(
                        &dep.name.node,
                        dep.span,
                        inline_vocabs,
                        disk_vocabs,
                        builtin_vocabs,
                        visiting,
                        visited,
                        resolved,
                    )?;
                }
            }
            if !is_inline && !resolved.by_name.contains_key(name) {
                resolved.by_name.insert(name.to_string(), block.clone());
                resolved.external_vocabs.push(block.clone());
                if let Some(dp) = disk_path {
                    let pb = dp.to_path_buf();
                    if !resolved.disk_source_paths.contains(&pb) {
                        resolved.disk_source_paths.push(pb);
                    }
                }
            }
        }

        visiting.remove(name);
        visited.insert(name.to_string());
        Ok(())
    }

    for (name, span) in &requested {
        dfs(
            name,
            *span,
            &inline_vocabs,
            &disk_vocabs,
            &builtin_vocabs,
            &mut visiting,
            &mut visited,
            &mut resolved,
        )?;
    }

    Ok(resolved)
}
