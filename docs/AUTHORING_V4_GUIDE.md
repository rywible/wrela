# Wrela v4 Authoring Language Guide (Tier 2A — Untrusted Surface)

> **Source Authority Notice (`PX-14` -> `PX-15`):**
> The Wrela v4 authoring frontend (`tooling/wrela-spec/src/authoring_v4.rs` and `wrela expand`) lives strictly in **Tier 2A** and carries **zero soundness trust**. It does **not** touch `core_kernel_id`.
> Every expansion produced by `wrela expand` is explicitly labeled:
> - `"source_authority": "canonical_only"`
> - `"authored_certified": false`
>
> Until Wave 1 `PX-15` lands six-kernel Lean verification of the emitted `ElaborationWitness` (`wrela.elab_witness.v1`), only the emitted **Canonical v4** file (`canonical.wrela`) and its matching TLVs (`behavior.tlv`, `deploy.tlv`) are certified by Tier 0A (`wrela-admit verify-canonical-v4`).

---

## 1. CLI Usage (`wrela expand`)

```sh
wrela expand <spec.wrela> [--out-dir <dir>] [--stdlib-dir <dir>] [--root <dir>] [--json]
```

When `--out-dir <dir>` is passed, `wrela expand` writes a deterministic expansion bundle:

| Output File | Purpose |
|---|---|
| `canonical.wrela` | Normalized Canonical v4 source (`wrela/GRAMMAR_V4.md`), verified by `canonical_v4::parse_canonical_v4` and ready for Tier 0A `wrela-admit verify-canonical-v4`. |
| `behavior.tlv` | Canonical `WRL4BEH\0` binary TLV (exact mirror of Tier 0A). |
| `deploy.tlv` | Canonical `WRL4DEP\0` binary TLV (empty if no `deploy` block). |
| `source_map.json` | Maps each emitted canonical line/item back to authored span and template instantiation stack. |
| `import_lock.json` | Immutable list of pinned imports with `raw_source_sha256` and Tier-0A-matching `semantic_digest` (`wrela.spec_stdlib_semantic.v1`). |
| `derivation.json` | Linearly checkable `ElaborationWitness` (`schema_version: "wrela.elab_witness.v1"`) binding authored source SHA-256, import lock, instantiations, rule-by-rule steps, and emitted canonical/TLV SHA-256s for `PX-15`. |
| `obligations.json` | Readable summary of `accepted_domain`, `rejected_domain`, `exposed_choices`, `emitted_effects`, `env_assumptions`, and `required_proofs`. |

Idempotence invariant: for any expanded canonical output `c = expand(x).canonical_source`, running `expand(c)` reproduces the exact same `canonical_source`, `behavior_tlv`, `deploy_tlv`, and `DeployId` (and identical `BehaviorId` under identical imports).

---

## 2. Supported Surface Constructs

### 2.1 Pinned Imports
```wrela
import std.std
import std.time
```
Imports resolve deterministically against `--stdlib-dir <dir>` (`manifest.json` + transitive `deps`) or an explicit in-memory package map. Every resolved package is recorded in `import_lock.json`, and its transitive semantic digests are pinned into `BehaviorId` (`wrela.behavior.v4`).

### 2.2 Hygienic Generics & Compile-Time `const` Parameters
```wrela
template Queue<T, const CAP : U64> {
  state durable items : Seq<T>[0..CAP] = empty_seq()
  state durable count : U64 = 0
  invariant count <= CAP

  on enqueue(item : T) -> Result<U64, QueueFull> {
    dom true
    accept iff count < CAP
    changes only items, count
    ensure count' == old(count) + 1
    ensure result == count'
  }
}

instantiate Queue<U64, 16> as Queue16 {
  deploy {
    target rv64im;
    budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 128;
    max_effects <= 0;
    max_mem_bytes <= 8192;
    memory_mode private_v1;
  }
}
```
Both `template Name<T, const CAP : U64> { ... }` and `template <T, const CAP : U64> machine Name { ... }` are supported.
- **Compile-time arguments only:** executable expressions, calls, `let`/`if`/`match`, and runtime variables are rejected in type/const arguments.
- **Full capture hygiene:** template-internal `let`/`forall`/`exists`/`sum`/`count` binders are deterministically alpha-renamed (`<name>__hyg_<seq>`) whenever they would collide with caller-side identifiers; free caller references attempting to capture an internal binder are rejected with `CaptureViolation`.
- **Bounded & acyclic expansion:** circular templates (`A -> B -> A`), nesting depth `> 32`, instantiation count `> 64`, and expanded size `> 256 KiB` fail closed.

### 2.3 Refinements & Dependent Bounds
```wrela
type Seat = U64 where self < 64
type Account = U64 where self < accounts
type Matrix<T, const R : U64, const C : U64> = Seq<Seq<T>[C]>[R]
```
Refinement predicates and dependent bounds are checked against lexical scope (compile-time consts, state fields, and earlier parameters only — forward references to later parameters are rejected). Parameter refinements desugar into `dom` constraints; return/state refinements desugar into `ensure`/`invariant` obligations.

### 2.4 Derived Views & Multi-Key Ordered Views
```wrela
view total(k : Key) = sum(e.diff for e in accepted.entries where e.key == k)
view book() = [o for o in orders where o.active] order by (price, arrival) tie order_id_asc
```
Views expand hygienically at use sites with zero runtime storage requirement. Every `order by (...)` expression **requires** an explicit `tie <policy>` (`<field>_asc`, `<field>_desc`, `lexicographic`, `smallest`, `largest`, `unique`, or `any`).

### 2.5 Bounded Comprehensions, Grouping & Relational Algebra
```wrela
ensure result == [b for b in data where b >= threshold]
```
- Sequence comprehensions lower to exact count + prefix-rank subsequence bijection in Canonical v4, strictly preserving **duplicates** and **stable order**.
- Supports `sum(... for x in src [where p] [group by k])`, `count(... for x in src [where p] [group by k])`, and `distinct(xs)`.

### 2.6 Declarative Selection (`best`) & Approximation
```wrela
ensure result == best {
  p : Path
  where connects(p, src, dst)
  minimize (cost(p), hops(p))
  tie lexicographic
  empty None
}
```
- Supports `minimize` and `maximize`, tuple objectives, `tie lexicographic|smallest|largest|unique|any`, and explicit empty outcomes `empty None` or `empty Reject(Code)`.
- **Ambiguous empty objectives are strictly rejected:** any `best { ... }` missing `empty ...` fails expansion.
- Rational approximation clauses such as `ensure feasible(result) && cost(result) <= 11/10 * optimum` normalize rational literals (`11/10` -> `rat(11 / 10)`) and record an `ApproximationBound` obligation in `obligations.json`.

### 2.7 Closed Frames, Conservation, Monotonicity, Assumptions & Releases
- `changes only f1, f2` (closed by default; unknown or duplicate state names are rejected; omitted `changes only` freezes all state fields).
- Post-state `x'` normalizes to `next(x)`.
- `conserve sum(...)` lowers to exact relational equality `next(expr) == old(expr)` (never a reflexive tautology).
- `unique(xs)`, `preserves(P)`, `nondecreasing(e)`, `nonincreasing(e)` lower to explicit Canonical v4 invariants and transition constraints.
- `assume P` lowers to explicit domain premises and is surfaced with `[ASSUMED]` in `obligations.json`.
- `release name on handler when cond reveal expr` lowers directly to Canonical v4 `release`.

---

## 3. Fail-Closed Negative Rejections

| Condition | Error Variant |
|---|---|
| Direct or mutual template cycle (`A -> B -> A`) | `AuthoringError::CircularTemplate` |
| Caller free ref attempting to capture template-internal binder | `AuthoringError::CaptureViolation` |
| Uninstantiated template, type param, or const bound | `AuthoringError::UninstantiatedBound` |
| Executable code / runtime variable in template type/const arg | `AuthoringError::NonConstTemplateArg` |
| Depth `> 32`, instantiations `> 64`, or expanded size `> 256 KiB` | `AuthoringError::RunawayExpansion` |
| `best { ... }` missing explicit `empty` clause | `AuthoringError::AmbiguousEmptyObjective` |
| `order by (...)` missing explicit `tie` policy | `AuthoringError::AmbiguousTiePolicy` |
| Out-of-scope / forward-referenced refinement or unknown `changes only` field | `AuthoringError::ScopeError` |
