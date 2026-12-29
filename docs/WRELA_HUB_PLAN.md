# Wrela Hub: verified publishing, capability authorization and parallel execution

**Integration baseline:** after [TCB separation](TCB_SEPARATION_PLAN.md) Waves 1–6 and [Production Expansion](PRODUCTION_EXPANSION_PLAN.md) G4 (`PX-42`), consume the [Architectural Unification foundation handoff](ARCHITECTURAL_UNIFICATION_PLAN.md#handoff-and-explicit-boundaries) **F5** (`AU-X6`) on `main`. Independent UX and policy design can start earlier. Pin the installation contract at HUB-0. No dependency on the autonomous improvement gates R1–R4 or the optional switch theorem. This is a plan, not an assertion that any service, proof, benchmark or deployment has shipped.

F5 inherits the G4 execution matrix below but may change evidence formats, trusted inputs and activation rules. Use its actual versions and requalified fixtures, not a renamed G4 receipt. Preserve the pinned F5 kernel identity, target cones and runtime. If Hub needs new trusted semantics, stop that dependency and deliver it through a separately reviewed foundation change before resuming.

**Scope:** two ISA families, RV64 and WebAssembly. Ship `wasm_int_v1` and `wasm_simd128`, real host multicore execution and **Level 3 shared immutable inputs with exclusive writes** on a supported self-hosted Wasm runner. `shared_regions_v1` is a memory ABI, not a third ISA or a relaxation of the private ABI. Keep RV64/QEMU and private Wasm/Wasmtime through `wrela-serve-core`, plus the exact host binding qualified by PX-37. The edge uses the private ABI and has its own tests. No native AArch64/x86-64 binaries, general shared mutation, guest thread management, guest atomics, floating-point or relaxed SIMD dependencies.

**Release demonstration:** Team A keeps its private specs and state private, contributes an eligible public optimization under an attenuated worker lease, and publishes only after admission and current authorization. Team B verifies its receipt and log evidence, selects a compatible implementation, and runs the same operation on scalar, SIMD and multicore paths. A self-hosted fleet compatibility preview reuses one immutable public catalog across workers without exposing intermediate or cross-tenant data. An interrupted promotion, a retried job and a revoked coordinator must not create extra publications, effects or authority.

## What Hub delivers

1. **Team-owned repos and layered stores.** A new user receives a Personal Team that can grow without migration. Users may belong to multiple teams. Each repo belongs to one team with all-repo or subset grants. Authorized resolution goes local → that team's private store → public Master CAS. Public lookups must not disclose private names, identifiers or existence.
2. **Curated meaning and open implementations.** The reserved `wrela` Maintainer Team controls official `stdlib`. Other teams may publish named contracts under their own identity. Human authors, compilers and agents may submit competing binaries and `prooflib` modules. Mathematical acceptance checks the exact goal; the authorship of a specification, its usefulness and selection policy are separate.
3. **Deliberate contribution.** `wrela init`, `hub link`, `sync` and `contribute` expose the resolved dependency closure, intended destination, selected profile and proof status. Provide a local dry run and an explicit publication decision. No transparent upload of private drafts.
4. **Human and machine authorization.** WorkOS provides human identity, not authorization. Verified Wrela policy evaluates scoped grants, permission changes, revocation, lease narrowing and attribution. Team Agents and Personal Delegated Agents are first-class principals. Keep provider integration and standard credential validation in separate Tier 2A adapters.
5. **Portable verification, transparent publication and horizontal scale.** Content-addressed bundles, signed append-only publication records, bounded concurrent verifier jobs, compatible candidate archives, and the same admitted application bytes for self-hosted and edge Wasm deployments. No claim that an external service, JIT or storage provider is itself verified by the application theorem.

## F5 execution contract inherited from G4

| Workload | Required implementation and evidence | Where it runs |
|---|---|---|
| `stdlib/auth_cap.wrela` | One exact bounded policy contract; six-kernel-admitted RV64 and scalar `auth_cap.wasm` receipts. Same decision, attribution and required audit effects on identical normalized inputs. | Self-hosted and actual edge Worker for Wasm. No requirement to vectorize one authorization decision. |
| `specs/machines/hub_registry.wrela` | One exact transition contract; RV64 and scalar `hub_registry.wasm`, versioned checkpoints, ordered effects, recovery and summarized views. | Self-hosted owner or Durable Object running Wasm. No concurrent mutation of a single owner. |
| Ordered public candidate-mask batch | Use the admitted `PX-34` integer mask kernel on RV64, scalar Wasm and **`wasm_simd128`**. Same behavior and stable output positions. Require a real Hub lookup path using it, not just a benchmark. | Self-hosted and supported edge hosts. Run a single large batch through the verified `PX-35` split/worker/join plan on a multicore host. |
| Public fleet compatibility preview | Consume the PX-37 matrix receipts with the same public catalog and host masks under private and `shared_regions_v1` plans. Workers share read-only input and have exclusive result rows and scratch. | Required on a supported self-hosted runner. The edge can use the independently admitted private plan where permitted. |
| Verification and sync | Isolated jobs, bounded pool, fair tenant quotas, idempotent job identities, serialized activation per owner. Only the complete required kernel quorum counts for **each** admission. | Capable self-hosted or external verifier hosts. Edge enqueues jobs, never executes arbitrary uploads. |

### Profile selection is not authorization

For each request first resolve the authenticated scope, behavior, deployment constraints and current versioned candidate snapshot. The vectorizable operation is `eligible[i] = (required[i] & available[i]) == required[i]` on public `U32` feature masks. No credentials, secret inputs or cross-tenant private metadata enter this kernel. It is a necessary-condition filter, not a policy decision. No unsupported mask conversion may create a false negative; fall back to the full check for unrepresentable features.

Then validate the full identity, proof, profile, ABI, memory, observation, execution plan, resource budget, authorization and host capability requirements. Compare performance only inside compatible cost models and workload classes. Revalidate relevant epochs before committing a mutation. A stale batch result is never authority. Keep the engine running the **filter** distinct from the destination host running the **selected artifact**.

- Select using real engine capability evidence and exact admitted bytes. A SIMD-disabled host may use a separately admitted compatible scalar receipt only when the request, deployment and lease allow it. A SIMD-only request or a profile-pinned lease fails rather than widening. Never relabel a binary or skip checking a receipt. A failure after dispatch is not license to run a second side-effecting implementation.
- Require at least one live supported SIMD host. Run the scalar profile even there as an oracle. On Cloudflare test the actual deployment and record availability; if unsupported, demonstrate the explicit scalar policy and a strict-profile refusal, not simulated SIMD support. Prove observations at the declared model level only. SIMD is not evidence of constant-time host execution.
- `BehaviorId` binds meaning, not target, representation, prooflib version or worker count. `DeployId` binds normalized requested constraints. `TargetId` binds architecture, features, encoding, ABI, layouts and observation/cost versions. `ExecutionPlanId` binds the serial case or checked split/worker/join composition, allowed worker range, component receipts and any region/ownership proof closure. `TargetId` distinguishes private and shared ABIs even at identical SIMD width. Actual worker count, snapshot generation, memory mode, dispatch reason, engine and `runtime_id` are execution evidence. Preserve the F5 wire definitions, including the distinction between structural realization identity and the full plan and proof choices bound in evidence. No Hub-only reinterpretation.

### What multicore means

At the historical `35006e0` baseline, compiler jobs, TCP threads, RV64 atomics and memory-order events exist, but the TCP runtime serializes `process_event` under one mutex. These do not establish parallel verified application execution. Hub consumes the **delivered** PX-35 through PX-37 interfaces and tests them again under real Hub workloads.

1. **Independent work:** parallelize independent pure policy evaluations, verified requests and admission jobs across bounded isolated workers. Do not execute partial quorums or lower kernel counts under pressure. Charge nested CPU work, memory and retries to the initiating principal and team. Cap queues, enforce fairness/backpressure, and prevent one tenant monopolizing all workers.
2. **Independent state:** assign one authoritative writer per team or frontier partition. Independent owners proceed on different CPUs; one hot key remains ordered. State/effect domains must be disjoint or coordinated through the explicit publication protocol below. Fence ownership handoff by epoch and sequence. Never take multiple unsynchronized copies of one mutable registry.
3. **One request on many CPUs:** partition a large public eligibility batch into exact disjoint index ranges using the admitted plan. The Level 2 baseline uses isolated workers with private memory and verified ordered gather. Level 3 is a separate plan for the eligible public matrix below. Check input snapshot, plan, request, range and attempt identity, complete coverage and one accepted output per range. No partial replies, publication or other effects from chunks. Retry only bounded pure work. Test the SIMD-per-worker and scalar-per-worker cases.
4. **Configuration:** expose the F5 `--workers 1|N|auto` contract on self-hosted serving, with a separate capped `--admission-jobs` pool. Report requested, effective and actual counts, resource limits and queue status. Keep an admitted one-worker mode. Reject an unsatisfiable hard minimum. Worker count and scheduling are never part of the user's mathematical behavior.
5. **Edge:** use concurrent requests, distinct Durable Objects and external verifier workers. Do not assume `SharedArrayBuffer`, Web Workers, arbitrary process launch, a physical core count, or concurrent mutation of a Durable Object. Provider concurrency and measured self-hosted CPU overlap are different evidence.

### Level 3 · Fleet compatibility preview

**Real product path:** given a versioned catalog of public candidate requirements and a bounded batch of public host feature masks, show which candidates merit a full compatibility check per host. Compute row `h`, column `j` as `(required[j] & available[h]) == required[j]`. Several workers read the same catalog simultaneously but own different complete host rows. Compare with repeated ordinary single-host lookups in stable order. Always run full target, policy and receipt checks after the prefilter; a preview neither authorizes installation nor promotes an artifact.

- **Admission and isolation:** consume the F5 `shared_regions_v1` receipts and pinned driver as-is, including checked ownership and join. Do not implement a new memory manager, guest imports or synchronization in the Hub gateway. One same-tenant public invocation per backing. No identity material, private hardware inventories, grants, private identifiers, unpublished candidates, verifier job inputs, registry state, checkpoints, effects or secrets. A user-supplied inventory is private by default. Only explicitly public inputs may opt into this path. Never coalesce tenants to increase utilization.
- **Lifetime:** pin the public catalog revision and immutable request generation before fan-out. The F5 runner ensures input freeze, disjoint output and scratch, writer quiescence and complete ordered join. Do not stream unjoined rows. A failed or cancelled generation publishes nothing; no recycling until all writers are stopped. Discard stale completions, invalidate outdated previews and recheck the current authorized snapshot before any action. Any retry uses a fresh generation with normal quota and admission checks.
- **Compatibility:** expose F5 `--memory-mode auto|private|shared_regions_v1` alongside worker and profile controls. Select only an admitted plan allowed by the deployment, scope and actual host. Unsupported or ineligible requests in auto mode may choose a separately admitted private plan **before dispatch**, subject to its own data policy. Fail a strict shared requirement, never silently widen a pinned lease or reinterpret a private module. The mode concerns the machine performing the preview, not the destination being evaluated. No Level 3 dependency on Cloudflare.
- **Evidence:** bind the exact memory ABI, region-proof and component closure through bundle, receipt, compatibility index and transparency record. Check the host binding at activation. Report requested/selected mode, worker count, aggregate backing/copy bytes, profile and reason. Never include live memory handles, addresses, raw buffers or private inventory in logs, portable identities, public responses or transparency entries.

## Authorization and effect semantics

### Principals, scope and provenance

- WorkOS handles Passkeys, social login, enterprise SAML/OIDC SSO, MFA, directory sync/SCIM and optional fresh Step-Up Passkeys. Use established libraries for identity, Ed25519 proof-of-possession/DPoP and provider checks; no custom password or cryptographic implementation. Normalize validated claims, audience, freshness, proof binding and replay status outside the policy binary. List those validation and clock assumptions. No private keys in guest inputs, public bundles, logs or telemetry.
- `Membership(user, team, role, repo_scope)` intersects the team's role policy, repo scope and every link's restrictions. Bind team, repo set, actions, optional `BehaviorId`, allowed targets/profiles/plans and memory modes, compute budget, expiry, step-up and actor identity. Bound chain length and collection sizes in the public contract. Deny malformed, unknown, exhausted, ambiguous or out-of-domain authority, never silently truncate.
- **Personal Delegated Agent:** a bounded lease by default; the user may explicitly grant equality with their current scope. Always record `user (via agent)` and the complete Principal → Coordinator → Worker chain. **Team Agent:** team-owned CI, service or device principal with editable defaults and repo overrides; use OIDC workload identity (GCP, GitHub Actions, Kubernetes) or registered Ed25519 keys, not static bearer PATs. Either mode may narrow child leases offline to a repo, behavior, compatible execution scope, short lifetime and worker key. Offline issuance does not imply offline knowledge of current revocation.
- A public contributor receives rate-limited `contribute:public` authority only. Only the reserved maintainer team, including explicitly authorized agents, can publish official `stdlib`. Model optional fresh step-up or M-of-N distinct authorized owners for sensitive changes, including visibility, deletion and official freezes. Apply the configured rule at commit, not only when work enters a queue.

### Contract obligations

| Law | Required result |
|---|---|
| `no_escalation` | Child permissions never exceed current root rights and all valid ancestor grants; quota splitting does not multiply the budget. |
| `stdlib_owner_only` | Only the reserved team with current required evidence can authorize official publication. Competing binaries and lemmas do not gain editorial rights. |
| `actor_provenance_preserved` | Immutable actor and represented-principal fields survive delegation, retries, audit and publication. |
| `no_private_leak_to_master` | Reject unknown or private transitive dependencies in a public contribution. State the scope: a public dependency closure does not prove arbitrary submitted bytes contain no private content. |
| `valid_at_commit` | Check current scopes, expiry, remaining quota, revocation, step-up and snapshot revision when an operation becomes authoritative. No stale positive decisions after a revocation linearizes. |
| `DeclassifyingNI` | Explicit public decision and permitted audit projection; prove paired-run obligations on the declared model where applicable. No blanket timing claim for provider, transport, signature libraries or JIT. |

Use `stdlib/time.wrela` and the F5 sample/epoch policy. Never compare raw monotonic samples across machines or boots. Use one authoritative time domain for lease decisions, explicit time/uncertainty assumptions for edge validation, and revalidation after clock discontinuity. Deny time-sensitive operations when freshness cannot be established. Revoking an ancestor is one authoritative update without a descendant walk; validating a chain may cost up to its bounded depth and require fresh state. Do not promise globally instantaneous offline revocation.

Specify `accept iff`, unchanged-by-default frames, rejection with no business effects, balances of reserved/spent/released quota, and exact visible effect ordering. Keep separate audit events for denied requests outside the rejected business transition. Derived membership, eligible candidates and leaderboards are views, not required storage algorithms. Distinguish safety from liveness under external assumptions; bounded replay can leave an eventuality pending.

## Bundle, transparency and publication contract

1. **Versioned portable data.** A `.wrela-bundle` carries canonical source, authorized authored provenance, checked elaboration/import evidence, behavior/deploy TLVs, exact challenge, selected evidence root and complete required forward closure, residual premises, proof exports, proof sources as required, typed `SpecStdlibManifest` and `ProoflibManifest` closure, target and execution-plan descriptors, component receipts, exact binaries and bounds. Bind the F5 quorum, sandbox status, `core_kernel_id` and transitive `target_cone_id`, including trusted definitions reached through prooflib. Keep activation state, search transcripts, telemetry, private checkpoints, keys and secret regions out of bundles. A published tool or lemma transfers neither trust policy nor activation authority. Legacy proof heads are never treated as curated packages.
2. **Privacy before network.** `verify_public_cone_only` resolves the entire typed closure locally. Fail closed on missing provenance, private symbols, repo identifiers, hidden dependencies or unmanifested inputs. Show a dry-run diff of exactly the bytes and metadata to publish. Remove non-semantic paths/comments before binding or rebuild and re-admit changed objects; never mutate signed or admitted bytes while reusing old evidence. Default to explicit opt-in; `--auto-public-only` is restricted to eligible, preauthorized, independently public inputs. No private lookup may leak through a public miss or error.
3. **Evidence levels.** Quarantine all fetched material outside `.cas/`. Verify immutable content, provenance, signed inclusion, consistency with a pinned checkpoint, receipt-to-artifact binding and compatibility. An M-of-N publication attestation is not a local six-kernel check. Use only F5-approved admission/import paths for verified installation. If there is no accepted receipt-import rule, require local admission before installation; `--verify-local` always forces that check. An inclusion-only client can inspect and cache evidence outside CAS but cannot bypass the runtime. Keep `[PROVED]` for the precise checked theorem.
4. **Transparency.** `wrela-tlog` commits a canonical versioned leaf covering publication intent, receipt digest, behavior/deploy, target/profile/memory, execution-plan closure, trusted identities, binary digest, ABI, cost and public provenance. Use standard Merkle inclusion and consistency evidence and independently authorized M-of-N signed checkpoints. Compare witnessed checkpoints to detect conflicts; a single inclusion proof cannot rule out all split views. Never publish private team identifiers or private leaves as public provenance.
5. **Publication protocol.** Deduplicate by stable submission ID plus content digest. Reserve quota and record intent; isolate verification; stage an immutable result; recheck authorization and snapshot at the owning authority; atomically commit a durable decision and outbox or reject. Emit idempotent public events with sequence and ownership epoch. The frontier and log consume committed decisions in order, deduplicate retries and expose a candidate as installable only after matching log evidence and final compatibility checks. A revocation before the decision prevents it; a later revocation does not retroactively rewrite history. If policy promises cancellation until public visibility, require a fresh owner decision at that boundary. Test every crash cut. Never assume a transaction spanning independent stores or Durable Objects.
6. **Economics are not correctness.** Before expensive verification apply bounded parsing, abuse limits, per-principal quotas, and cheap provisional novelty/Pareto or MDL checks. Never trust claimed speed, quota cost or proof validity. Recompute after verification; compare candidates within compatible niches. Preserve older valid receipts across re-ranking or prooflib updates. Do not allow a faster incompatible binary to replace a working installation.

## Execution and review policy

Follow `AGENTS.md`. During Greenfield TCB mode, one independent adversarial review round per PR checks real bugs, boundaries and every acceptance criterion against the code-ready SHA. Fix and rerun the gates without repeated review loops or human review pauses. Restore the repository's stricter rules when the operator changes policy. A launch-readiness report never changes that policy or authorizes a public launch.

- No Hub changes to Tier 0A, Tier 0B semantics or Tier 1. Keep `WrelaCore` independent of targets and CI. Preserve all trusted Lean restrictions, the three-axiom allowlist, zero-unsafe/zero-dependency/no-`build.rs` rules for Tier 0/1 Rust, content-authenticated build manifests and the verified-adjacent, cleared-environment admission invocation. Never use private signing material in untrusted jobs.
- Hub binaries, CLI adapters, web front ends and provider integrations are Tier 2A, not part of the admission or runtime proof. Public flags, stable JSON and errors cannot depend on a checkout, test scripts or local paths. Repo-only checks are Tier 2B. `cas_seed/hub/` and submissions are untrusted. Only admitted artifacts in `.cas/`. Isolate untrusted work under `.scratch/`, clean up on exit, and never write host files into formerly untrusted writable paths. Require real `bwrap` with seccomp for untrusted Lean and executable work; a container alone is not a substitute. Preserve durable ordering, capability checks and `0600` secret isolation. No shipping secret words in responses, diagnostics, replay or sidecars.
- **Protect the actual hash boundary.** On `35006e0`, `tcb/wrela-admit/src/kernel_id.rs` includes root `Cargo.toml`, `Cargo.lock`, CLI and other crate manifests, grammar and Lake inputs in `FIXED_TCB_FILES`. Checking only `lean/core/` would miss changes. Pin the F5 input map and verify every PR against it. Do not register Hub crates in the hashed root manifests or weaken the hash. Use a self-contained Tier 2A Cargo workspace at `tooling/wrela-hub/` with its own manifest and lockfile. Paths such as `crates/wrela-auth/` below are relative to it. Integrate the installed Hub CLI through a narrow adjacent subcommand interface in `tooling/wrela-cli/src/` without changing its manifest. No cross-workspace Cargo dependency required. Check both workspaces in CI and the dependency firewall.
- All heavy builds, tests, proofs, DST, cloud tooling and benchmarks run from `wrela-dev-heavy` using `wrela-gcp-exec --name hub-<id> -- ...` and `scripts/run_guarded.sh`. Local work is Git, edits, reads and lightweight checks. Refresh the remote base cache at wave barriers. Preserve readable formatting; record LOC as telemetry, not caps. No mocks in suites claiming real execution.
- Run the following on the remote checkout for every PR, plus its named gates. Add new tests to CI with their owner; use the appropriate affected pillar/registered suite until full integration. Run the full clean suite at wave barriers. The root and Hub lockfiles must be independently reproducible.

```sh
cargo fmt --check
bash scripts/run_guarded.sh cargo clippy --locked --workspace --all-targets -- -D warnings
bash scripts/run_guarded.sh cargo test --locked --workspace
bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI
cargo fmt --manifest-path tooling/wrela-hub/Cargo.toml --all --check
bash scripts/run_guarded.sh cargo clippy --manifest-path tooling/wrela-hub/Cargo.toml --locked --workspace --all-targets -- -D warnings
bash scripts/run_guarded.sh cargo test --manifest-path tooling/wrela-hub/Cargo.toml --locked --workspace
python3 scripts/check_tcb_boundaries.py --strict
python3 scripts/check_tcb_boundaries.py --self-test
bash scripts/run_guarded.sh ./verify.sh --suite all --jobs 3
```

## Delivery graph

Fourteen work packages retaining all eleven original `HUB-*` identifiers. `HUB-0` establishes the F5 interface; `HUB-2D` integrates SIMD and multicore; `HUB-2E` adds Level 3 to public fleet previews. These are dependency boundaries rather than a claim that every change in a wave is file-disjoint. Serialize shared schema, workspace, lockfile, CI and CLI changes. Stage additions in buildable PRs. Register every new security or semantic rule with an intended negative case at its real boundary.

```text
F5 -> HUB-0
      HUB-1A and HUB-1B -> HUB-1C
      HUB-2A -> HUB-2B, HUB-2C and HUB-2D -> HUB-2E
      HUB-3A, HUB-3B and HUB-3D -> HUB-3C
      HUB-4 -> operator readiness decision
```

Every wave inherits all gates from the preceding wave. Live checks use actual admitted artifacts and exact inputs. Capture the F5 baseline, current SHA, dependencies, measured bounds, commands and evidence in `.audit/wrela-hub.tsv`. An unavailable provider or hardware prerequisite means **blocked/unverified**, not passed. The offline suite must be independently runnable without cloud credentials. Real-host release evidence is a separate mandatory gate for each advertised host.

## Wave 0 — contract handoff

### HUB-0 · Pin F5 and establish independent build and CI

**Depends on:** Architectural Unification F5 (`AU-X6`). **Owners:** `tooling/wrela-hub/` build configuration, shared wire fixtures, `scripts/` and `verify.sh`.

- [ ] Pin the F5 manifest digest, SHA, fixed trusted inputs, full kernel/target/runtime identities, supported ABI matrix, import policy and component/parallel receipt vectors. Record the exact profiles, allowed concurrency and CLI/JSON contract. Require the PX-37 runner, layout evidence and admitted matrix fixtures. Test scalar, SIMD, one-worker, multi-worker, private, shared and deliberately incompatible fixtures before service work. Exercise F5 portable closure, residual and local re-admission vectors. Reject an omitted premise, stale identity or G4-only record passed off as F5. Require a checked migration or fresh admission for legacy data. Verify this path with mining disabled.
- [ ] Initialize the independent workspace and CI. Check root manifests/locks remain unchanged, both dependency graphs are covered and public binaries can run outside the checkout. Reject trusted-input drift and unverified imports. Register the `hub` suite incrementally; no success via empty placeholders.
- [ ] Probe CPU allocation, actual worker isolation, pinned engines, optional hardware and staging access. Freeze measurement data sizes, fair quotas, baseline latency/throughput and supported targets. Confirm the exact verified CLI call path; no shell or PATH resolution of the admission binary. Stop on missing F5 functionality rather than patching the TCB inside Hub.

## Wave 1 — verified policy, bundles and admission

### HUB-1A · Capability policy and identity adapters

**Depends on:** HUB-0. **Owners:** `stdlib/auth_cap.wrela`, official versioned manifest entry, `cas_seed/hub/auth_cap/`, `crates/wrela-auth/`.

- [ ] Define typed principals, membership, repo scopes, team agent policies, lease chains, quota and revision snapshots, revocations, normalized evidence and explicit accept/reject outputs. Certify authored source and pinned imports with the F5 checker. Compile the policy via shared WrelaIR to RV64 and scalar Wasm for the exact same behavior. Prove the authorization laws and name every external validation assumption. Require a non-degenerate reachable grant and rejection for each relevant class.
- [ ] Use standard identity adapters for WorkOS, provider token exchange, registered Ed25519 keys, possession binding and offline attenuation. Exercise full-parity personal delegation and team defaults with repo overrides. Authenticate each request and reauthorize mutations against current owner state.
- [ ] **Live:** run `cas_seed/hub/auth_cap/verify_auth_cap.py` and real clean-store admissions. Compare RV64, isolated Wasmtime and V8 decisions. Check scope widening, unauthorized official publication, stripped attribution, wrong repo, wrong execution plan, replay, expired/invalid time, revoked ancestor and unmet quorum. Distinguish rejected proof submissions from denied requests. Measure 1,000+ decisions per profile, separating identity-provider and policy time.

### HUB-1B · Portable bundles, privacy and overlay CAS

**Depends on:** HUB-0. **Owners:** `crates/wrela-cas-sync/` and versioned bundle fixtures.

- [ ] Implement deterministic bundles and overlay resolution over disk, authenticated HTTP and R2. Check declared sizes, canonical encodings, typed DAG closure, identities, installation eligibility, privacy and signature-preserving exports. Only use approved install/activation APIs. Keep registry data, remote caches and rejected submissions outside the verified store.
- [ ] **Live:** export real UTF-8 and scalar/SIMD batch receipts including parallel components, both matrix memory modes and region-proof references. Reject missing ownership evidence, a swapped memory ABI or a shared plan posing as private. Import into a clean independent environment, verify and execute through F5. Include a private app, private/public hybrid, missing proof dependency, replaced component, altered target, incompatible ABI and corrupt byte. Verify public-only dry runs send no network data. Measure reproducibility and export/privacy/import cost for a ten-object fixture.

### HUB-1C · Transparency and bounded verifier workers

**Depends on:** HUB-1A, HUB-1B. **Owners:** `crates/wrela-tlog/`, `crates/wrela-hub-worker/`, worker isolation and capacity tests.

- [ ] Implement standard append-only Merkle inclusion/consistency and checkpoint witness validation. Bind the exact receipt including the plan. Use pluggable queues (local HTTP and Cloudflare Queues), a bounded admission pool, per-principal/tenant reservations, cheap provisional filters, deduplication and measured usage accounting. Verify every eligible submission with the complete real six-kernel gate before publication.
- [ ] Use disposable unprivileged jobs with CPU/memory/time caps, staged input quarantine and mandatory sandbox. Re-probe `unshare`, cgroups, `bwrap`, seccomp and optional KVM/Firecracker or gVisor support. Earlier VM probes found no KVM, Firecracker or `runsc`; do not claim those paths without live checks. When a container environment cannot enforce the required policy, route to a qualified external worker or refuse the job.
- [ ] **Live:** submit two independent real admissions concurrently, a duplicate, a quota-exhausted job and a dominated fixture. Confirm concurrency, complete per-job receipts, no duplicate charge/publication, bounded pressure and prefilter-only rejection where expected. Validate a witnessed record from a clean independent client, reject missing quorum, incompatible leaf or stale checkpoint, and detect a conflicting checkpoint when compared with a witness. Time verification separately from transfer, local proof and activation.

## Wave 2 — self-hosted service and parallel implementation

### HUB-2A · Registry, durable state and gateway

**Depends on:** HUB-1A, HUB-1B, HUB-1C. **Owners:** `specs/machines/hub_registry.wrela`, `cas_seed/hub/registry/`, `crates/wrela-hub-server/`.

- [ ] Define teams, membership and grant revisions, repo ownership, private heads, versioned package manifests, behavior-indexed compatible candidate sets, revocation, quota, intent and outbox contracts. Use logical views and bounded updates rather than forcing a storage layout. Prove atomic frames, idempotence, authorized publication, recovery and snapshot equivalence. Explicitly define which participant owns each decision.
- [ ] Run `cas_seed/hub/registry/verify_hub_registry.py`; admit RV64 and scalar Wasm. Verify canonical state exchange both ways, including nonempty pending work. The gateway mediates WorkOS, OIDC, registered keys, grant evaluation, scoped downloads, staged uploads, queue dispatch, commit and checkpoints. The registry validates current authority at commit even for previously queued work.
- [ ] **Live:** run the gateway, both verified programs, worker and log on loopback. Provision Personal and shared Teams, two repos, subset access and a Team Agent. Publish through an attenuated worker, check exact provenance, race a revocation and retry after a crash. Compare private state using authorized projections only; exercise a large archive without full per-request reserialization. Record cold start, authorized-read p99 and durable bytes per update.

### HUB-2B · Human and agent CLI

**Depends on:** HUB-2A. **Owners:** `crates/wrela-hub-cli/`, `tooling/wrela-cli/src/` dispatch, CLI integration tests. No changes to hashed manifests.

- [ ] Deliver `wrela login`, `init`, `hub link --team`, `lease mint`, `lease attenuate`, `sync` and `contribute` for interactive and headless use. Preserve `wrela.toml` private overlay configuration, explicit full parity, scoped worker leases, public-only opt-in, dry runs and `--verify-local`. Provide unambiguous target/profile/plan pins, no implicit broadening of `--arch`, and clear fallback rules.
- [ ] **Live:** run the installed CLI outside the checkout against the real service. Verify stable `--json` output distinguishes source certification, admission, log verification, installation and execution. Display selected target/profile, plan, memory mode, worker policy and incompatibility reasons. Test a strict memory-mode lease and stable private fallback diagnostics. Test a strict SIMD pin on a scalar-only engine, expired worker grant and a denied hybrid contribution. Measure offline lease attenuation and contribution preview.

### HUB-2C · Hub web application

**Depends on:** HUB-2A. **Owners:** `tooling/wrela-hub/web/`.

- [ ] Provide WorkOS sign-in and optional step-up, team/repo grants, Team Agent defaults, official package and prooflib browsers, branching provenance with honest acting-for labels, one-click revocation, quota and execution evidence. Display compatible Pareto groups discovered from receipts. Label scalar/SIMD as profiles of one ISA; show worker range and memory mode separately from measured capacity. A preview must distinguish preliminary matches from installable candidates.
- [ ] **Live:** build, typecheck and run component tests. Exercise the live loopback API, both ISA families, three implementation variants for the batch operation, independent cost models, rejection reasons and a three-hop delegation. Revoke a coordinator and verify denial on the next authoritative check. Show pending work and stale state honestly. Record gzipped size and initial render time. Real WorkOS and physical Passkey evidence is a release check, not inferred from local keys.

### HUB-2D · Production SIMD lookup and multicore pool

**Depends on:** HUB-2A. **Owners:** `crates/wrela-hub-server/` lookup and execution integration, `crates/wrela-hub-worker/` quotas, `crates/wrela-hub-tests/` load fixtures. Consume PX-34 through PX-36; no new trusted runner.

- [ ] Route a real public candidate query to the verified ordered mask operation using RV64, `wasm_int_v1` and `wasm_simd128`. Use full checks for surviving rows. Use the F5 multicore coordinator for a single large query and separate owners for independent team workloads. Reject inconsistent component identities, duplicate ranges, stale snapshots and unauthorized plan substitutions. Verify the coordinator's plan receipt, not just worker hashes.
- [ ] **Live:** compare the actual returned candidate set, stable order and selected receipt to the unfiltered reference on an empty, short, odd, lane-aligned and large batch, including false positives at the mask layer. Exercise masked-off SIMD support, a mandatory-profile refusal, one-worker execution, uneven partitions, a missing chunk, killed worker, bounded retry and failover. Require CPU and vector-path evidence from the measurement matrix. Never use the prefilter to grant permission.
- [ ] Check the proved per-owner ordering contract under parallel load; test independent progress, hot-key contention, migration, cancellation, exhausted queues, fairness and quotas with two teams. Compare committed state, pending work and effects, not the order in which unrelated tasks finished. Keep confidential decisions out of the public batch.

### HUB-2E · Shared-input fleet compatibility preview

**Depends on:** HUB-2B, HUB-2C, HUB-2D and the F5 requalification of the PX-37 handoff. **Owners:** `crates/wrela-hub-server/`, `crates/wrela-hub-cli/`, `web/` and `crates/wrela-hub-tests/`. Consume F5 without modifying trusted code.

- [ ] Deliver the public matrix preview through the self-hosted API, CLI and UI. Use one authorized public catalog snapshot and multiple public host masks per request. Validate the plan, caller scope, data classification, resource ceilings and host capabilities before allocation. Show selection evidence and stable host-major results only after a successful join. Compare final authorized candidates against full independent checks.
- [ ] **Live:** run the shared-region matrix below against the real service. Include a non-vector-aligned catalog, uneven row assignments, fewer rows than workers, cancellation, stale completion, changed catalog, exhausted quota and lost worker. No stale or partial output or effect. Reject an unknown region proof, wrong ABI, forbidden private input and mixed-tenant batch. Confirm strict refusal on an unsupported driver and permitted private selection before dispatch.
- [ ] Verify each tenant's memory accounting includes the actual backing, scratch, output and adapter costs. Test concurrent requests from two tenants on the same host; require distinct backing lifetimes with no reuse before quiescence. Record copy/backing evidence and cost relative to the private plans; report the crossover, not an assumed speedup.

## Wave 3 — deployment, recovery and release evidence

### HUB-3A · Federation and end-to-end policy checks

**Depends on:** HUB-2A, HUB-2B, HUB-2C, HUB-2D, HUB-2E. **Owners:** `crates/wrela-hub-tests/` federation and authorization integration suite.

- [ ] Boot the actual self-hosted stack and CLI with two isolated private repos and Master CAS. Contribute an admitted SIMD implementation of the public mask behavior from Team A after a local dry run. Demonstrate admission into the matching compatibility niche, witnessed inclusion, independent Team B verification, installation and execution. Retain a scalar artifact for a permitted unsupported-host selection. Transfer and verify both matrix plans; confirm sharing authority, process handles and request data never travel with a portable proof. Exercise an official package update separately from binary publication.
- [ ] **Live:** run `federation_e2e` and `adversarial_auth`. Cover unauthorized editorial action, cross-repo read, parent-scope violation, missing actor history, invalid possession evidence, revoked descendant, private dependency, unverified bundle, wrong plan/profile and duplicate completion. Verify exact denial reasons and absence of unintended effects. Measure full federation, log verification, download, installation and first execution separately. No Pi or native ARM runner dependency.

### HUB-3B · Deterministic cluster simulation and crash tests

**Depends on:** HUB-2A, HUB-2B, HUB-2C, HUB-2D, HUB-2E. **Owners:** `tooling/wrela-dst/tests/hub_dst_tests.rs`, `crates/wrela-hub-tests/` replay harness. Use the public process interface, not a new dependency in the hashed DST manifest.

- [ ] Run actual verified policy and registry programs in RV64 and scalar Wasm configurations, with SIMD batch lookup and the multicore plan enabled and disabled. Simulate at least 1,000 ticks per configuration. Inject clock stalls/regression, changed epochs, authority changes while queued, partial persistence, duplicate deliveries, stale state owners, out-of-order joins, saturated admission workers stale region generations, cancellation during a shared join and inconsistent witnessed checkpoints. Compare private and shared matrix outputs on the same snapshots; DST cannot substitute for live backing and CPU evidence.
- [ ] **Live:** require named per-program execution counts, no unexpected safety violations and repeatable trace digests for the **same** seed and controlled schedule. Across valid schedules compare contract-visible outcomes for fixed inputs or allowed histories, not raw PCs, wall times or thread order. Report assumption failures, violations and pending liveness separately. Include a labeled invalid external history and witnessed conflict that are detected without ever installing an unverified binary. Measure wall time and monitor state.

### HUB-3D · Cloudflare deployment and actual-host parity

**Depends on:** HUB-2A, HUB-2B, HUB-2C, HUB-2D, HUB-2E. **Owners:** `tooling/wrela-hub/cf/` Worker, Durable Object bindings, storage/queue adapters and deployment configuration.

- [ ] Package actual admitted `auth_cap.wasm`, `hub_registry.wasm` and the scalar/SIMD mask variants as immutable preverified build assets. Check their digests against pinned release metadata. Treat the Worker/V8 memory and frame binding as distinct from the Linux runner. Validate normalized claims externally and invoke the verified policy for each protected action. Isolate request memory and tenant state; never load arbitrary submitted modules into a Worker.
- [ ] Use `TeamRegistryDO` for team authority and private heads, `BehaviorFrontierDO` for compatible public candidate groups, and `TransparencyLogDO` for ordered checkpoints from external witnesses. Maintain per-owner transactional SQLite state, durable outboxes, version checks across asynchronous calls, and idempotent recovery. Immutable R2 blobs do not imply publication. Use Cloudflare Queues with bounded retries and the same job identity as the self-hosted worker. Use a capable external verifier unless container isolation is demonstrated.
- [ ] **Local:** typecheck and build, run local V8/Miniflare integration with actual admitted bytes and explicit emulation labels. Compare decisions, state projections, checkpoints, ordered effects, scalar and SIMD lookup with self-hosted Wasmtime and RV64. Test engine feature detection and denied downgrade. Local tests are not Cloudflare deployment evidence.
- [ ] **Live staging:** require the private ABI and test that a shared-only pin fails closed; compare the admitted private matrix result with the self-hosted shared reference. On an authorized staging tenant check real Worker module loading, SIMD support, transport, SQLite recovery, R2 access boundaries, queue retries and committed publication. Run independent teams concurrently and a contended single team. Record actual supported profiles, provider limits, cold/warm timings and concurrency. Use mandatory scalar coverage and live SIMD if available; otherwise publish the incompatibility and test strict refusal. Do not claim physical cores, Wasm threads, kernel verification on the edge or native timing guarantees.

### HUB-3C · Freeze audit after integration evidence

**Depends on:** HUB-3A, HUB-3B, HUB-3D. **Owners:** `scripts/verify_v1_freeze.py`, release evidence schemas and audit tests. The ID is retained; the audit now follows the deployment tests.

- [ ] Verify every F5 kernel input, trusted cone, runtime identity and default against the recorded baseline. Audit `scripts/audit_tcb_defs.py --tier core`, proof assertions, package manifests, receipt and plan closure, issuer and witness evidence, profile support, multicore isolation, PX-37 loader and region evidence, HUB-2E lifetime and memory measurements, both workspaces and public/private separation. No bypass through a renamed manifest, plugin or unverifiable host.
- [ ] **Live:** `python3 scripts/verify_v1_freeze.py --self-test` rejects missing evidence, changed root lockfile, modified core, invalid quorum, profile substitution, missing shared-region evidence and incomplete worker plans. `--json` emits reproducible `wrela-core-v1.0-freeze.json` for a fixed set of inputs, with measured evidence referenced by digest. Separate a passing offline check from release readiness. Fail the release check when any required provider or deployment evidence is missing. Measure three-run median. Do not tag or transition out of greenfield automatically.

## Wave 4 — release integration

### HUB-4 · Clean CI, support matrix and operator handoff

**Depends on:** HUB-3C. **Owners:** `verify.sh`, `scripts/` boundary checks, `docs/{WRELA_HUB,AUTH_CAPABILITIES}.md`, `AGENTS.md`, `.audit/wrela-hub.tsv`. No hashed Cargo or Lake edits.

- [ ] Run both workspace gates and enforce zero Hub dependencies from trusted tiers. Run full offline `./verify.sh --suite hub --jobs 3` and `./verify.sh --suite all --jobs 3` from a clean checkout and store. Include real admission, log, federation, multicore/SIMD, shared-region preview, replay, self-hosted and local V8 suites. Re-run the freeze audit on the final SHA. Do not mark a missing required test green. Verify clean upgrade and recovery from a legacy library store.
- [ ] **Live release:** verify authorized WorkOS/OIDC and physical Step-Up Passkey flows on actual providers and supported browsers, the cloud staging evidence, actual engine/worker limits, quota fairness, signed release manifest and rollback procedures. Document unsupported hosts and test denial paths. No public third-party permanence or `wrela-core v1.0` declaration until the separate operator decision.
- [ ] Publish deployment guides for self-hosted and Cloudflare, profile/plan selection, proof scope, offline sync, source and bundle privacy, worker sizing, shared-mode eligibility, fallback and memory accounting, backup/recovery, revocation semantics and incident handling. Record gate results, zero unexpected failures, resource use, unresolved assumptions and exact changes from F5.

## Measurement and release criteria

**Required gates:** same-authority controls, no private data in public submissions, exact artifact binding, no skipped checks, no lost or extra committed effects, logged conflict detection under declared witness assumptions, valid recovery, supported scalar and SIMD operation, real host CPU overlap, verified Level 3 isolation and single-backing evidence, unchanged trusted identities and full-suite peak RSS at most 10 GiB at three jobs. Preserve stricter existing gates. A negative case passes only at its intended boundary.

### Performance matrix

| Controlled self-hosted experiment | Measurements and acceptance |
|---|---|
| Same public batch on scalar and SIMD Wasm × 1, 2 and, when allocated, 4 workers; RV64 at 1 and 2 | Match inputs, work and projected results. Show actual vector instructions exercised in the admitted path, correct tails and exact serial/parallel equality. Report SIMD vs scalar at fixed worker count and multicore vs one worker at fixed profile. |
| One frozen public catalog × multiple host masks, scalar and SIMD, private versus `shared_regions_v1` at 1, 2 and, when available, 4 workers | Keep input, total output and query fixed. Require at least two simultaneous workers reading the same catalog backing and writing disjoint rows. Verify one catalog allocation, no per-worker catalog copies, exact ordered outputs and unchanged final compatibility decisions. Check driver allocation/copy counters against host memory evidence; report staging, scratch, output, padding, synchronization, proportional memory where available and throughput. Summed RSS alone is not proof. Never count sharing across tenants or unjoined partial results as savings. |
| One large split request, independent requests, disjoint team owners and one hot owner | Require sustained overlapping application work on distinct allocated CPUs for the first three, with aggregate worker CPU seconds exceeding elapsed seconds in a CPU-bound interval. Record process IDs, allocation, active count and CPU measurements excluding build, admission, JIT warm-up and idle time. The last case stays serialized. Distinguish vCPUs from physical cores. |
| Multiple admissions, nested verifier threads and competing tenants | Record per-tenant queue delay, CPU seconds, RSS, quotas, cancellations, retries and complete kernel counts. Demonstrate real overlap, bounded saturation and progress for the second tenant. Admission concurrency cannot substitute for service multicore evidence. |
| Edge and self-hosted end-to-end | Compare same authorized behavior, not raw machine cost. Record host, version, selection, cold starts, warm median, p95, p99, throughput, deadline misses, transfer and persistence separately. Edge concurrency is not host CPU evidence. |

Use at least ten warmed runs for tooling microbenchmarks, five cold runs for build/admission and at least 1,000 measured operations for p99 claims. Keep workload size, machine allocation, seeds and cache state reproducible. Publish raw measurements and effective plan/profile. Do not assume more workers or SIMD always help; use measured crossover points for defaults and retain a one-worker path.

**Initial performance targets, calibrated at HUB-0:** 50 ms for independent log evidence verification alone, 100 ms for preliminary prefilter rejection or ten-object export/privacy scan, 15 ms median for offline lease narrowing, 100 ms for a contribution dry run, 25 ms p99 self-hosted authorized read, 10 ms p99 local V8 authorized request, 350 KiB gzipped web client, 512 KiB compressed Worker, 180 s federation, 30 s per 1,000 simulated ticks and 5 s for the cached freeze audit. Record resource and latency budgets per supported host before release. Do not replace native-only promises with unmeasured Wasm promises, combine transfer time with proof-check time or lower verification coverage to hit a number.

## Changes from the previous Hub plan

- Preserved the Team/Repo model, full-parity and narrowed agents, WorkOS, maintainer-controlled official packages, open prooflib, contribution and overlay flows, signed transparency, self-hosted and Cloudflare modes, and all original work-package IDs.
- Replaced native dependencies with G4 contracts, two ISA families, a mandatory real SIMD lookup workload, explicit scalar compatibility and verified multicore plans. Added HUB-0, HUB-2D and HUB-2E for the F5 boundary, parallel dispatch and Level 3 shared-input preview; moved HUB-3C after validation. Removed file-disjoint promises, fixed architecture counts and native-only speed requirements.
- Bound bundle/provenance, selection, leases, publications and audit to exact targets, plans and evidence. Separated public dependency checks from claims about arbitrary content, attestation from local verification, release status from offline checks, revocation updates from freshness, and edge concurrency from multicore execution.
- Kept root identity inputs frozen with an independently tested tooling workspace. No change to the admission kernel, verified runtime, trusted hash exclusions or operator policy is authorized by this plan.
