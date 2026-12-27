# Wrela vertical architecture and roadmap

This document explains the end-to-end architecture for building Wrela as a complete vertical stack. The stack covers four layers across the declarative specification language and multi-target compiler ecosystem, Wrela Hub with formally verified team and agent authentication, continuous proof and optimization CI, and a production deployment plane that culminates in a verified microkernel OS (`WrelaOS`). It connects the active and planned engineering roadmaps into one progression.

## Why own the full vertical stack

AI coding agents drive the marginal cost of generating implementation code toward zero. That shift moves the engineering bottleneck away from typing code and onto trusting, auditing, and running code safely in production.

Traditional software stacks scatter trust across millions of lines of unverified infrastructure. Even if a team proves an application binary correct, running that binary inside a container image, a fragile CI script, an unverified authorization service, and a 30-million-line Linux kernel reintroduces kernel vulnerabilities, container escapes, secret leaks, and configuration drift.

Wrela solves this by pairing a small declarative contract with end-to-end proof enforcement:

1. Humans write a short `.wrela` contract that states what must hold, what cannot happen, and what resource budgets apply.
2. Untrusted compilers and autonomous AI agents compete to synthesize the fastest native binary and prove it satisfies the contract across six independent sandboxed Lean kernels.
3. Production deploys and rolls back verified binaries by flipping a signed content hash, with optional isolation down to a dedicated verified microkernel OS.

Owning all four layers closes the gaps between specification, build, identity, and execution. At the same time, every layer speaks the same `.cas/` artifact contract so teams can adopt Wrela one component at a time.

## The four-layer vertical stack

The diagram below shows how specifications, proofs, identities, and binaries flow across the four vertical layers and four deployment runtimes.

```mermaid
flowchart TD
	L1["Layer 1: Language, Distilled WrelaCore, Multi-Target ISAs (RV64, ARM64, x86-64, WASM), and WrelaIR"]
	L2["Layer 2: Wrela Hub (Cloudflare Workers, DO SQLite, R2, or Self-Hosted), WorkOS plus Verified Capability Auth, and Federated CAS"]
	L3["Layer 3: Continuous Verification CI, DST, and Background Optimization"]
	L4["Layer 4: Deployment Plane (deploy.wrela, wrela-noded, wrela-shadowd, wrela obs)"]
	R0["Runtime 1: cloudflare-worker (verified WASM on Cloudflare Workers, DO SQLite, or browsers)"]
	R1["Runtime 2: linux-sandbox (wrela-serve-core plus bwrap seccomp)"]
	R2["Runtime 3: microkernel-vm (WrelaOS on GCP Firecracker KVM)"]
	R3["Runtime 4: baremetal-img (WrelaOS on GCP custom VMs, Raspberry Pi 5, or RISC-V boards)"]

	L1 --> L2
	L2 --> L3
	L3 --> L4
	L4 --> R0
	L4 --> R1
	L4 --> R2
	L4 --> R3
```

### Layer 1. Specification language, multi-target ISAs, and untrusted compilers

Layer 1 separates mathematical specification ("what") from machine-code synthesis ("how") across strict trust tiers defined in [AGENTS.md](file:///home/ryanwible/projects/wrela/AGENTS.md).

- **Minimal declarative core (`WrelaCore`, Tier 0A).** `WrelaCore` stays intentionally small and readable (tracked as directional telemetry under `cargo fmt --check` and `scripts/audit_tcb_defs.py`, with zero hard LOC caps that incentivize line-packing). Its value and logic calculus covers integers, bitvectors, rationals, booleans, structs, bounded inductive `enum` sums with structural `match` and terminating `fold`, `Seq` with `slice` and `concat`, arbitrary-capacity bounded `Map<K, V>[maxCap]`, bounded quantifiers, aggregations, and inductive `reachable`. Three orthogonal modalities layer on top (`linear`, `sec` with explicit `declassify`, and exact discrete `Dist<T>` with `Prob` and `Expected`), paired with three behavioral forms (`transition` with trace `Assume`, `Always`, `Eventually`, and `Within(k, P)`, `birel`, and `compose`). An ISA and memory layout contract (`TargetMachine` plus `Compact`, `Standard`, and `Bulk` `MemProfile` tiers) binds external inputs, outputs, and durable checkpoints to a fixed spec-derived ABI while allowing binaries to implement internal ephemeral maps as hash tables and inductive trees inside flat slab arenas.
- **Full-parity multi-target ISAs (`WrelaTargets`, Tier 0B).** Non-base targets live outside `core_kernel_id` and hash per receipt into `target_cone_id`. AArch64 (`arm64_v82` baseline for Raspberry Pi 5, Apple Silicon, and Graviton2+, plus optional `arm64_v85_rng`), x86-64 (`x86_64_v2` baseline for 2009 and newer CPUs, plus optional `x86_64_v3_rng`), and WebAssembly (`wasm_simd128` universal baseline for Cloudflare Workers, Durable Objects, browsers, `wasmtime`, and W3C `wasm`, plus optional `wasm_threads`) match the capabilities of `WrelaCore.Isa.Rv64`, including 128-bit integer SIMD, atomics, fences, constant-time observation traces, and 4-axis resource cost vectors. Tier 0B also hosts `WrelaTargets.Domains.Linearizability` for parameterized N-actor concurrent consistency under crash and Byzantine faults.
- **Curated official `stdlib` versus wide-open `prooflib`.** Math proves that a binary obeys a specification, but math cannot prove that a specification matches human intent. Official `stdlib` (`stdlib/`, `SpecStdlibManifest`, `.cas/heads/stdlib`) replaces loose `vocab` files, is maintained exclusively by the reserved `wrela` Maintainer Team, and pins each imported `spec_digest` into the consumer's `BehaviorId`. Untrusted `prooflib` (`ProoflibManifest`, `.cas/heads/prooflib`) stays open to everyone. It stores competing native and WebAssembly binaries, the shared `WrelaIR` intermediate representation, reusable spec-to-IR lemma libraries (`WrelaIRSpecLib`), and one verified lowering backend per target (`WrelaIRToRv64`, `WrelaIRToArm64`, `WrelaIRToX86_64`, `WrelaIRToWasm`). `prooflib` sits outside `BehaviorId`, `core_kernel_id`, and `target_cone_id`, so compilers and proof libraries evolve without invalidating existing `.cas/` artifacts.

### Layer 2. Wrela Hub, verified capability auth, and federated CAS

Wrela Hub is a hosted repository, artifact registry, and identity plane built on top of `.cas/` without adding any code to `WrelaCore`.

- **Team as universal owner with per-repo scopes.** Every user receives an auto-provisioned single-person Personal Team on signup, which can grow into a multi-person team without migrating repositories. Users can belong to multiple teams. Each repository belongs to one team, and every membership carries an explicit per-repo scope (`All` or a named repository subset).
- **WorkOS human identity without root-account ceremony.** WorkOS handles human login (Passkeys, GitHub and Google login, enterprise SAML and OIDC SSO, MFA, and SCIM directory sync) so Wrela Hub carries zero custom password code. Instead of AWS-style separate root logins, teams can optionally enable Step-Up Passkey Elevation or M-of-N Owner Quorum for irreversible operations such as team deletion, repository visibility changes, or post-v1 `stdlib` freezes.
- **Formally verified capability auth (`stdlib/auth_cap.wrela`).** Authorization and M2M delegation run as a 6-kernel-verified Wrela binary inside `wrela-serve-core` using offline-attenuable, proof-of-possession Ed25519 capability chains. Six Lean kernels prove five authorization laws. Child leases cannot widen parent rights (`child_scope <= parent_scope`). Only principals authorized on the reserved `wrela` Maintainer Team can publish to official `stdlib` (`stdlib_owner_only`), which blocks general users while allowing the operator and the operator's explicitly authorized agents. Delegated leases preserve unforgeable actor provenance (`actor_provenance_preserved`). Public upstreaming rejects any bundle whose dependency cone references a private specification (`no_private_leak_to_master`). Finally, validation runs in constant time under strict monotonic expiry with instant parent revocation.
- **Two first-class M2M agent modes.** Personal Delegated Agents act for a specific human, can receive up to 100 percent of that user's exact permissions when explicitly granted, and always record attribution as `user (via agent)`. Team Agent Roles are owned by a team for CI, autonomous build swarms, and production nodes. They start from customizable team defaults and authenticate with zero static API keys via OIDC Workload Identity Federation (GCP VM metadata tokens, GitHub Actions, Kubernetes) or registered Ed25519 keys. Both modes can narrow child worker leases offline for subagents without calling Hub.
- **Federated Private CAS and Master CAS.** Every team gets private repositories and a private Hub CAS layered directly over the public Master CAS. `wrela init` and `wrela hub link` connect local projects automatically. Resolution checks the local `.cas/` store first, then the private Hub CAS, then the public Master CAS. When local compilation or `wrela distill` produces a Pareto-better binary for a public `BehaviorId` or a reusable `prooflib` lemma, `wrela contribute` strips local paths and comments, mechanically verifies that zero private `BehaviorId` digests enter the dependency cone, and submits the bundle upstream to Master CAS.
- **Signed transparency logs for fast edge verification.** An M-of-N verifier quorum signs every admitted artifact tuple into an append-only Merkle transparency log (`wrela-tlog`). Edge devices such as Raspberry Pi 5 verify downloaded binaries in under 50 ms without executing six Lean kernels locally, while full local re-verification from source remains available at any time.
- **Global Cloudflare edge hosting plus self-hosted parity.** Wrela Hub runs natively on Cloudflare's edge stack using the exact same verified `.wrela` binaries compiled to `wasm_simd128`, with zero Postgres or Raft operations. Cloudflare R2 stores immutable Master and Private CAS blobs with $0 egress. Cloudflare Workers execute `auth_cap.wasm` at 300+ edge locations before requests reach storage. Single-threaded Durable Objects with embedded SQLite execute `hub_registry.wasm` per Team and `BehaviorId` alongside `wrela-tlog`, and Cloudflare Queues dispatch untrusted proof submissions to Cloudflare Containers or external GCP and self-hosted `bwrap --seccomp 0` 6-kernel verifier workers. Even though V8 sits in the Cloudflare edge runtime path, Cloudflare can never forge a 6-kernel Lean proof or external M-of-N `wrela-tlog` witness signatures. Self-hosted `wrela-hub-server` runs the exact same verified binaries natively inside `wrela-serve-core` for offline testing and private clusters.

### Layer 3. Continuous verification and background optimization CI

Because `.wrela` files carry executable mathematical contracts, CI shifts from maintaining ad-hoc test YAML to running deterministic proof and simulation gates.

- **Pre-merge specification verification.** On every pull request, `wrela probe`, `wrela imply`, and `wrela lint-spec` check for vacuity, contradiction, and unintended edge cases. `wrela compare-specs` produces a concrete behavioral delta between the base specification and the proposed edit so reviewers inspect exact behavioral changes rather than guessing from implementation diffs.
- **Sandboxed proof admission and cluster DST.** Disposable admission workers verify submitted proofs through `wrela-admit` (`bwrap --seccomp 0` and six independent Lean kernels) behind a fast Pareto and MDL pre-filter. `wrela-dst` executes deterministic simulation tests across network partitions, crash restarts, and external adapter faults before any artifact is promoted.
- **Continuous background optimization.** After a specification merges with its first verified binary, autonomous agents, MAP-Elites search, and `wrela distill` workers keep optimizing asynchronously against the pinned `BehaviorId`. Faster `x86_64_v2`, `arm64_v82`, `rv64`, and `wasm_simd128` candidates enter `.cas/` automatically once all six Lean kernels prove equivalence and cost dominance.

### Layer 4. Production deployment plane

The deployment plane turns verified `.cas/` hashes into running production services with zero container rebuilds.

- **Declarative deployment manifests (`deploy.wrela`).** Each service pins its `BehaviorId`, target architecture, `MemProfile`, `DeployBudget`, outbound capability allowlist, secret storage slots, and canary promotion thresholds in one versioned file.
- **Managed cloud and customer-owned nodes (`wrela deploy` and `wrela-noded`).** `wrela deploy` rolls out a signed CAS digest to Wrela-managed infrastructure or to customer-owned Linux servers, cloud VMs, and Raspberry Pi 5 edge devices running the lightweight `wrela-noded` agent.
- **Automatic shadow canaries and instant rollback.** Before shifting live traffic to a new candidate binary, `wrela-shadowd` mirrors production traffic onto the candidate without blocking the primary request path. Promotion proceeds only when outputs, latency budgets, and invariants match. Rolling back flips one signed hash pointer without compiling code or pulling container layers.
- **Content-addressed observability (`wrela obs`).** Nodes stream secret-scrubbed traces, execution diffs, and deterministic replay slices directly to hosted `wrela obs`. Because `SECRET_STATE_BASE` never enters logs, telemetry, or replay files, engineers can download and replay production failures locally without exposing sensitive state.

## Stage 5 verified microkernel OS (`WrelaOS`)

A verified binary running on Linux still depends on a 30-million-line C kernel for memory isolation, storage durability, scheduling, and device communication. Stage 5 removes the general-purpose operating system from the production runtime by booting verified Wrela applications directly on a minimal, formally verified microkernel (`WrelaOS`).

### Existing bare-metal foundation in this repository

The repository already contains 11,517 LOC of privileged ISA semantics, device models, and live QEMU bare-metal verification at commit `4200b15`:

- [Rv64Priv.lean](file:///home/ryanwible/projects/wrela/lean/targets/WrelaTargets/Isa/Rv64Priv.lean) (2,855 LOC) defines privileged RISC-V supervisor and user modes, traps, and page-table translation.
- [VirtioBlk.lean](file:///home/ryanwible/projects/wrela/lean/targets/WrelaTargets/Devices/VirtioBlk.lean) (3,466 LOC) and [Nvme.lean](file:///home/ryanwible/projects/wrela/lean/targets/WrelaTargets/Devices/Nvme.lean) (3,195 LOC) model block storage device semantics.
- [Uart16550.lean](file:///home/ryanwible/projects/wrela/lean/targets/WrelaTargets/Devices/Uart16550.lean) (313 LOC) and [ITree.lean](file:///home/ryanwible/projects/wrela/lean/targets/WrelaTargets/Devices/ITree.lean) (760 LOC) model serial output and interaction-tree device composition.
- [baremetal_virtio_os.wrela](file:///home/ryanwible/projects/wrela/specs/v5/baremetal_virtio_os.wrela) (179 LOC) and [verify_baremetal_qemu.py](file:///home/ryanwible/projects/wrela/scripts/verify_baremetal_qemu.py) (749 LOC) provide an end-to-end bare-metal guest specification and live QEMU verification script.

Regenerate these exact line counts at any commit with this command:

```sh
	wc -l lean/targets/WrelaTargets/Isa/Rv64Priv.lean \
		lean/targets/WrelaTargets/Devices/VirtioBlk.lean \
		lean/targets/WrelaTargets/Devices/Nvme.lean \
		lean/targets/WrelaTargets/Devices/Uart16550.lean \
		lean/targets/WrelaTargets/Devices/ITree.lean \
		specs/v5/baremetal_virtio_os.wrela \
		scripts/verify_baremetal_qemu.py
```

### Microkernel design and strict network boundary

`WrelaOS` targets roughly 2,000 to 5,000 LOC of verified kernel code. It replaces the entire guest operating system with five narrow responsibilities:

1. Hardware page-table isolation separating the kernel, `SECRET_STATE_BASE` physical pages, and each verified application address space.
2. Hardware timer preemption enforcing deterministic `DeployBudget` step and wall-clock ceilings.
3. Crash-consistent `VirtIO-blk` and `NVMe` journaled WAL commits satisfying the same `outbox.wal` persistence rules as `wrela-serve-core`.
4. Length-delimited packet transfer over `VirtIO-net` or `vsock`.
5. Hardware entropy reads (`RDRAND`, `RDSEED`, `RNDR`, or `VirtIO-rng`) mapped into `ENTROPY_BASE`.

Inside a `WrelaOS` guest, there is no Linux kernel, no libc, no shell, no dynamic linker, no SSH daemon, and no general-purpose file system.

**Terminate public TLS and HTTP outside the microkernel.** Putting OpenSSL, certificate rotation, HTTP parsing, and DDoS protection inside `WrelaOS` would bloat the kernel and undermine formal verification. Public internet traffic terminates at a small hardened edge proxy (such as Cloudflare, Envoy, or a cloud load balancer using mTLS to the host). The host forwards authenticated, length-delimited frames into the microVM over `VirtIO-net` or `vsock`. `WrelaOS` stays small enough for complete formal verification in Lean.

### Cloud and edge deployment modes

GCP supports running custom microkernels through two native paths, and Raspberry Pi 5 supports direct bare-metal booting:

- **GCP nested-KVM hosts running Firecracker microVMs (primary multi-tenant runtime).** GCP Compute Engine supports nested hardware virtualization on x86-64 families such as `n2`, `c3`, and `c4` (and bare-metal instances where hardware KVM is exposed directly). Wrela runs a minimal locked-down Linux host whose sole job is booting Firecracker microVMs. Each microVM boots `WrelaOS` plus one verified `.cas/` binary in roughly 5 to 20 ms over a fixed `VirtIO-net` and `VirtIO-blk` device map. One host packs hundreds of isolated microVMs with strict memory and CPU quotas.
- **GCP custom boot images (dedicated single-tenant appliances).** For high-assurance dedicated workloads such as payment ledgers, custody engines, or identity planes, Wrela packages `WrelaOS` plus the verified `.cas/` binary into a bootable UEFI or BIOS raw disk image uploaded as a Compute Engine custom image with `VirtIO` or `gVNIC` networking and `NVMe` storage.
- **Bare-metal Raspberry Pi 5, native RISC-V boards, and self-hosted home clusters.** `WrelaOS` compiled for `arm64_v82` boots directly on Raspberry Pi 5 (Cortex-A76), and `WrelaOS` for `rv64` boots natively via OpenSBI and U-Boot on commercial RISC-V boards with Ethernet and M.2 NVMe (such as Milk-V Jupiter with RVV 1.0 or Orange Pi RV2). Dual-slot flash updates verify new `.cas/` images against `wrela-tlog` before switching the active boot partition and fall back automatically if health checks fail. A 3-node self-hosted cluster runs 2-of-3 verified quorum replication on raw NVMe WAL storage behind an outbound WireGuard tunnel from a small gateway node to a low-cost cloud VPS or Cloudflare Tunnel, requiring zero home router port forwarding.

### One `.cas/` ABI across four selectable runtimes

Every verified `.cas/` binary targets the same memory layout (`MemProfile`), `outbox.wal` durability contract, capability allowlist, and `SECRET_STATE_BASE` isolation rule. Operators choose the isolation tier at deploy time with one flag and zero spec or proof changes:

| Runtime flag | Host environment | Boot and density | Primary use case |
|---|---|---|---|
| `--runtime cloudflare-worker` | Verified `wasm_simd128` module on Cloudflare Workers and Durable Objects SQLite (or browsers) | Sub-millisecond isolate start, global scale-to-zero, V8 in runtime TCB | Wrela Hub edge plane, global APIs, browser verification, fastest incremental web adoption |
| `--runtime linux-sandbox` | `wrela-serve-core` with `bwrap --seccomp 0` on any Linux host or container | Under 5 ms startup, runs inside existing Kubernetes or Docker fleets | Local development, CI, and drop-in incremental adoption beside existing backend services |
| `--runtime microkernel-vm` | `WrelaOS` inside Firecracker KVM on GCP nested-KVM or self-hosted Linux | 5 to 20 ms boot, hundreds of zero-Linux microVMs per host | Default high-assurance cloud hosting for multi-tenant verified services |
| `--runtime baremetal-img` | Bootable `WrelaOS` UEFI or U-Boot image on GCP custom VMs, Raspberry Pi 5, or RV64 boards | Dedicated hardware or VM, dual-slot signed rollback | Payment cores, custody appliances, robotics, and self-hosted bare-metal clusters |

### Technical gaps to close for Stage 5

Five concrete engineering deliverables separate the current bare-metal proof prototype from production `WrelaOS`:

1. Formal `VirtIO-net` and `vsock` device semantics in `lean/targets/WrelaTargets/Devices/`.
2. Privileged architecture models `Arm64Priv.lean` (EL1 and EL0 privilege rings, Stage-1 MMU, GIC interrupts, Generic Timer) and `X86_64Priv.lean` (Ring 0 and Ring 3, 4-level paging, APIC, `SYSCALL` and `SYSRET`) matching `Rv64Priv.lean`.
3. Crash-consistent `VirtIO-blk` and `NVMe` journaled WAL driver proofs guaranteeing atomic durable commits across power loss.
4. Hardware page-table isolation proofs showing that an unprivileged application address space cannot access kernel memory, another tenant's memory, or unauthorized `SECRET_STATE_BASE` pages.
5. An automated boot image packager and live QEMU plus Firecracker KVM verification suite wired into `./verify.sh`.

## Five-stage execution roadmap and plan index

Each stage leaves the repository in a fully verified, shippable state before the next stage begins.

| Stage | Scope | Status | Waves and PRs | Detailed plan |
|---|---|---|---|---|
| **Stage 1** | TCB separation, mechanical Cargo and Lake boundaries, and 6-kernel-verified `wrela_roundtrip.bin` | In progress | 6 waves, 13 PRs | [TCB_SEPARATION_PLAN.md](file:///home/ryanwible/projects/wrela/docs/TCB_SEPARATION_PLAN.md) |
| **Stage 2** | Distilled `WrelaCore`, `arm64_v82`, `x86_64_v2`, and `wasm_simd128` full parity, curated `stdlib` vs open `prooflib` (`WrelaIR`), and N-actor linearizability | Planned | 4 waves, 16 PRs | [PRODUCTION_EXPANSION_PLAN.md](file:///home/ryanwible/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/cf975b24-702b-4b74-b73c-dbf377726ed3/PRODUCTION_EXPANSION_PLAN.md) |
| **Stage 3** | Wrela Hub (Cloudflare Workers, DO SQLite, R2, plus self-hosted), WorkOS plus verified `auth_cap.wrela`, Private-to-Master CAS federation, `wrela-tlog`, CI workers, and `v1.0` core freeze | Planned | 4 waves, 11 PRs | [WRELA_HUB_PLAN.md](file:///home/ryanwible/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/cf975b24-702b-4b74-b73c-dbf377726ed3/WRELA_HUB_PLAN.md) |
| **Stage 4** | Deployment plane (`deploy.wrela`, `wrela deploy`, `wrela-noded`, automatic `wrela-shadowd` canaries, hosted `wrela obs`) | Vision locked | To be scoped after Stage 3 | Defined in this document |
| **Stage 5** | Verified microkernel OS (`WrelaOS`), `Arm64Priv`, `X86_64Priv`, `VirtioNet`, GCP Firecracker microVMs, and Raspberry Pi 5 boot images | Vision locked | To be scoped after Stage 4 | Defined in this document |

## Target users, adoption path, and product risks

### Who adopts Wrela first

Early adoption comes from teams operating bounded, high-consequence components where a single bug causes financial loss, security breach, physical harm, or regulatory failure:

- **Fintech, payments, trading, and custody engineering.** Double-entry ledgers, settlement state machines, risk engines, and fee calculators where conservation laws, idempotency, and audit trails matter more than ecosystem size.
- **Authorization, identity, and multi-tenant control planes.** Policy evaluators, token brokers, rate limiters, and tenant routers. Wrela Hub dogfoods this market directly by running its own `stdlib/auth_cap.wrela` and `hub_registry.wrela` in production.
- **Security-critical parsers and protocol gateways.** Binary codecs, proxy validators, and ingress filters exposed to hostile untrusted traffic, where memory safety and constant-time execution remove whole classes of exploits.
- **Edge appliances, robotics, and industrial control.** ARM64 and Raspberry Pi 5 fleets running deterministic state machines with strict timing budgets, signed A-slot and B-slot updates, and zero Linux maintenance overhead.
- **AI-first engineering teams deploying autonomous coding agents.** Teams that want agents to write and optimize production code without burning human engineering hours reviewing thousands of lines of generated Rust or C.

### Breaking into mainstream web and SaaS applications (zero frontend frameworks)

Consumer web applications, dashboards, and fast-moving startup products historically reject formal verification because of hourly requirement changes, large JavaScript and Python package ecosystems, relational CRUD ergonomics, and the effort of writing mathematical invariants up front. Wrela can break through all four walls without adding a single line to `WrelaCore` by layering a zero-framework Tier 2A full-stack experience over `WrelaTargets.Isa.Wasm` and Cloudflare:

- **Zero-framework WASM plus WebGPU UI (no React, Next.js, or `node_modules`).** One `.wrela` codebase compiles both the backend state machine and the browser UI to verified `wasm_simd128` modules (detailed in [WRELA_VISUAL_UI_DESIGN.md](file:///home/ryanwible/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/cf975b24-702b-4b74-b73c-dbf377726ed3/WRELA_VISUAL_UI_DESIGN.md)). The verified UI module owns the `enum Widget` tree, deterministic layout `fold`, visual invariants, input routing, secret input masking, and optimistic state, writing a flat `DrawCmd` buffer into linear memory. A tiny zero-dependency browser scanout shell (roughly 500 to 1,000 LOC) paints that buffer at 120 FPS via WebGPU (with Canvas2D fallback), manages a native glyph atlas and hidden `<input>` bridge for mobile keyboards, IME, copy and paste, and password managers, and mirrors semantic nodes for screen readers and static Worker HTML snapshots for SEO. Because the UI is deterministic, developers inspect the app visually during `wrela dev` while `wrela dst` and `wrela-shadowd` replay and diff tens of thousands of full UI plus backend sessions.
- **Three-speed progressive development loop.** `wrela dev` runs an instant unverified Draft Mode (under 50 ms hot reload into the browser WebGPU canvas, strictly barred from `.cas/` and production), `wrela check --dst` gives 2-second Z3 intent and fuzzing confidence, and `wrela deploy` triggers asynchronous 6-kernel proof admission on Wrela Hub.
- **Tier 2A relational CRUD sugar and proved migrations.** Declarative `table`, `index`, `query`, and `migration` declarations expand via `wrela expand` into `WrelaCore` invariants and Durable Object SQLite indexes, with `birel` schema migrations proved never to corrupt rows or break rollback.
- **Free default web invariants plus thin `extern` SaaS ports.** Even with zero custom theorems, declaring types, `sec` fields, and `auth_cap` rules proves zero IDOR access bugs, zero PII leakage, zero double-charge races, zero runtime crashes, and zero frontend-to-backend schema drift. Third-party APIs such as Stripe, Resend, or OpenAI connect cleanly through typed `extern` capability ports backed by stateless `fetch()` Worker adapters rather than heavy SDK trees.

Sequencing remains disciplined. Stages 1 through 5 target high-consequence core systems first so `WrelaCore` stays minimal and battle-tested, and this Tier 2A full-stack layer expands Wrela cleanly into mainstream web software without diluting the proof core.

### Three make-or-break product traps

Three operational failure modes decide whether Wrela becomes a widely used production platform or stays a research niche:

1. **Specification authoring must stay legible to working engineers.** If writing a `.wrela` contract feels like formal theorem proving, adoption stalls. Keep `wrela probe`, `wrela imply`, `wrela lint-spec`, and `wrela compare-specs` fast and clear so engineers validate intent through concrete counterexamples and readable behavioral diffs.
2. **Adoption must work one critical component at a time.** Few companies rewrite an entire application stack on day one. Keep `--runtime cloudflare-worker` and `--runtime linux-sandbox` dead simple to drop into an existing TypeScript, Go, Rust, or Python architecture over Workers RPC, TCP, Unix sockets, or sidecar adapters. Teams adopt one verified core component first, then expand into Wrela Hub, `wrela deploy`, and `WrelaOS` microVMs once that component pays off.
3. **Proof synthesis must feel automatic to end users.** Application engineers should write specifications, not Lean proofs. Shared `WrelaIR`, `WrelaIRSpecLib`, per-target verified lowering backends in `prooflib`, and the public Master CAS ensure that once one team or agent solves a spec family or data structure, every subsequent user reuses those verified building blocks automatically.

## Long-horizon frontier (Stages 6 through 8)

Stages 1 through 5 establish a complete, commercially viable verified software stack. Because every layer builds on `BehaviorId`, 6-kernel `.cas/` receipts, and pluggable Tier 0B `TargetMachine` modules, nothing in Stages 1 through 5 has to be discarded to push vertical integration all the way down to silicon and all the way up to cross-organization compliance:

| Horizon | Capabilities | Grounding in Wrela architecture |
|---|---|---|
| **Stage 6 (near-horizon after Stage 5)** | Verified TLS 1.3 and WireGuard edge proxy on `WrelaOS`, verified replicated NVMe store (`WrelaStore`) replacing Postgres and etcd, and closed-loop live self-optimization from scrubbed production traffic profiles | Reuses `WrelaTargets.Domains.Linearizability`, `Nvme.lean`, `SecHw.lean`, `wrela-shadowd`, `wrela obs`, and `WrelaIR` with zero changes to `WrelaCore` |
| **Stage 7 (mid-horizon)** | Verified Type-1 bare-metal hypervisor (`WrelaHV`) removing host Linux, optional spec-to-FPGA acceleration (`--target fpga_vu47p` on AWS F2 or colocated boards for ultra-low-latency streaming, finance, and multi-tenant softcores where FPGA density beats CPUs), and continuous proof-carrying compliance APIs | Builds on `Dataflow.lean`, `Rv64Priv.lean`, `Arm64Priv.lean`, `X86_64Priv.lean`, and remote attestation receipts |
| **Stage 8 (long-horizon moonshot)** | Verified RISC-V plus CHERI silicon and open-toolchain hardware roots of trust (following OpenTitan and CHERIoT-Ibex lineages), cryptographic end-to-end hardware attestation, and self-bootstrapping `wrela-admit` plus a minimal proof checker inside `.cas/` to eliminate compiler Trusting Trust | Builds on `CheriRv64.lean`, `SecHw.lean`, and diverse double-compiling of the small Tier 0A Rust admission core |
