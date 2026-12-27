# PR-5B & PR-6 Handoff Guide

This document hands off the verified **PR-5B checkpoint** merged onto `main` so another agent can cleanly finish **PR-5B** (`wrela_roundtrip.bin` + retiring Rust `lex_roundtrip.rs` from Tier 0A) and **PR-6** (domain layout for `specs/` and `cas_seed/`, `./verify.sh --suite all`, docs/worktree cleanup), merge everything onto `main`, and stop before Wave 0 (`PX-00`+) of `docs/PRODUCTION_EXPANSION_PLAN.md` unless instructed otherwise.

> [!IMPORTANT]
> **Honesty boundary on current `main`:**
> This checkpoint lands the formal Lean round-trip contract (`WrelaCore.Grammar`), differential corpus harness (`WrelaCI.Roundtrip`), and the 6-kernel-verified Tier 3 compiler/VM proof stack (`MiniImpCompiler` -> `CoreFVM` -> `CoreF` -> `CoreFComb` -> `CoreFWire` -> `CoreFSlice`).
> **The live Rust `tcb/wrela-admit/src/lex_roundtrip.rs` gate is STILL ACTIVE.** `wrela_roundtrip.bin` has **not** yet been generated, admitted to `.cas/heads/roundtrip`, or wired into `tcb/wrela-admit/`. Do not claim PR-5B complete until all remaining items below pass live on GCP.

---

## 1. What Is Already Merged & Verified on `main`

### Committed Files in This PR-5B Checkpoint

| File | Tier | LOC | Role | Verification Status |
|---|---:|---:|---|---|
| `lean/core/WrelaCore/Grammar.lean` | 0A | 4,634 | Complete Lean spec of `WrelaLex`, `WrelaUnprint`, `WrelaRoundtrip`, `WrelaRoundtripBundle`, `encodeRoundtripInput`, `RoundtripBinarySound`, plus concrete soundness and float/deploy cheat impossibility theorems. | Built in `lake build WrelaCore WrelaTargets WrelaCI`; zero forbidden Lean keywords; corpus-checked 41/41 accepted & 742/742 mutations rejected via `WrelaCI.Roundtrip`. |
| `lean/core/WrelaCore.lean` | 0A | 5 | Imports `WrelaCore.Grammar` into `WrelaCore`. | Built cleanly (`WrelaCore`, `WrelaTargets`, `WrelaCI`). |
| `lean/ci/WrelaCI/Roundtrip.lean` | 2B | 82 | Differential corpus harness testing all 41 repo `.wrela` specs + 742 framing-preserving metadata/header/source/deploy mutations against `WrelaRoundtripBundle`. | Live run passed: `41 accepted, 742 mutations rejected`. |
| `tooling/wrela-cli/tests/lex_roundtrip_tests.rs` | 2A | +17 | Optional `WRELA_ROUNDTRIP_FIXTURES=<dir>` export hook in `all_41_repo_specs_pass_lex_roundtrip_with_zero_false_positives` preserving exact resolver and child order for `WrelaCI.Roundtrip`. | `cargo test --workspace` green. |
| `cas_seed/stage2/roundtrip/MiniImpCompiler.lean` | 3 | 4,158 | Verified RV64IM structured-imperative compiler (`compileProg`, `progCostBound`, `compileRoundtrip_sound`) targeting `WrelaCore.Grammar.RoundtripBinarySound`. | **6/6 sandboxed kernels ACCEPTED** via real `wrela-admit verify-stdlib` (`deps=[]`). |
| `cas_seed/stage2/roundtrip/CoreFVM.lean` | 3 | 3,345 | Verified stack/heap/closure/arena bytecode VM written in `MiniImp` (`vmMainStmt`, `evalProgBool_vmMainStmt`). | **6/6 sandboxed kernels ACCEPTED** (`deps=['MiniImpCompiler']`). |
| `cas_seed/stage2/roundtrip/CoreF.lean` | 3 | 3,403 | Pure functional IR `FProg`/`FExpr`, bytecode compiler `compileFProg`, cost-bounded big-step evaluator `EvalE`/`EvalT`/`EvalTLe`, and end-to-end constitutional bridge `coreFVM_sound`. | **6/6 sandboxed kernels ACCEPTED** (`deps=['CoreFVM']`). |
| `cas_seed/stage2/roundtrip/CoreFComb.lean` | 3 | 1,302 | O(1)-per-node `EvalEB`/`EvalTB`/`EvalArgsB` combinators, overflow-safe 64-bit arithmetic bridges, canonical `FVal` codecs, `flattenChunkWork_eq`, `decodeTlvBytesToWords_eq_bytesToWordsLE`, and `decodeRoundtripWire_encode`. | **6/6 sandboxed kernels ACCEPTED** (`deps=['CoreF']`). |
| `cas_seed/stage2/roundtrip/CoreFWire.lean` | 3 | 91 | Verified `CoreF` wire-byte and little-endian `u64` readers (`readByte`, `loadLE_spec`, `loadU64_spec`). | **6/6 sandboxed kernels ACCEPTED** (`deps=['CoreFComb']`). |
| `cas_seed/stage2/roundtrip/CoreFSlice.lean` | 3 | 102 | Verified tail-recursive `CoreF` wire slice reader (`sliceFn`, `slice_spec`, `slice_call`). | **6/6 sandboxed kernels ACCEPTED** (`deps=['CoreFWire']`). |

### Exact Live Verification Gate Results at Handoff

- **Lean zero-banned-constructs check:** Zero `sorry`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `partial`, `implemented_by`, or `Float` in `WrelaCore.Grammar`, `WrelaCI.Roundtrip`, and all 6 `cas_seed/stage2/roundtrip/*.lean` modules (only permitted axioms `{propext, Classical.choice, Quot.sound}`).
- **Sandboxed 6-kernel stdlib verification (`wrela-admit verify-stdlib`):** Every module in `cas_seed/stage2/roundtrip/` passed all 6 kernels (`Lean default`, `Lean paranoid`, `con-leche`, `con-ron`, `lean4lean`, `nanoda`): `MiniImpCompiler`, `CoreFVM` (both pre-trim and current trimmed SHA `d9281d00...` as `vmTrim`), `CoreF`, `CoreFComb`, `CoreFWire`, and `CoreFSlice` (verified with real `/usr/bin/bwrap`). Note: `CoreF -> CoreFComb -> CoreFWire -> CoreFSlice` were verified 6/6 against pre-trim `CoreFVM`; after `CoreFVM` had unused-`simp` warning cleanup (`vmTrim`, itself verified 6/6), the downstream re-check was interrupted to hand off quickly, so the next agent should run the full chain once before building `CoreFStd.lean` (cached artifacts live in GCP `px5b-verified:.scratch/roundtrip-libs.MF2Nxq/`).
- **Lean builds:** `bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI` passed cleanly (77 jobs).
- **Differential corpus check:** `WrelaCI.Roundtrip` passed on fresh frontend fixtures (`41 accepted, 742 mutations rejected`).
- **Rust quality & tests:** `cargo clippy --workspace --all-targets -- -D warnings` (0 warnings) and `cargo test --workspace` (real `/usr/bin/bwrap`, standard `PATH`) passed 100% across every crate (`wrela-admit`, `wrela-cli`, `wrela-dst`, `wrela-obs`, `wrela-policy`, `wrela-serve-core`, `wrela-sidecars`, `wrela-spec` — zero failures).
- **TCB boundary self-test:** `python3 scripts/check_tcb_boundaries.py --self-test` passed cleanly.

---

## 2. Verified Proof Architecture (`CoreF` -> `RoundtripBinarySound`)

The top-level constitutional bridge is `CoreF.coreFVM_sound` in `cas_seed/stage2/roundtrip/CoreF.lean`:

```lean
theorem coreFVM_sound (prog : FProg)
    (hwfF : progWfF prog = true)
    (hwfMini : MiniImpCompiler.progWf [compiledCoreFStmt prog] 0 = true)
    (hMain : ∀ inp : RoundtripInput, inp.valid →
      let wire := encodeRoundtripInput inp
      ∃ (hm : prog.mainIdx < prog.fns.length) (steps netHp peakHp peakSp peakCsp : Nat),
        EvalTLe wire prog [] (prog.fns[prog.mainIdx]'hm).body
          (.word (if WrelaRoundtripBundle inp then 1#64 else 0#64))
          steps netHp peakHp peakSp peakCsp ∧
        steps + 2 < rtInitFuel wire.length ∧
        peakHp ≤ HEAP_BUDGET ∧
        peakSp ≤ SP_MAX_WORDS ∧
        peakCsp + 1 ≤ CSP_MAX_FRAMES) :
    RoundtripBinarySound (compiledCoreFWords prog) (compiledCoreFCostBound prog)
```

### Hard Machine & VM Budgets (Pinned in `WrelaCore/Grammar.lean`, `MiniImpCompiler.lean`, `CoreFVM.lean`)

- `ROUNDTRIP_CODE_BASE = 0x8000_2000`, `ROUNDTRIP_MAX_CODE_WORDS = 65_536`
- `ROUNDTRIP_IN_CAP = 262_144` (256 KiB framed wire input)
- `ROUNDTRIP_RAM_END = 0x6040_0000`, `ROUNDTRIP_INIT_SP = 0x603F_FFF0` (demand-zero BSS `p_memsz = 0x2040_0000`)
- `rtInitFuel n = 8_388_608 + 4096 * n + 64 * n * n` (up to ~4.4T VM steps at max 256 KiB input)
- `HEAP_BUDGET = 64_946_168` words
- `SP_MAX_WORDS = 1_572_864`, `CSP_MAX_FRAMES = 262_144`
- `BC_MAX_OPS = 65_536`, `FN_MAX = 1_024`, `CONST_MAX = 15_360`
- `MiniImpCompiler.emitImm64` emits 1–11 RV64IM words per 64-bit word initialized in `initWordsChunked`. Keep `(packInstrs code).length + fnTable.length + consts.length <= ~5_000` 64-bit words so the compiled RV64IM binary fits comfortably under `65_536` words.

### Critical Design Rules for Fitting Inside Budgets & Keeping 6-Kernel Proof Fast

1. **Never compile `kwDigest`'s 249-arm string match table into bytecode.** Pre-evaluate every literal `tokKw "..."`, `kwDigest "..."`, and `asciiBytes "..."` at extraction time and deduplicate 64-bit words globally in `prog.consts` (~500–700 words total).
2. **Tail-recursive fixed-index stdlib (`CoreFStd.lean`):** Place shared stdlib helpers (`listRevAux`, `listMap`, `listFoldl`, `tlvRep`, `tlvSep`, `tlvSeq`, `extSkipMany`, `wireReadVocabs`, `wireReadChildren`, `decodeRoundtripWire`, `flattenChunkWork`, `bytesToWordsLE`, etc.) at fixed indices `0 .. stdFns.length - 1` of `prog.fns` with a `HasStd prog` predicate, proving `EvalTB` and linear/constant `RCost` bounds **once** (`peakCsp = O(1)`).
3. **Arena reclamation (essential for `HEAP_BUDGET` at 256 KiB input):**
   - Wrap `sha256Words` and `childBehaviorId` in `FExpr.arenaDigest` (net 9 words/hash instead of full SHA scratch allocation).
   - Wrap top-level `Bool` checks (`childBindingsMatch`, `behaviorFlagsMatch`, `deployFieldsMatch`, `noDupBudgets`, `expBehItems == tlvBehItems`, `srcDeploys == tlvDeploys`) and each per-child check in `checkChildren` / `deployFieldsMatch.scanChildren` in `FExpr.arenaWord` (net 0 words!).
4. **Tail-recursive / linear-time equivalents already proved in `CoreFComb.lean`:**
   - Use `CoreFComb.flattenChunkWork` (proved equal to `Grammar.flattenChunk` by `flattenChunkWork_eq`).
   - Use `Grammar.bytesToWordsLE` (proved equal to `ExtendedSpec.decodeTlvBytesToWords` by `decodeTlvBytesToWords_eq_bytesToWordsLE`).
   - Use reversed accumulation (`ctoks.reverseAux cAccRev` + `.reverse`) in `unprintDepWire.readClauses` so it is `O(W)` rather than quadratic.
   - Use the 6 overflow-safe 64-bit arithmetic bridges already proved in `CoreFComb.lean` (`satAdd64_safe`, `satMul64_safe`, `scanNumber_ovf_safe`, `absNeg64_safe`, `negMod64_safe`, `deployEffects_sat_safe`).
5. **Closure capture cap:** `CoreFVM` supports `caps.length <= 4`. If any extracted closure captures `> 4` free variables, pack the captures into a single tuple `.ctor 0 [...]`.

---

## 3. Remaining Work — Finish PR-5B

Follow these steps strictly in order:

### Step 5B-1: Complete `CoreF` Checker Program, Extractor, and Generator

1. **Create `cas_seed/stage2/roundtrip/CoreFStd.lean`** (importing `CoreFSlice`):
   - Implement and prove (`EvalTB` + `RCost`) the fixed-index tail-recursive stdlib helpers, including wire readers building on `CoreFWire`/`CoreFSlice` (`wireReadVocabs`, `wireReadChildren`, `decodeRoundtripWire`), list/option/digest/token helpers, TLV parser combinators, `flattenChunkWork`, and `bytesToWordsLE`.
   - Verify `CoreFStd.lean` passes `wrela-admit verify-stdlib` with all 6 sandboxed kernels.
2. **Create `cas_seed/stage2/roundtrip/extract_coref.lean`** (Tier 3 Lean `MetaM` compiler + proof generator; **never** admitted as a proof itself — only its generated pure proof modules are admitted):
   - Compiles `WrelaCore.Grammar.WrelaRoundtripBundle` and its transitive cone (including `ExtendedSpec.decodeBehaviorTlv` via `bytesToWordsLE` and `CoreFComb.decodeRoundtripWire`) into a `CoreF.FProg`.
   - Emits:
     - `wrela_roundtrip.bin` (`<= 65_536` RV64IM little-endian 32-bit instruction words, `progWfF = true`, `MiniImpCompiler.progWf = true`),
     - `cost.txt` (serialized `compiledCoreFCostBound prog`),
     - Clean, meta-free, `sorry`-free proof modules (`RoundtripProg.lean`, `RoundtripSpec*.lean`, `Solution.lean`) proving `roundtrip_words_exact` (balanced binary tree `++` of `<= 256`-word chunks matching `initWordsChunked`), `roundtrip_cost_exact`, and `roundtrip_sound : WrelaCore.Grammar.RoundtripBinarySound roundtripWords roundtripCostBound` via `CoreF.coreFVM_sound`.
   - Must admit cleanly through all 6 sandboxed kernels in `< 300s` with `< 256 MiB` export size and only `{propext, Classical.choice, Quot.sound}`.
3. **Create `cas_seed/stage2/gen_roundtrip.py --out <dir>`** wrapping the generator cleanly (CLI matching `cas_seed/stage2/` generators).
4. **Create the 2 mandatory adversarial cheat generators** (`--out <dir>` CLI matching `cas_seed/stage2/cheat_c_always_error.py`):
   - `cas_seed/stage2/cheat_roundtrip_accept_float.py`: produces a binary/attempt that accepts float literal `3.14` — **must fail live 6-kernel admission**.
   - `cas_seed/stage2/cheat_roundtrip_ignore_deploy.py`: produces a binary/attempt that ignores `deploy` tokens — **must fail live 6-kernel admission**.

### Step 5B-2: Wire `tcb/wrela-admit/` and Delete `tcb/wrela-admit/src/lex_roundtrip.rs`

1. **`tcb/wrela-admit/src/cas/{records,mod}.rs` & `cas_write.rs`:**
   - Add `HeadSlot::Roundtrip` (`.cas/heads/roundtrip`), `ReceiptKind::RoundtripAdmission`, `InstallKind::Roundtrip`.
   - Add `verify_roundtrip_head_for_admit`, `admit_verified_roundtrip`, `recover_roundtrip_head`, and wire `Roundtrip` into `check_recovery_invariant_unlocked` and `list_verified_heads_unlocked`.
2. **`tcb/wrela-admit/src/elf.rs`:**
   - Add extended roundtrip ELF64 builder and runner matching `WrelaCore.Grammar` (`ROUNDTRIP_CODE_BASE = 0x8000_2000`, `ROUNDTRIP_MAX_CODE_WORDS = 65_536`, `ROUNDTRIP_RAM_END = 0x6040_0000`, `ROUNDTRIP_INIT_SP = 0x603F_FFF0`, `PT_LOAD` `p_filesz = wire.len()`, `p_memsz = 0x2040_0000` demand-zero BSS, `decode_roundtrip_program_bytes`, `run_roundtrip_qemu` inside `bwrap --seccomp 0`).
3. **`tcb/wrela-admit/src/challenge.rs`:**
   - Add `ROUNDTRIP_DEF_NAMES`, `ROUNDTRIP_THEOREM_NAMES`, balanced-tree `emit_roundtrip_challenge_lean` (zero extra top-level defs; `<= 256`-word chunks in balanced `++` inside `roundtrip_words_exact`), and `validate_roundtrip_cost_ceiling`.
4. **`tcb/wrela-admit/src/spec_bind.rs`:**
   - Refactor to decode directly from 6-kernel-certified `beh_tlv` + `dep_tlv` + `child_tlvs` word streams (hashing `Challenge.lean` plaintext strings with `sha256` to match TLV `Digest`s), removing **all** imports from `lex_roundtrip.rs`.
5. **`tcb/wrela-admit/src/main.rs` & `comparator/{mod,inspect}.rs`:**
   - Add `admit-roundtrip` (supporting `--stdlib-source`/`--stdlib-olean`) and `recover --roundtrip`.
   - Wire `verify_cli_roundtrip` to frame `encodeRoundtripInput` and execute 6-kernel-verified `.cas/heads/roundtrip` via `run_roundtrip_qemu` fail-closed (rejecting any `--vocab-source` overlapping `.cas/`, computing `BehaviorId`/`DeployId` directly from certified TLVs + `defaults`).
   - Remove `mod lex_roundtrip;` and update `ChallengeCheck` to accept the certified TLV struct instead of `lex_roundtrip::VerifiedSpec`.
6. **Delete `tcb/wrela-admit/src/lex_roundtrip.rs` completely.**
7. **Update `scripts/tcb_manifest.json`** (remove `lex_roundtrip.rs`) and **`tooling/wrela-cli/tests/lex_roundtrip_tests.rs`** (exercise the live `.cas/heads/roundtrip` path).

### Step 5B-3: Resolve Phase 5 `check_tcb_boundaries.py --phase 5` / `--strict` Violations Honestly

Running `python3 scripts/check_tcb_boundaries.py --phase 5` currently reports **5 violations** (0 structural/security violations; 1 path + 4 LOC ceilings):

| Rule | Current | Phase 5 Ceiling | Root Cause & Remediation Notes |
|---|---:|---:|---|
| `forbidden_path` | `tcb/wrela-admit/src/lex_roundtrip.rs` exists | must not exist | Resolved automatically when Step 5B-2 deletes `lex_roundtrip.rs`. |
| `max_core_lean_loc` | `38,017` | `34,000` | `lean/core` without `Grammar.lean` is `33,383` LOC; `Grammar.lean` is `4,634` LOC (many expanded multi-line `match`es and a 250-line `kwDigest` table). |
| `max_core_lean_def_loc` | `6,239` | `6,000` | Only `239` def lines over ceiling (`Grammar.lean` contributes `~300+` def lines). |
| `max_tier0a_rust_loc` | `5,498` (`4,800` after deleting `lex_roundtrip.rs`) | `3,000` | **Pre-existing before PR-5B** (`kernel_id.rs` 891, `spec_bind.rs` 576, `elf.rs` 548, `comparator/mod.rs` 509, `cas/records.rs` 459, `cas/mod.rs` 432, `comparator/inspect.rs` 430, `cas_write.rs` 266, `main.rs` 260, `json.rs` 203, `sha256.rs` 128, `challenge.rs` 85, `lib.rs` 13). |
| `max_serve_core_rust_loc` | `3,809` | `1,500` | **Pre-existing from PR-5A (`35006e0`)**: `lib.rs` 1990, `outbox.rs` 697, `sidecar.rs` 483, `secret.rs` 412, `main.rs` 227. |

> [!WARNING]
> Do **not** silently weaken `scripts/check_tcb_boundaries.py` ceilings! First check how much can be legitimately compacted/deduplicated (e.g., compacting `Grammar.lean` formatting without semantic changes, slimming `spec_bind.rs` once it decodes directly from certified TLVs, and deduplicating/compacting `tcb/wrela-admit/src` and `runtime/wrela-serve-core/src` while preserving readability and 100% of security invariants). If any ceiling genuinely requires recalibration because of real mandatory TCB requirements (e.g. `Grammar.lean` faithfully covering the full v2/v3/v4/v5 language + 6-kernel comparator + `outbox.wal` + secret isolation), surface the exact measurements explicitly to the user rather than changing ceilings silently.

### Step 5B-4: Live PR-5B Verification Gates on GCP

Before merging PR-5B onto `main`, verify ALL of the following live on GCP:
1. Fresh 6-kernel admission of `wrela_roundtrip.bin` into a clean `.cas/` via `wrela-admit admit-roundtrip`.
2. Certify **all 41 repo `.wrela` specs** live through `wrela-admit verify-roundtrip` using `.cas/heads/roundtrip` (zero false positives).
3. Verify **all 3 adversarial rejections live**:
   - Runtime `<` -> `<=` TLV tamper rejected by `wrela_roundtrip.bin`,
   - `cheat_roundtrip_accept_float.py` rejected by 6 kernels,
   - `cheat_roundtrip_ignore_deploy.py` rejected by 6 kernels.
4. Measure **10-run average certification latency** on `specs/v3/bytes_filter.wrela` (`<= 200 ms` per spec under sandboxed `qemu-riscv64`).
5. Run and pass:
   - `cargo fmt --check`
   - `bash scripts/run_guarded.sh cargo clippy --workspace --all-targets -- -D warnings`
   - `bash scripts/run_guarded.sh --mem 10G -- cargo test --workspace`
   - `bash scripts/run_guarded.sh lake build WrelaCore WrelaTargets WrelaCI`
   - `python3 scripts/check_tcb_boundaries.py --phase 5` and `--self-test`
   - Affected `./verify.sh` pillars on GCP.
6. Commit and merge PR-5B cleanly onto `main`.

---

## 4. Remaining Work — Complete PR-6 (Then STOP)

From `main` after PR-5B merges (see `docs/TCB_SEPARATION_PLAN.md`, Wave 6 / PR-6):

1. **Reorganize `specs/`** into domain folders: `algorithms/`, `machines/`, `streams/`, `targets/`, `vocabs/` (eliminating versioned `specs/v3/`, `specs/v4/`, etc.).
2. **Reorganize `cas_seed/`** into domain folders (eliminating version-numbered dirs `compiler_v1`, `v3_isa`, `v3_e2e_proofs`, `v3_proofs`, `v4_v5_proofs`, `v4_sechw_uc_proofs`, `cheats/v*`).
3. **Sync all proof/spec paths** across `cas_seed/`, Rust tests, and `scripts/`.
4. **Wire `./verify.sh --suite <core|extended|targets|stage2|roundtrip|cluster|runtime|all>`:**
   - Every suite runs live against real `wrela-admit`, `wrela_roundtrip.bin`, `wrela-serve-core`, live RV64 Cluster DST (`binary_executions > 0`), and mandatory `python3 scripts/check_tcb_boundaries.py --strict`. Zero mocks.
5. **Update docs:** `docs/ARCHITECTURE.md`, `docs/V3_PLUS_ROADMAP.md`, `docs/V3_V4_GRAMMAR_SPEC.md`, and `AGENTS.md` (verify zero broken file links).
6. **Prune stale worktrees and merged branches** (there are ~40 old `t3-*` worktrees in `git worktree list`).
7. **Run full PR-6 verification on GCP:**
   - `./verify.sh --suite all --jobs 3` (cold core `<= 300s`, peak RSS `<= 10 GiB`),
   - `bash scripts/run_guarded.sh cargo clippy --workspace --all-targets -- -D warnings`,
   - `bash scripts/run_guarded.sh --mem 10G -- cargo test --workspace`,
   - `python3 tooling/wrela-intent/wrela_intent_solver.py --self-test`,
   - `python3 scripts/check_tcb_boundaries.py --strict`.
8. **Commit and merge PR-6 cleanly onto `main`**, verify clean `git status` on `main`, run `wrela-gcp-exec --update-base`, and **STOP** (do not start `PX-00`+ of `docs/PRODUCTION_EXPANSION_PLAN.md` unless the user asks).

---

## 5. Operational Notes & Lessons Learned (Save Hours!)

### GCP VM Workflow (`wrela-gcp-exec`)
- Always run heavy Lean/Cargo/verify builds on GCP (`wrela-gcp-exec --name <ws> -- ...`) wrapped with `bash scripts/run_guarded.sh` (or `--mem 10G --`).
- **Never run two concurrent `wrela-gcp-exec` commands against the same workspace** (their rsync/lock will collide).
- The GCP VM does **not** have `rg`; use `grep -E` on remote commands.
- All 6 kernels live in `/home/ryanwible/.elan/toolchains/leanprover--lean4---v4.37.1/bin`:
  - `lean`
  - `leanchecker-paranoid --silent --from-export <file.export>`
  - `lean4lean --import <file.export>` (`-v` prints each decl checked)
  - `nanoda_bin <nanoda_config.json>` (**takes a JSON config file, not the raw `.export`!** See `build_nanoda_config_json` in `tcb/wrela-admit/src/comparator/mod.rs`)
  - `con-leche --jobs=2 <file.export>`
  - `con-ron --jobs=2 <file.export>`
- Pre-built verified `.olean`/`.export` artifacts for `MiniImpCompiler`, `CoreFVM`, `CoreF`, `CoreFComb`, `CoreFWire`, and `CoreFSlice` are currently cached on GCP workspace `px5b-verified` under `.scratch/roundtrip-libs.MF2Nxq/` (can be rebuilt from scratch anytime via `wrela-admit verify-stdlib`).

### Sandbox (`bwrap`) Warning
- **Use the real system `/usr/bin/bwrap` on standard `PATH`!** Do **not** shadow `bwrap` with custom `PATH` wrappers or seccomp filters around `lean` (an earlier experiment adding a custom `lean.bpf` broke `fchmod`/`fork` in `admit_bin_tests` and `cli_tests`). Real `/usr/bin/bwrap` works out-of-the-box on GCP for all `wrela-admit` and `wrela-cli` tests.

### Avoiding `lean4lean` & Lean OOM Pitfalls in Generated Proofs
- **Chained `let` + `simp only [List.append_assoc]` causes multi-GB OOM in Lean.** Use `set`/`generalize` + single-step `wire_shift` / `List.append_assoc` rewrites instead (see `CoreFComb.lean:1031-1255`).
- **`lean4lean` stalls when `simp` pushes `evalZero` across unrolled loops or deep `MRegs` updates.** Split compound statements into 3-part `.seq pre (.seq mid post)` and rewrite step-by-step with `rw [evalZero_seq, hPre]; dsimp only` while keeping intermediate states abstract.
- To diagnose any slow declaration in `lean4lean`, run:
  ```sh
  stdbuf -oL lean4lean -v --import <file.export>
  ```
- **Re-running the 41-spec Lean corpus check:**
  ```sh
  rm -rf /tmp/wrela_rt_fix && mkdir -p /tmp/wrela_rt_fix
  WRELA_ROUNDTRIP_FIXTURES=/tmp/wrela_rt_fix \
    cargo test -p wrela-cli --test lex_roundtrip_tests all_41_repo_specs_pass_lex_roundtrip_with_zero_false_positives
  bash scripts/run_guarded.sh lake env lean --run lean/ci/WrelaCI/Roundtrip.lean /tmp/wrela_rt_fix
  ```
