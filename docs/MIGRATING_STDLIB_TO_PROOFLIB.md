# Migrating Legacy `.cas/heads/stdlib` Proof Libraries to `.cas/heads/prooflib`

## Overview

Starting in Wave 1 (`PX-10`, Contract C), Wrela separates **specification packages** ("the what") from **Lean proof libraries** ("the how") across two distinct, typed, versioned CAS heads:

| Concept | CAS Head | `InstallKind` | `ReceiptKind` | Manifest Schema |
|---|---|---|---|---|
| **Official `stdlib` (spec packages)** | `.cas/heads/stdlib` | `spec_stdlib_head` | `spec_stdlib_admission` | `wrela.spec_stdlib_manifest.v1` (`schema_version = 1`) |
| **Open `prooflib` (Lean proof libraries)** | `.cas/heads/prooflib` | `prooflib_head` | `prooflib_admission` | `wrela.prooflib_manifest.v1` (`schema_version = 1`) |
| **Legacy proof library (pre-PX-10)** | `.cas/heads/stdlib` | `stdlib_head` | `stdlib_admission` | `stdlib_manifest` (`schema_version = 2`) |

### Anti-Aliasing Guarantee (Fail-Closed)

Wrela **never** silently reinterprets a legacy proof head (`stdlib_head` / `stdlib_manifest`) at `.cas/heads/stdlib` as a curated `SpecStdlibManifest`, nor does it silently alias `.cas/heads/stdlib` as `.cas/heads/prooflib`.

If a CAS store contains an unmigrated legacy proof library at `.cas/heads/stdlib`, `wrela stdlib`, `wrela prooflib`, `wrela distill`, `wrela gc`, and `wrela ls` fail closed with `MigrationRequired`.

---

## Standard Migration Procedure

1. **Check store status:**
   ```sh
   wrela capabilities --cas .cas --json
   ```
   Look for `"stdlib_migration_required": true`.

2. **Run the locked, crash-recoverable migration:**
   ```sh
   wrela migrate-stdlib-heads --cas .cas --json
   ```
   (Or directly via the Tier 0A binary: `wrela-admit migrate-stdlib-heads --cas .cas --root . --json`.)

3. **What the migration does atomically under the exclusive CAS lock (`.cas/lock`):**
   - **Phase 1 (`ValidatedLegacy`):** Cryptographically verifies the entire legacy `stdlib_head` `InstallRecord` lineage, `StdlibAdmission` 6-kernel receipt, `StdlibManifest` DAG, and every module object (`source`, `.olean`, `.export`). Computes the deterministic `ProoflibManifest`, `ProoflibAdmission` receipt, and `prooflib_head` `InstallRecord` (whose `prev_record_digest` links directly to the legacy `stdlib_head` record so zero history is lost). Writes and fsyncs the checksummed journal `.cas/heads/.stdlib_migration.journal`.
   - **Phase 2 (`ProoflibInstalled`):** Writes the `ProoflibManifest`, `ProoflibAdmission` receipt, `InstallRecord`, and `.cas/heads/prooflib` (`fsync` + directory `fsync`), then advances the journal to `ProoflibInstalled`.
   - **Phase 3 (`LegacyRetired`):** Re-verifies `.cas/heads/prooflib`, removes the legacy `.cas/heads/stdlib` pointer (`dir-fsync`), and advances the journal to `LegacyRetired`.
   - **Phase 4 (`Completed`):** Marks the journal `Completed`, removes `.cas/heads/.stdlib_migration.journal` (`dir-fsync`), and re-verifies `.cas/heads/prooflib`.

4. **Verify post-migration health:**
   ```sh
   wrela prooflib --cas .cas --json
   wrela stdlib --cas .cas --json
   wrela gc --dry-run --cas .cas --json
   ```
   - `wrela prooflib` reports `"installed": true`, `"migrated_from_legacy": true`, and the full preserved `lineage_len`.
   - `wrela stdlib` reports `"installed": false` (ready for curated `SpecStdlibManifest` installation).
   - Prior admitted app receipts remain 100% valid — updating `.cas/heads/prooflib` later never invalidates any prior app receipt.

5. **Optionally install curated spec packages into `.cas/heads/stdlib`:**
   - Official `std` / `std.*` packages require an authorized publisher policy and key:
     ```sh
     wrela stdlib install --from-dir stdlib/ \
       --official-policy <policy.json> \
       --official-publisher-key <key.bin> \
       --cas .cas --json
     ```
   - Third-party / user spec packages under non-`std.*` namespaces (e.g. `acme.ledger`) require no official key:
     ```sh
     wrela stdlib install --package acme.ledger --version 1.0.0 \
       --source path/to/ledger.wrela --cas .cas --json
     ```

---

## Crash Recovery & Rescue Guide

### Interrupted Migration (`MigrationRequired` mentioning `.stdlib_migration.journal`)

If power loss, `SIGKILL`, or an I/O error interrupts `migrate-stdlib-heads` at **any** phase (`ValidatedLegacy`, `ProoflibInstalled`, `LegacyRetired`, or `Completed`):

1. **Do NOT manually delete `.cas/heads/.stdlib_migration.journal` or `.cas/heads/stdlib`.**
2. Simply re-run:
   ```sh
   wrela migrate-stdlib-heads --cas .cas --json
   ```
   Migration is deterministic and idempotent: it verifies the journal's `journal_sha256` checksum and on-disk digests, resumes from the exact interrupted phase, and completes cleanly with `"status": "recovered"`.

### Tampered or Corrupt Migration Journal (`CorruptHead`)

Every migration journal carries a domain-separated `journal_sha256` checksum (`wrela.stdlib_migration_journal.v1`). If a journal file is corrupted or tampered with, Wrela refuses to run migration or CAS maintenance (`CorruptHead`).

Rescue steps:
1. Inspect the backup/filesystem health and verify `.cas/objects/` integrity.
2. Check whether `.cas/heads/prooflib` was already written and whether `.cas/heads/stdlib` still points to the legacy `stdlib_head`:
   - If `.cas/heads/stdlib` is intact and `.cas/heads/prooflib` does **not** exist, remove the corrupted journal and re-run `wrela migrate-stdlib-heads --cas .cas`.
   - If `.cas/heads/prooflib` already points to a valid `ProoflibAdmission` receipt whose `prev_record_digest` matches the legacy `stdlib_head` record, verify it with `wrela inspect prooflib --cas .cas`, remove the stale legacy `.cas/heads/stdlib` pointer and corrupt journal, then verify with `wrela prooflib --cas .cas` and `wrela gc --dry-run --cas .cas`.

### Mixed Dual Heads (`MixedHeadKind`)

If both an unmigrated legacy `stdlib_head` at `.cas/heads/stdlib` AND an active `.cas/heads/prooflib` exist without a valid migration journal, Wrela fails closed with `MixedHeadKind`.

Rescue steps:
1. Inspect `.cas/heads/prooflib` (`wrela inspect prooflib --cas .cas --json`) to confirm whether it already incorporates the legacy lineage.
2. Never overwrite `.cas/heads/stdlib` with a legacy `StdlibAdmission` receipt (`wrela recover-stdlib` strictly rejects legacy `StdlibAdmission` receipts).
3. Restore the store from a verified backup or recover the intended `ProoflibAdmission` receipt via `wrela recover-prooflib --receipt <prooflib_receipt_id> --reason "<audit note>" --cas .cas`.

### Recovering a Missing Head After Deletion

- **Missing `.cas/heads/prooflib`:**
  ```sh
  wrela recover-prooflib --receipt <prooflib_receipt_id> --reason "restore prooflib head" --cas .cas --json
  ```
- **Missing `.cas/heads/stdlib` (curated spec stdlib):**
  ```sh
  wrela recover-stdlib --receipt <spec_stdlib_receipt_id> --reason "restore spec stdlib head" --cas .cas --json
  ```
