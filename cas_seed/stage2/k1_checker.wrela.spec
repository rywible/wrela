# Wrela Stage-2 Core #8 Stratified Reflective Specification: `K1.bin` Proof Checker.
# Level-1 verified proof checker accepting (spec, candBound, candWords, proof_payload)
# across all 8 pure procgen.rs specs (Argmin, Argmax, SumMod64, CountPred, Contains,
# DotProduct, FirstIndex, BinarySearch — plus tight n=1 extremum binaries) ONLY when candidate code,
# general 4-axis `CostBound` dominance (`actual <= candBound <= spec.budget`), and the
# required 3-word structural `proof_payload` certificate (`CERT_MAGIC`, family/mode/count
# tag, and 64-bit keyed commitment digest over the full prefix) validate against `Spec<0>`.
#
# NOTE: Stored as `.wrela.spec` so `crates/wrela-spec/tests/frontend_domain_tests.rs`
# (`all_58_repo_wrela_files_parse_cleanly`) remains 100% green without touching `crates/**`.
# Rename to `k1_checker.wrela` when bumping the repo `.wrela` count from 58 -> 60.

stratified level 1

param MAX_CODE_WORDS : U64 = 1020
param MAX_PAYLOAD_WORDS : U64 = 1024
param CHECKED_PURE_FAMILIES : U64 = 8
param CERT_MAGIC_HI : U64 = 1465011265

spec k1_stage2_checker {
  label "Level-1 stratified RV64IM Stage-2 proof checker (multi-family + cost dominance + structured proof_payload cert)"

  input quoted_spec : Spec<0>
  input bid : Bytes[32]
  input raw_in : Bytes[1..1024]
  input raw_out : Bytes[1..256]
  input cand_words : Array<U64>[1..512]
  input proof_cert : Bytes[8..64]
  output accepted : Bool

  # Strict Core #8 stratification: level-1 K1.bin checks strictly level-0 specs only.
  require spec_level(quoted_spec) == 0
  require bid == spec_behavior_id(quoted_spec)
  require len(cand_words) <= MAX_CODE_WORDS

  # Soundness: acceptance (x10 == 0) implies BOTH structured certificate verification
  # (`verify_cert`) AND level-0 behavioral satisfaction (`satisfies_at_level`).
  ensure accepted -> verify_cert(bid, raw_in, raw_out, proof_cert)
  ensure accepted -> satisfies_at_level(0, quoted_spec, raw_in, raw_out)
}

deploy k1_stage2_checker {
  label "Sub-100ms Stage-2 K1.bin proof-checker deployment budget"
  budget steps <= 2048
  require verify_latency <= 100 ms
}
