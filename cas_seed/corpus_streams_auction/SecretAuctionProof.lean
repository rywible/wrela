/-
  Zero-sorry branchless RV64IM proof, paired-run `DeclassifyingNI`, and mandatory
  negative refutations for `specs/machines/secret_auction.wrela`.

  Observation-Model Scope Note:
  All constant-observation and noninterference theorems in this module are proved
  directly over the architectural RV64IM trace semantics `WrelaCore.Core.HyperProbReflect.stepNWithObs`,
  whose per-step observation `ObsEvent` records:
    (1) fetched program counter `pc : U64` (exact control-flow trace),
    (2) effective memory address `memAddr : Option U64` (exact load/store address trace),
    (3) variable-latency operands `varLatencyOps : Option (U64 × U64)` (`none` for all RV64I ops),
    (4) 4-axis instruction cost vector `cost : CostVec`.
  This establishes architectural control-flow, memory-address, and instruction-cost
  noninterference modulo the declared `close` release of `(winner_id, clearing_price)`.
  Physical microarchitectural side channels outside the RV64IM ISA model (e.g., analog
  power/EM emanations or host-CPU speculative execution) are explicitly outside this
  theorem's scope.

  Proves:
  1. All five canonical RV64IM admission obligations (`candidate_words_exact`,
     `candidate_cost_exact`, `candidate_total_correct`, `candidate_budget_ok`,
     `spec_non_vacuous`), including `no_seed = "true"`.
  2. Paired-run `WrelaCore.Core.RelationalContract.DeclassifyingNI` over
     `WrelaCore.Core.HyperProbReflect.stepNWithObs` (and `HyperProbReflect.ConstantTimeNI`
     for pre-close secret-independent observation traces) on the real 150-instruction
     branchless RV64IM binary:
     - Before `close` (`open`, `submit_bid`), ZERO information about secret bids leaks
       into public state, public replies, public effects, or RV64IM `ObsEvent` traces.
     - After `close` (`close`, `reveal_winner`), ONLY the declared release projection
       `(winner_id, clearing_price)` is released; losing bids remain completely hidden.
  3. Mandatory negative refutations:
     - `neg_disclosure_before_close_rejected`: buggy auction returning current highest
       bid during the open stage violates `RelationalContract.DeclassifyingNI`.
     - `neg_secret_dependent_observation_rejected`: buggy RV64IM binary branching on a
       secret bid violates `HyperProbReflect.ConstantTimeNI` and paired-run
       `RelationalContract.DeclassifyingNI` over `stepNWithObs`.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaCore.Core.HyperProbReflect

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.Canonical

set_option maxRecDepth 2000

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "secret_auction", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "status", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "winner_id", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "clearing_price", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bid_count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "bid0", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "bid1", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "bid2", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "bid3", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "open", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), changes := ["status"], emits := [{ name := "auction_opened", args := [(WrelaCore.Core.Canonical.CanonExpr.next "status")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) }, { name := "submit_bid", params := [{ name := "bidder", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "secret_bid", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "bidder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "secret_bid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000))), changes := ["bid_count", "bid0", "bid1", "bid2", "bid3"], emits := [{ name := "bid_recorded", args := [(WrelaCore.Core.Canonical.CanonExpr.var "bidder"), (WrelaCore.Core.Canonical.CanonExpr.next "bid_count")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.next "bid_count")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid_count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "bidder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "secret_bid") (WrelaCore.Core.Canonical.CanonExpr.old "bid0"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "bidder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "secret_bid") (WrelaCore.Core.Canonical.CanonExpr.old "bid1"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "bidder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "secret_bid") (WrelaCore.Core.Canonical.CanonExpr.old "bid2"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "bidder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "secret_bid") (WrelaCore.Core.Canonical.CanonExpr.old "bid3")))))))) }, { name := "close", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), changes := ["status", "winner_id", "clearing_price"], emits := [{ name := "auction_closed", args := [(WrelaCore.Core.Canonical.CanonExpr.next "winner_id"), (WrelaCore.Core.Canonical.CanonExpr.next "clearing_price")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.letE "v1" (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid1") (WrelaCore.Core.Canonical.CanonExpr.old "bid0")) (WrelaCore.Core.Canonical.CanonExpr.old "bid1") (WrelaCore.Core.Canonical.CanonExpr.old "bid0")) (WrelaCore.Core.Canonical.CanonExpr.letE "w1" (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid1") (WrelaCore.Core.Canonical.CanonExpr.old "bid0")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.letE "v2" (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid2") (WrelaCore.Core.Canonical.CanonExpr.var "v1")) (WrelaCore.Core.Canonical.CanonExpr.old "bid2") (WrelaCore.Core.Canonical.CanonExpr.var "v1")) (WrelaCore.Core.Canonical.CanonExpr.letE "w2" (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid2") (WrelaCore.Core.Canonical.CanonExpr.var "v1")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "w1")) (WrelaCore.Core.Canonical.CanonExpr.letE "v3" (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid3") (WrelaCore.Core.Canonical.CanonExpr.var "v2")) (WrelaCore.Core.Canonical.CanonExpr.old "bid3") (WrelaCore.Core.Canonical.CanonExpr.var "v2")) (WrelaCore.Core.Canonical.CanonExpr.letE "w3" (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid3") (WrelaCore.Core.Canonical.CanonExpr.var "v2")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3) (WrelaCore.Core.Canonical.CanonExpr.var "w2")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "winner_id") (WrelaCore.Core.Canonical.CanonExpr.var "w3")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "clearing_price") (WrelaCore.Core.Canonical.CanonExpr.var "v3")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.next "winner_id"))))))))))) }, { name := "reveal_winner", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)), changes := [], emits := [{ name := "winner_revealed", args := [(WrelaCore.Core.Canonical.CanonExpr.old "winner_id"), (WrelaCore.Core.Canonical.CanonExpr.old "clearing_price")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.old "winner_id")) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "winner_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.imp (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "winner_id") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "clearing_price") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "bid0") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "bid1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "bid2") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "bid3") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000000)))))))))], conserves := [], releases := [{ name := "winner_on_close", handler := "close", whenE := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.old "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), revealE := (WrelaCore.Core.Canonical.CanonExpr.next "winner_id") }, { name := "price_on_close", handler := "close", whenE := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.old "status") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), revealE := (WrelaCore.Core.Canonical.CanonExpr.next "clearing_price") }] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 160 }, maxEffects := 1, maxMemBytes := 8192, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("no_seed", "true")] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853403#32, 0x02053903#32, 0x02853983#32, 0x03053a03#32, 0x03853a83#32, 0x04060c63#32, 0x00100e13#32, 0x09c60863#32, 0x00200e13#32, 0x13c60e63#32, 0x00200e13#32, 0x1fc29863#32, 0x0008b023#32, 0x0068b423#32, 0x0078b823#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00030593#32, 0x00100613#32, 0x00008067#32, 0x1a029863#32, 0x00100293#32, 0x0008b023#32, 0x0058b423#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0x17c29663#32, 0x000f4eb7#32, 0x240e8e93#32, 0x17d47063#32, 0x00140413#32, 0x0006cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00e94f33#32, 0x01ff7f33#32, 0x01e94933#32, 0x0016cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00e9cf33#32, 0x01ff7f33#32, 0x01e9c9b3#32, 0x0026cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00ea4f33#32, 0x01ff7f33#32, 0x01ea4a33#32, 0x0036cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00eacf33#32, 0x01ff7f33#32, 0x01eacab3#32, 0x0008b023#32, 0x00d8b423#32, 0x0088b823#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00040593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0x0bc29c63#32, 0x00200293#32, 0x00000313#32, 0x00090393#32, 0x0133bfb3#32, 0x41f00fb3#32, 0x0133cf33#32, 0x01ff7f33#32, 0x01e3c3b3#32, 0x00100e93#32, 0x01d34f33#32, 0x01ff7f33#32, 0x01e34333#32, 0x0143bfb3#32, 0x41f00fb3#32, 0x0143cf33#32, 0x01ff7f33#32, 0x01e3c3b3#32, 0x00200e93#32, 0x01d34f33#32, 0x01ff7f33#32, 0x01e34333#32, 0x0153bfb3#32, 0x41f00fb3#32, 0x0153cf33#32, 0x01ff7f33#32, 0x01e3c3b3#32, 0x00300e93#32, 0x01d34f33#32, 0x01ff7f33#32, 0x01e34333#32, 0x0008b023#32, 0x0068b423#32, 0x0078b823#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00030593#32, 0x00100613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 40 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853403#32, 0x02053903#32, 0x02853983#32, 0x03053a03#32, 0x03853a83#32, 0x04060c63#32, 0x00100e13#32, 0x09c60863#32, 0x00200e13#32, 0x13c60e63#32, 0x00200e13#32, 0x1fc29863#32, 0x0008b023#32, 0x0068b423#32, 0x0078b823#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00030593#32, 0x00100613#32, 0x00008067#32, 0x1a029863#32, 0x00100293#32, 0x0008b023#32, 0x0058b423#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0x17c29663#32, 0x000f4eb7#32, 0x240e8e93#32, 0x17d47063#32, 0x00140413#32, 0x0006cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00e94f33#32, 0x01ff7f33#32, 0x01e94933#32, 0x0016cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00e9cf33#32, 0x01ff7f33#32, 0x01e9c9b3#32, 0x0026cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00ea4f33#32, 0x01ff7f33#32, 0x01ea4a33#32, 0x0036cf93#32, 0x001fbf93#32, 0x41f00fb3#32, 0x00eacf33#32, 0x01ff7f33#32, 0x01eacab3#32, 0x0008b023#32, 0x00d8b423#32, 0x0088b823#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00040593#32, 0x00100613#32, 0x00008067#32, 0x00100e13#32, 0x0bc29c63#32, 0x00200293#32, 0x00000313#32, 0x00090393#32, 0x0133bfb3#32, 0x41f00fb3#32, 0x0133cf33#32, 0x01ff7f33#32, 0x01e3c3b3#32, 0x00100e93#32, 0x01d34f33#32, 0x01ff7f33#32, 0x01e34333#32, 0x0143bfb3#32, 0x41f00fb3#32, 0x0143cf33#32, 0x01ff7f33#32, 0x01e3c3b3#32, 0x00200e93#32, 0x01d34f33#32, 0x01ff7f33#32, 0x01e34333#32, 0x0153bfb3#32, 0x41f00fb3#32, 0x0153cf33#32, 0x01ff7f33#32, 0x01e3c3b3#32, 0x00300e93#32, 0x01d34f33#32, 0x01ff7f33#32, 0x01e34333#32, 0x0008b023#32, 0x0068b423#32, 0x0078b823#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00000513#32, 0x00030593#32, 0x00100613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00883c23#32, 0x03283023#32, 0x03383423#32, 0x03483823#32, 0x03583c23#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 40 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 20 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

/-- Exact mathematical winner `(winner_id, clearing_price)` over 4 sealed bids with
    smallest-bidder-ID tie-breaking. -/
def computeWinner (b0 b1 b2 b3 : Word) : Word × Word :=
  let v1 := if b0.toNat < b1.toNat then b1 else b0
  let w1 := if b0.toNat < b1.toNat then 1#64 else 0#64
  let v2 := if v1.toNat < b2.toNat then b2 else v1
  let w2 := if v1.toNat < b2.toNat then 2#64 else w1
  let v3 := if v2.toNat < b3.toNat then b3 else v2
  let w3 := if v2.toNat < b3.toNat then 3#64 else w2
  (w3, v3)

theorem computeWinner_id_lt_4 (b0 b1 b2 b3 : Word) : (computeWinner b0 b1 b2 b3).1.toNat < 4 := by
  unfold computeWinner
  dsimp only
  split <;> split <;> split <;> decide

theorem computeWinner_price_le (b0 b1 b2 b3 : Word) (M : Nat)
    (h0 : b0.toNat ≤ M) (h1 : b1.toNat ≤ M) (h2 : b2.toNat ≤ M) (h3 : b3.toNat ≤ M) :
    (computeWinner b0 b1 b2 b3).2.toNat ≤ M := by
  unfold computeWinner
  dsimp only
  split <;> split <;> split <;> assumption

section SecretAuctionRv64Proof

private inductive ObsReg (s : MachineState) (rd : Reg) (v pc' : Word) (ev : ObsEvent) : Prop where
  | mk (s' : MachineState) (hstep : stepWithObs s = some (s', ev)) (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + ev.cost)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive ObsPC (s : MachineState) (pc' : Word) (ev : ObsEvent) : Prop where
  | mk (s' : MachineState) (hstep : stepWithObs s = some (s', ev)) (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + ev.cost)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive ObsMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (ev : ObsEvent) : Prop where
  | mk (s' : MachineState) (hstep : stepWithObs s = some (s', ev)) (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + ev.cost)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_obs_reg {s : MachineState} {rd : Reg} {v pc' : Word}
    {evPc : Word} {evMem : Option Word} {evCost : CostVec}
    (hstep : stepWithObs s = some (((s.setReg rd v).setPC pc').addCost evCost,
      { pc := evPc, memAddr := evMem, cost := evCost }))
    (hrd : rd ≠ .x0 := by decide) :
    ObsReg s rd v pc' { pc := evPc, memAddr := evMem, cost := evCost } :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_obs_pc {s : MachineState} {pc' : Word}
    {evPc : Word} {evMem : Option Word} {evCost : CostVec}
    (hstep : stepWithObs s = some ((s.setPC pc').addCost evCost,
      { pc := evPc, memAddr := evMem, cost := evCost })) :
    ObsPC s pc' { pc := evPc, memAddr := evMem, cost := evCost } :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_obs_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word}
    {evPc : Word} {evMem : Option Word} {evCost : CostVec}
    (hstep : stepWithObs s = some (((s.setMem m').setPC pc').addCost evCost,
      { pc := evPc, memAddr := evMem, cost := evCost })) :
    ObsMem s m' pc' { pc := evPc, memAddr := evMem, cost := evCost } :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_obs_ret {s : MachineState} {pc' : Word}
    {evPc : Word} {evMem : Option Word}
    (hstep : stepWithObs s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 },
      { pc := evPc, memAddr := evMem, cost := { branch := 1 } })) :
    ObsPC s pc' { pc := evPc, memAddr := evMem, cost := { branch := 1 } } :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by simp⟩

private theorem obs_alu_step {s s' : MachineState} {i : Instr}
    (hfetch : s.code s.pc = some (encode i))
    (hv : i.validEncoding)
    (hnomem : instrMemAddr s i = none)
    (hcost : instrCost i = { alu := 1 })
    (hstep : step s = some s')
    (hnovar : instrVarLatencyObs s i = none := by rfl) :
    stepWithObs s = some (s', { pc := s.pc, memAddr := none, cost := { alu := 1 } }) := by
  have h := stepWithObs_of_encode hfetch hv hstep
  rw [hnomem, hnovar, hcost] at h
  exact h

private theorem obs_ld_step {s s' : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (hstep : step s = some s') :
    stepWithObs s = some (s',
      { pc := s.pc, memAddr := some (s.getReg rs1 + BitVec.signExtend 64 imm), cost := { mem := 1 } }) :=
  stepWithObs_of_encode hfetch trivial hstep

private theorem obs_sd_step {s s' : MachineState} {rs1 rs2 : Reg} {imm : BitVec 12}
    (hfetch : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (hstep : step s = some s') :
    stepWithObs s = some (s',
      { pc := s.pc, memAddr := some (s.getReg rs1 + BitVec.signExtend 64 imm), cost := { mem := 1 } }) :=
  stepWithObs_of_encode hfetch trivial hstep

private theorem obs_br_step {s s' : MachineState} {i : Instr}
    (hfetch : s.code s.pc = some (encode i))
    (hv : i.validEncoding)
    (hnomem : instrMemAddr s i = none)
    (hcost : instrCost i = { branch := 1 })
    (hstep : step s = some s')
    (hnovar : instrVarLatencyObs s i = none := by rfl) :
    stepWithObs s = some (s', { pc := s.pc, memAddr := none, cost := { branch := 1 } }) := by
  have h := stepWithObs_of_encode hfetch hv hstep
  rw [hnomem, hnovar, hcost] at h
  exact h

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem add_one_imm (x : Word) : x + BitVec.signExtend 64 1#12 = x + 1#64 := rfl

private theorem pc_add4_idx (idx d : Nat) (h : 4 * (idx + d + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * (idx + d))) + 4#64 =
      CODE_BASE + BitVec.ofNat 64 (4 * (idx + (d + 1))) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pc_add4_idx0 (idx : Nat) (h : 4 * (idx + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + 4#64 =
      CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
  simpa using pc_add4_idx idx 0 h

private theorem stepNWithObs_append {m n : Nat} {s s1 s2 : MachineState} {tr1 tr2 : List ObsEvent}
    (h1 : stepNWithObs m s = some (s1, tr1))
    (h2 : stepNWithObs n s1 = some (s2, tr2)) :
    stepNWithObs (m + n) s = some (s2, tr1 ++ tr2) := by
  induction m generalizing s tr1 with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | succ k ih =>
    unfold stepNWithObs at h1
    cases hs : stepWithObs s with
    | none => simp only [hs] at h1; cases h1
    | some p =>
      rcases p with ⟨sMid, ev⟩
      cases hr : stepNWithObs k sMid with
      | none => simp only [hs, hr] at h1; cases h1
      | some q =>
        rcases q with ⟨sEnd, trRest⟩
        simp only [hs, hr, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        have hrec := ih hr
        rw [show k + 1 + n = (k + n) + 1 by omega]
        exact stepNWithObs_cons hs hrec

private theorem cmov_select (cond : Bool) (a b : Word) :
    a ^^^ ((a ^^^ b) &&& (0#64 - (if cond then 1#64 else 0#64))) = if cond then b else a := by
  cases cond
  · have h0 : (0#64 - 0#64 : Word) = 0#64 := by decide
    simp [h0]
  · simp only [↓reduceIte]
    have hall : (0#64 - 1#64 : Word) = BitVec.allOnes 64 := by decide
    rw [hall, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xori_sltiu_eq (bidder : Word) (slotImm : BitVec 12) :
    BitVec.ult (bidder ^^^ BitVec.signExtend 64 slotImm) (BitVec.signExtend 64 1#12) =
      (bidder == BitVec.signExtend 64 slotImm) := by
  have h1 : BitVec.signExtend 64 1#12 = 1#64 := by decide
  rw [h1]
  by_cases heq : bidder = BitVec.signExtend 64 slotImm
  · rw [heq, BitVec.xor_self, beq_self_eq_true]; decide
  · have hne0 : bidder ^^^ BitVec.signExtend 64 slotImm ≠ 0#64 := by
      intro hz
      apply heq
      have := congrArg (fun x => x ^^^ BitVec.signExtend 64 slotImm) hz
      simpa [BitVec.xor_assoc, BitVec.xor_self] using this
    have hpos : 1 ≤ (bidder ^^^ BitVec.signExtend 64 slotImm).toNat := by
      by_cases h0 : (bidder ^^^ BitVec.signExtend 64 slotImm).toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hne0
      · omega
    have hu : BitVec.ult (bidder ^^^ BitVec.signExtend 64 slotImm) 1#64 = false := by
      change decide ((bidder ^^^ BitVec.signExtend 64 slotImm).toNat < 1) = false
      exact decide_eq_false (by omega)
    rw [hu, beq_false_of_ne heq]

/-! ### Fixed Constant-Observation `ObsEvent` Traces (Zero Secret Dependence!) -/

def load8Trace : List ObsEvent :=
  [ { pc := CODE_BASE,          memAddr := some (IN_BASE + 0#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + 4#64,   memAddr := some (IN_BASE + 8#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + 8#64,  memAddr := some (IN_BASE + 16#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 12#64, memAddr := some (IN_BASE + 24#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 16#64, memAddr := some (IN_BASE + 32#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 20#64, memAddr := some (IN_BASE + 40#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 24#64, memAddr := some (IN_BASE + 48#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 28#64, memAddr := some (IN_BASE + 56#64), cost := { mem := 1 } } ]

def store8RetTrace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),        memAddr := some (OUT_BASE + 0#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)),  memAddr := some (OUT_BASE + 8#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)),  memAddr := some (OUT_BASE + 16#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)),  memAddr := some (OUT_BASE + 24#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)),  memAddr := some (OUT_BASE + 32#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)),  memAddr := some (OUT_BASE + 40#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)),  memAddr := some (OUT_BASE + 48#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7)),  memAddr := some (OUT_BASE + 56#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)),  memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 9)),  memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 10)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 11)), memAddr := none, cost := { branch := 1 } } ]

def bidCmovTrace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)), memAddr := none, cost := { alu := 1 } } ]

def argmaxStepTrace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)), memAddr := none, cost := { alu := 1 } } ]

def eff2Trace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := some (EFFECT_BASE + 0#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := some (EFFECT_BASE + 8#64), cost := { mem := 1 } } ]

def eff3Trace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := some (EFFECT_BASE + 0#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := some (EFFECT_BASE + 8#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)), memAddr := some (EFFECT_BASE + 16#64), cost := { mem := 1 } } ]

/-! ### Reusable `stepNWithObs` Gadgets -/

/-- Gadget 1: Load all 8 state words from `IN_BASE[0..7]` (`idx 0..7`). -/
private theorem exec_load8_obs (wSt wWin wPr wCnt wb0 wb1 wb2 wb3 cmd a0 a1 a2 : Word)
    (eT : Nat → Word) (sT : Nat → SeedOpst) :
    let st := [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3]
    let s0 := initMachineStateAtFrame standardFrame candidateWords st cmd a0 a1 a2 eT sT
    ∃ s8, stepNWithObs 8 s0 = some (s8, load8Trace) ∧
      s8.pc = CODE_BASE + 32#64 ∧
      s8.code = loadWords CODE_BASE candidateWords ∧
      s8.mem = initMemWords IN_BASE st ∧
      s8.cost = { alu := 0, mem := 8, branch := 0, mulDiv := 0 } ∧
      s8.getReg .x1 = HALT_ADDR ∧ s8.getReg .x5 = wSt ∧ s8.getReg .x6 = wWin ∧
      s8.getReg .x7 = wPr ∧ s8.getReg .x8 = wCnt ∧ s8.getReg .x12 = cmd ∧
      s8.getReg .x13 = a0 ∧ s8.getReg .x14 = a1 ∧ s8.getReg .x16 = OUT_BASE ∧
      s8.getReg .x17 = EFFECT_BASE ∧ s8.getReg .x18 = wb0 ∧ s8.getReg .x19 = wb1 ∧
      s8.getReg .x20 = wb2 ∧ s8.getReg .x21 = wb3 := by
  intro st s0
  have hc0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hp0 : s0.pc = CODE_BASE := rfl
  have hm0 : s0.mem = initMemWords IN_BASE st := rfl
  have hco0 : s0.cost = CostVec.zero := rfl
  have hL0 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 0#12) = wSt := by
    simpa [st] using readDword_initMemWords IN_BASE st 0 (by simp [st]) (by simp [st])
  have hL1 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 8#12) = wWin := by
    simpa [st] using readDword_initMemWords IN_BASE st 1 (by simp [st]) (by simp [st])
  have hL2 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 16#12) = wPr := by
    simpa [st] using readDword_initMemWords IN_BASE st 2 (by simp [st]) (by simp [st])
  have hL3 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 24#12) = wCnt := by
    simpa [st] using readDword_initMemWords IN_BASE st 3 (by simp [st]) (by simp [st])
  have hL4 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 32#12) = wb0 := by
    simpa [st] using readDword_initMemWords IN_BASE st 4 (by simp [st]) (by simp [st])
  have hL5 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 40#12) = wb1 := by
    simpa [st] using readDword_initMemWords IN_BASE st 5 (by simp [st]) (by simp [st])
  have hL6 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 48#12) = wb2 := by
    simpa [st] using readDword_initMemWords IN_BASE st 6 (by simp [st]) (by simp [st])
  have hL7 : readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.signExtend 64 56#12) = wb3 := by
    simpa [st] using readDword_initMemWords IN_BASE st 7 (by simp [st]) (by simp [st])
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_obs_reg (by
    have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
      rw [hc0, hp0]; simpa using fetch_at 0 (.LD .x5 .x10 0#12) rfl (by decide)
    have hst := obs_ld_step hf (step_LD s0 .x5 .x10 0#12 hf (by change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 0#12) 8 = true; decide))
    have hx10 : s0.getReg .x10 = IN_BASE := rfl
    rw [hp0, hm0, hx10, hL0, show IN_BASE + BitVec.signExtend 64 0#12 = IN_BASE + 0#64 by decide] at hst
    exact hst)
  rw [hc0] at hc1; rw [hm0] at hm1; rw [hco0] at hco1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_obs_reg (by
    have hf : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by
      rw [hc1, hp1]; exact fetch_at 1 (.LD .x6 .x10 8#12) rfl (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by rw [hr1]; rfl
    have hst := obs_ld_step hf (step_LD s1 .x6 .x10 8#12 hf (by rw [hx10]; decide))
    rw [hp1, hm1, hx10, hL1] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide,
           show IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + 8#64 by decide] using hst)
  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_obs_reg (by
    have hf : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by
      rw [hc2, hp2]; exact fetch_at 2 (.LD .x7 .x10 16#12) rfl (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by rw [hr2]; simp [hr1]; rfl
    have hst := obs_ld_step hf (step_LD s2 .x7 .x10 16#12 hf (by rw [hx10]; decide))
    rw [hp2, hm2, hx10, hL2] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
           show IN_BASE + BitVec.signExtend 64 16#12 = IN_BASE + 16#64 by decide] using hst)
  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_obs_reg (by
    have hf : s3.code s3.pc = some (encode (.LD .x8 .x10 24#12)) := by
      rw [hc3, hp3]; exact fetch_at 3 (.LD .x8 .x10 24#12) rfl (by decide)
    have hx10 : s3.getReg .x10 = IN_BASE := by rw [hr3]; simp [hr2, hr1]; rfl
    have hst := obs_ld_step hf (step_LD s3 .x8 .x10 24#12 hf (by rw [hx10]; decide))
    rw [hp3, hm3, hx10, hL3] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
           show IN_BASE + BitVec.signExtend 64 24#12 = IN_BASE + 24#64 by decide] using hst)
  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_obs_reg (by
    have hf : s4.code s4.pc = some (encode (.LD .x18 .x10 32#12)) := by
      rw [hc4, hp4]; exact fetch_at 4 (.LD .x18 .x10 32#12) rfl (by decide)
    have hx10 : s4.getReg .x10 = IN_BASE := by rw [hr4]; simp [hr3, hr2, hr1]; rfl
    have hst := obs_ld_step hf (step_LD s4 .x18 .x10 32#12 hf (by rw [hx10]; decide))
    rw [hp4, hm4, hx10, hL4] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
           show IN_BASE + BitVec.signExtend 64 32#12 = IN_BASE + 32#64 by decide] using hst)
  rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_obs_reg (by
    have hf : s5.code s5.pc = some (encode (.LD .x19 .x10 40#12)) := by
      rw [hc5, hp5]; exact fetch_at 5 (.LD .x19 .x10 40#12) rfl (by decide)
    have hx10 : s5.getReg .x10 = IN_BASE := by rw [hr5]; simp [hr4, hr3, hr2, hr1]; rfl
    have hst := obs_ld_step hf (step_LD s5 .x19 .x10 40#12 hf (by rw [hx10]; decide))
    rw [hp5, hm5, hx10, hL5] at hst
    simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide,
           show IN_BASE + BitVec.signExtend 64 40#12 = IN_BASE + 40#64 by decide] using hst)
  rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
  obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_obs_reg (by
    have hf : s6.code s6.pc = some (encode (.LD .x20 .x10 48#12)) := by
      rw [hc6, hp6]; exact fetch_at 6 (.LD .x20 .x10 48#12) rfl (by decide)
    have hx10 : s6.getReg .x10 = IN_BASE := by rw [hr6]; simp [hr5, hr4, hr3, hr2, hr1]; rfl
    have hst := obs_ld_step hf (step_LD s6 .x20 .x10 48#12 hf (by rw [hx10]; decide))
    rw [hp6, hm6, hx10, hL6] at hst
    simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide,
           show IN_BASE + BitVec.signExtend 64 48#12 = IN_BASE + 48#64 by decide] using hst)
  rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
  obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_obs_reg (by
    have hf : s7.code s7.pc = some (encode (.LD .x21 .x10 56#12)) := by
      rw [hc7, hp7]; exact fetch_at 7 (.LD .x21 .x10 56#12) rfl (by decide)
    have hx10 : s7.getReg .x10 = IN_BASE := by rw [hr7]; simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
    have hst := obs_ld_step hf (step_LD s7 .x21 .x10 56#12 hf (by rw [hx10]; decide))
    rw [hp7, hm7, hx10, hL7] at hst
    simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide,
           show IN_BASE + BitVec.signExtend 64 56#12 = IN_BASE + 56#64 by decide] using hst)
  rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
  refine ⟨s8, ?_, hp8, hc8, hm8, by rw [hco8]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1],
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2],
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3],
    by rw [hr8]; simp [hr7, hr6, hr5, hr4],
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl,
    by rw [hr8]; simp [hr7, hr6, hr5],
    by rw [hr8]; simp [hr7, hr6],
    by rw [hr8]; simp [hr7],
    by rw [hr8]; rfl⟩
  exact stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3
    (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6
      (stepNWithObs_cons hs7 (stepNWithObs_cons hs8 rfl)))))))

/-- Gadget 2: Store all 8 state words to `OUT_BASE[0..7]`, set `(x10, x11, x12)`, and halt (`JALR`).
    Preserves `EFFECT_BASE[0..2]` untouched! -/
private theorem exec_store8_ret_obs (s : MachineState) (idx : Nat)
    (statusImm effImm replyImm : BitVec 12) (replySrc : Reg)
    (wSt wWin wPr wCnt wb0 wb1 wb2 wb3 : Word)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hb : 4 * (idx + 12) < 2 ^ 64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = wSt) (hx6 : s.getReg .x6 = wWin)
    (hx7 : s.getReg .x7 = wPr) (hx8 : s.getReg .x8 = wCnt)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx18 : s.getReg .x18 = wb0) (hx19 : s.getReg .x19 = wb1)
    (hx20 : s.getReg .x20 = wb2) (hx21 : s.getReg .x21 = wb3)
    (hReplyNotX10 : replySrc ≠ .x10)
    (h0  : candidateWords[idx]? = some (encode (.SD .x16 .x5 0#12)))
    (h1  : candidateWords[idx + 1]? = some (encode (.SD .x16 .x6 8#12)))
    (h2  : candidateWords[idx + 2]? = some (encode (.SD .x16 .x7 16#12)))
    (h3  : candidateWords[idx + 3]? = some (encode (.SD .x16 .x8 24#12)))
    (h4  : candidateWords[idx + 4]? = some (encode (.SD .x16 .x18 32#12)))
    (h5  : candidateWords[idx + 5]? = some (encode (.SD .x16 .x19 40#12)))
    (h6  : candidateWords[idx + 6]? = some (encode (.SD .x16 .x20 48#12)))
    (h7  : candidateWords[idx + 7]? = some (encode (.SD .x16 .x21 56#12)))
    (h8  : candidateWords[idx + 8]? = some (encode (.ADDI .x10 .x0 statusImm)))
    (h9  : candidateWords[idx + 9]? = some (encode (.ADDI .x11 replySrc replyImm)))
    (h10 : candidateWords[idx + 10]? = some (encode (.ADDI .x12 .x0 effImm)))
    (h11 : candidateWords[idx + 11]? = some (encode (.JALR .x0 .x1 0#12))) :
    ∃ s', stepNWithObs 12 s = some (s', store8RetTrace idx) ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 3, mem := 8, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      s'.getReg .x11 = s.getReg replySrc + BitVec.signExtend 64 replyImm ∧
      s'.getReg .x12 = BitVec.signExtend 64 effImm ∧
      readOutWordsAt standardFrame.outBase s'.mem 8 = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] ∧
      readDword s'.mem EFFECT_BASE = readDword s.mem EFFECT_BASE ∧
      readDword s'.mem (EFFECT_BASE + 8#64) = readDword s.mem (EFFECT_BASE + 8#64) ∧
      readDword s'.mem (EFFECT_BASE + 16#64) = readDword s.mem (EFFECT_BASE + 16#64) := by
  have f0 : s.code s.pc = some (encode (.SD .x16 .x5 0#12)) := by rw [hsc, hpc]; exact fetch_at idx _ h0 (by omega)
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_obs_mem (by
    have hst := obs_sd_step f0 (step_SD s .x16 .x5 0#12 f0 (by rw [hx16]; decide))
    rw [hpc, hx16, hx5] at hst
    simpa [pc_add4_idx0 idx (by omega), show OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + 0#64 by decide] using hst)
  rw [hsc] at hc1
  have f1 : s1.code s1.pc = some (encode (.SD .x16 .x6 8#12)) := by rw [hc1, hp1]; exact fetch_at (idx + 1) _ h1 (by omega)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_obs_mem (by
    have hst := obs_sd_step f1 (step_SD s1 .x16 .x6 8#12 f1 (by rw [hr1, hx16]; decide))
    rw [hp1, hr1, hx16, hr1, hx6] at hst
    simpa [pc_add4_idx idx 1 (by omega), show OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + 8#64 by decide] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  have f2 : s2.code s2.pc = some (encode (.SD .x16 .x7 16#12)) := by rw [hc2, hp2]; exact fetch_at (idx + 2) _ h2 (by omega)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_obs_mem (by
    have hst := obs_sd_step f2 (step_SD s2 .x16 .x7 16#12 f2 (by rw [hr2, hr1, hx16]; decide))
    rw [hp2, hr2, hr1, hx16, hr2, hr1, hx7] at hst
    simpa [pc_add4_idx idx 2 (by omega), show OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + 16#64 by decide] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  have f3 : s3.code s3.pc = some (encode (.SD .x16 .x8 24#12)) := by rw [hc3, hp3]; exact fetch_at (idx + 3) _ h3 (by omega)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_obs_mem (by
    have hst := obs_sd_step f3 (step_SD s3 .x16 .x8 24#12 f3 (by rw [hr3, hr2, hr1, hx16]; decide))
    rw [hp3, hr3, hr2, hr1, hx16, hr3, hr2, hr1, hx8] at hst
    simpa [pc_add4_idx idx 3 (by omega), show OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + 24#64 by decide] using hst)
  rw [hc3] at hc4; rw [hco3] at hco4
  have f4 : s4.code s4.pc = some (encode (.SD .x16 .x18 32#12)) := by rw [hc4, hp4]; exact fetch_at (idx + 4) _ h4 (by omega)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_obs_mem (by
    have hst := obs_sd_step f4 (step_SD s4 .x16 .x18 32#12 f4 (by rw [hr4, hr3, hr2, hr1, hx16]; decide))
    rw [hp4, hr4, hr3, hr2, hr1, hx16, hr4, hr3, hr2, hr1, hx18] at hst
    simpa [pc_add4_idx idx 4 (by omega), show OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + 32#64 by decide] using hst)
  rw [hc4] at hc5; rw [hco4] at hco5
  have f5 : s5.code s5.pc = some (encode (.SD .x16 .x19 40#12)) := by rw [hc5, hp5]; exact fetch_at (idx + 5) _ h5 (by omega)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_obs_mem (by
    have hst := obs_sd_step f5 (step_SD s5 .x16 .x19 40#12 f5 (by rw [hr5, hr4, hr3, hr2, hr1, hx16]; decide))
    rw [hp5, hr5, hr4, hr3, hr2, hr1, hx16, hr5, hr4, hr3, hr2, hr1, hx19] at hst
    simpa [pc_add4_idx idx 5 (by omega), show OUT_BASE + BitVec.signExtend 64 40#12 = OUT_BASE + 40#64 by decide] using hst)
  rw [hc5] at hc6; rw [hco5] at hco6
  have f6 : s6.code s6.pc = some (encode (.SD .x16 .x20 48#12)) := by rw [hc6, hp6]; exact fetch_at (idx + 6) _ h6 (by omega)
  obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_obs_mem (by
    have hst := obs_sd_step f6 (step_SD s6 .x16 .x20 48#12 f6 (by rw [hr6, hr5, hr4, hr3, hr2, hr1, hx16]; decide))
    rw [hp6, hr6, hr5, hr4, hr3, hr2, hr1, hx16, hr6, hr5, hr4, hr3, hr2, hr1, hx20] at hst
    simpa [pc_add4_idx idx 6 (by omega), show OUT_BASE + BitVec.signExtend 64 48#12 = OUT_BASE + 48#64 by decide] using hst)
  rw [hc6] at hc7; rw [hco6] at hco7
  have f7 : s7.code s7.pc = some (encode (.SD .x16 .x21 56#12)) := by rw [hc7, hp7]; exact fetch_at (idx + 7) _ h7 (by omega)
  obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_obs_mem (by
    have hst := obs_sd_step f7 (step_SD s7 .x16 .x21 56#12 f7 (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16]; decide))
    rw [hp7, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx21] at hst
    simpa [pc_add4_idx idx 7 (by omega), show OUT_BASE + BitVec.signExtend 64 56#12 = OUT_BASE + 56#64 by decide] using hst)
  rw [hc7] at hc8; rw [hco7] at hco8
  have f8 : s8.code s8.pc = some (encode (.ADDI .x10 .x0 statusImm)) := by rw [hc8, hp8]; exact fetch_at (idx + 8) _ h8 (by omega)
  obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_obs_reg (by
    have hst := obs_alu_step f8 trivial rfl rfl (step_ADDI s8 .x10 .x0 statusImm f8)
    rw [hp8] at hst
    simpa [pc_add4_idx idx 8 (by omega)] using hst)
  rw [hc8] at hc9; rw [hco8] at hco9
  have f9 : s9.code s9.pc = some (encode (.ADDI .x11 replySrc replyImm)) := by rw [hc9, hp9]; exact fetch_at (idx + 9) _ h9 (by omega)
  obtain ⟨s10, hs10, hp10, hc10, hm10, hco10, hr10⟩ := mk_obs_reg (by
    have hst := obs_alu_step f9 trivial rfl rfl (step_ADDI s9 .x11 replySrc replyImm f9)
    have hrS : s9.getReg replySrc = s.getReg replySrc := by
      rw [hr9]; simp [hReplyNotX10, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
    rw [hp9, hrS] at hst
    simpa [pc_add4_idx idx 9 (by omega)] using hst)
  rw [hc9] at hc10; rw [hco9] at hco10
  have f10 : s10.code s10.pc = some (encode (.ADDI .x12 .x0 effImm)) := by rw [hc10, hp10]; exact fetch_at (idx + 10) _ h10 (by omega)
  obtain ⟨s11, hs11, hp11, hc11, hm11, hco11, hr11⟩ := mk_obs_reg (by
    have hst := obs_alu_step f10 trivial rfl rfl (step_ADDI s10 .x12 .x0 effImm f10)
    rw [hp10] at hst
    simpa [pc_add4_idx idx 10 (by omega)] using hst)
  rw [hc10] at hc11; rw [hco10] at hco11
  have f11 : s11.code s11.pc = some (encode (.JALR .x0 .x1 0#12)) := by rw [hc11, hp11]; exact fetch_at (idx + 11) _ h11 (by omega)
  obtain ⟨s12, hs12, hp12, _, hm12, hco12, hr12⟩ := mk_obs_ret (by
    have hx1_11 : s11.getReg .x1 = HALT_ADDR := by
      rw [hr11]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1]
    have hst := obs_br_step f11 trivial rfl rfl (step_JALR s11 .x0 .x1 0#12 f11 (by rw [hx1_11]; decide))
    rw [hp11, hx1_11] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hco11] at hco12
  have hmemFin : s12.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3 := by
    rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; simp
  have hReadOut : readOutWordsAt standardFrame.outBase s12.mem 8 = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := by
    change [readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 3)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 5)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)),
            readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7))] = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3]
    rw [hmemFin]
    have r7 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 7)) = wb3 := by
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 7) = OUT_BASE + 56#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r6 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 6)) = wb2 := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 6) = OUT_BASE + 48#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r5 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 5)) = wb1 := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 5) = OUT_BASE + 40#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r4 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = wb0 := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 4) = OUT_BASE + 32#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r3 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = wCnt := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 3) = OUT_BASE + 24#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r2 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = wPr := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 2) = OUT_BASE + 16#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r1 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = wWin := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 1) = OUT_BASE + 8#64 := by decide
      rw [heq, readDword_writeDword_same]
    have r0 : readDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + 0#64) wSt) (OUT_BASE + 8#64) wWin) (OUT_BASE + 16#64) wPr) (OUT_BASE + 24#64) wCnt)
        (OUT_BASE + 32#64) wb0) (OUT_BASE + 40#64) wb1) (OUT_BASE + 48#64) wb2) (OUT_BASE + 56#64) wb3)
        (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = wSt := by
      rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
      have heq : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE + 0#64 := by decide
      rw [heq, readDword_writeDword_same]
    rw [r0, r1, r2, r3, r4, r5, r6, r7]
  have hEffPres : ∀ (off : Word), (off = EFFECT_BASE ∨ off = EFFECT_BASE + 8#64 ∨ off = EFFECT_BASE + 16#64) →
      readDword s12.mem off = readDword s.mem off := by
    intro off hoff
    rw [hmemFin]
    rcases hoff with rfl | rfl | rfl <;>
      repeat rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
  refine ⟨s12, ?_, hp12, by rw [hco12]; simp only [CostVec.add_assoc]; rfl,
    by rw [hr12, hr11]; simp [hr10, hr9],
    by rw [hr12, hr11]; simp [hr10],
    by rw [hr12, hr11]; simp,
    hReadOut,
    hEffPres _ (Or.inl rfl),
    hEffPres _ (Or.inr (Or.inl rfl)),
    hEffPres _ (Or.inr (Or.inr rfl))⟩
  exact stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3
    (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6
      (stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9
        (stepNWithObs_cons hs10 (stepNWithObs_cons hs11 (stepNWithObs_cons hs12 rfl)))))))))))

/-- Gadget 3: Branchless 6-instruction secret bid slot update (`bidCmovTrace idx`).
    Emits a FIXED `ObsEvent` trace completely independent of `secret_bid` and existing bids! -/
private theorem exec_bid_cmov_obs (s : MachineState) (idx : Nat) (slotImm : BitVec 12) (rSlot : Reg)
    (hrSlot : rSlot ≠ .x0 ∧ rSlot ≠ .x1 ∧ rSlot ≠ .x13 ∧ rSlot ≠ .x14 ∧ rSlot ≠ .x30 ∧ rSlot ≠ .x31)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hb : 4 * (idx + 6) < 2 ^ 64)
    (h0 : candidateWords[idx]? = some (encode (.XORI .x31 .x13 slotImm)))
    (h1 : candidateWords[idx + 1]? = some (encode (.SLTIU .x31 .x31 1#12)))
    (h2 : candidateWords[idx + 2]? = some (encode (.SUB .x31 .x0 .x31)))
    (h3 : candidateWords[idx + 3]? = some (encode (.XOR .x30 rSlot .x14)))
    (h4 : candidateWords[idx + 4]? = some (encode (.AND .x30 .x30 .x31)))
    (h5 : candidateWords[idx + 5]? = some (encode (.XOR rSlot rSlot .x30))) :
    ∃ s', stepNWithObs 6 s = some (s', bidCmovTrace idx) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 6 } ∧
      s'.getReg rSlot = (if s.getReg .x13 == BitVec.signExtend 64 slotImm then s.getReg .x14 else s.getReg rSlot) ∧
      (∀ r, r ≠ rSlot → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have f0 : s.code s.pc = some (encode (.XORI .x31 .x13 slotImm)) := by rw [hsc, hpc]; exact fetch_at idx _ h0 (by omega)
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_obs_reg (by
    have hst := obs_alu_step f0 trivial rfl rfl (step_XORI s .x31 .x13 slotImm f0)
    rw [hpc] at hst; simpa [pc_add4_idx0 idx (by omega)] using hst)
  rw [hsc] at hc1
  have f1 : s1.code s1.pc = some (encode (.SLTIU .x31 .x31 1#12)) := by rw [hc1, hp1]; exact fetch_at (idx + 1) _ h1 (by omega)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_obs_reg (by
    have hst := obs_alu_step f1 trivial rfl rfl (step_SLTIU s1 .x31 .x31 1#12 f1)
    rw [hp1, hr1] at hst; simp only [↓reduceIte, xori_sltiu_eq] at hst
    simpa [pc_add4_idx idx 1 (by omega)] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  have f2 : s2.code s2.pc = some (encode (.SUB .x31 .x0 .x31)) := by rw [hc2, hp2]; exact fetch_at (idx + 2) _ h2 (by omega)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_obs_reg (by
    have hx0 : s2.getReg .x0 = 0#64 := rfl
    have hx31 : s2.getReg .x31 = if (s.getReg .x13 == BitVec.signExtend 64 slotImm) = true then 1#64 else 0#64 := by
      rw [hr2]; simp
    have hst := obs_alu_step f2 trivial rfl rfl (step_SUB s2 .x31 .x0 .x31 f2)
    rw [hp2, hx0, hx31] at hst
    simpa [pc_add4_idx idx 2 (by omega)] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  have f3 : s3.code s3.pc = some (encode (.XOR .x30 rSlot .x14)) := by rw [hc3, hp3]; exact fetch_at (idx + 3) _ h3 (by omega)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_obs_reg (by
    have hrSl : s3.getReg rSlot = s.getReg rSlot := by rw [hr3]; simp [hrSlot.2.2.2.2.2, hr2, hr1]
    have hx14 : s3.getReg .x14 = s.getReg .x14 := by rw [hr3]; simp [hr2, hr1]
    have hst := obs_alu_step f3 trivial rfl rfl (step_XOR s3 .x30 rSlot .x14 f3)
    rw [hp3, hrSl, hx14] at hst; simpa [pc_add4_idx idx 3 (by omega)] using hst)
  rw [hc3] at hc4; rw [hco3] at hco4
  have f4 : s4.code s4.pc = some (encode (.AND .x30 .x30 .x31)) := by rw [hc4, hp4]; exact fetch_at (idx + 4) _ h4 (by omega)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_obs_reg (by
    have hx30 : s4.getReg .x30 = s.getReg rSlot ^^^ s.getReg .x14 := by rw [hr4]; rfl
    have hx31 : s4.getReg .x31 = 0#64 - (if s.getReg .x13 == BitVec.signExtend 64 slotImm then 1#64 else 0#64) := by
      rw [hr4]; simp [hr3]
    have hst := obs_alu_step f4 trivial rfl rfl (step_AND s4 .x30 .x30 .x31 f4)
    rw [hp4, hx30, hx31] at hst; simpa [pc_add4_idx idx 4 (by omega)] using hst)
  rw [hc4] at hc5; rw [hco4] at hco5
  have f5 : s5.code s5.pc = some (encode (.XOR rSlot rSlot .x30)) := by rw [hc5, hp5]; exact fetch_at (idx + 5) _ h5 (by omega)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_obs_reg (hrd := hrSlot.1) (by
    have hrSl : s5.getReg rSlot = s.getReg rSlot := by
      rw [hr5]; simp [hrSlot.2.2.2.2.1, hrSlot.2.2.2.2.2, hr4, hr3, hr2, hr1]
    have hx30 : s5.getReg .x30 = (s.getReg rSlot ^^^ s.getReg .x14) &&&
        (0#64 - (if s.getReg .x13 == BitVec.signExtend 64 slotImm then 1#64 else 0#64)) := by rw [hr5]; simp
    have hst := obs_alu_step f5 trivial rfl rfl (step_XOR s5 rSlot rSlot .x30 f5)
    rw [hp5, hrSl, hx30, cmov_select] at hst; simpa [pc_add4_idx idx 5 (by omega)] using hst)
  rw [hc5] at hc6; rw [hco5] at hco6
  refine ⟨s6,
    stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3
      (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6 rfl))))),
    hp6, by rw [hc6, hsc], by rw [hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hco6]; simp only [CostVec.add_assoc]; rfl,
    by rw [hr6]; simp,
    fun r h1 h2 h3 => by rw [hr6]; simp [h1, h2, h3, hr5, hr4, hr3, hr2, hr1]⟩

/-- Gadget 4: Branchless 9-instruction argmax & max step (`argmaxStepTrace idx`).
    Emits a FIXED `ObsEvent` trace completely independent of all secret bids! -/
private theorem exec_argmax_step_obs (s : MachineState) (idx : Nat) (candImm : BitVec 12) (rBid : Reg)
    (hrBid : rBid ≠ .x6 ∧ rBid ≠ .x7 ∧ rBid ≠ .x29 ∧ rBid ≠ .x30 ∧ rBid ≠ .x31)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hb : 4 * (idx + 9) < 2 ^ 64)
    (h0 : candidateWords[idx]? = some (encode (.SLTU .x31 .x7 rBid)))
    (h1 : candidateWords[idx + 1]? = some (encode (.SUB .x31 .x0 .x31)))
    (h2 : candidateWords[idx + 2]? = some (encode (.XOR .x30 .x7 rBid)))
    (h3 : candidateWords[idx + 3]? = some (encode (.AND .x30 .x30 .x31)))
    (h4 : candidateWords[idx + 4]? = some (encode (.XOR .x7 .x7 .x30)))
    (h5 : candidateWords[idx + 5]? = some (encode (.ADDI .x29 .x0 candImm)))
    (h6 : candidateWords[idx + 6]? = some (encode (.XOR .x30 .x6 .x29)))
    (h7 : candidateWords[idx + 7]? = some (encode (.AND .x30 .x30 .x31)))
    (h8 : candidateWords[idx + 8]? = some (encode (.XOR .x6 .x6 .x30))) :
    let bestV := s.getReg .x7
    let bestW := s.getReg .x6
    let candV := s.getReg rBid
    let cond := bestV.toNat < candV.toNat
    ∃ s', stepNWithObs 9 s = some (s', argmaxStepTrace idx) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 9)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 9 } ∧
      s'.getReg .x7 = (if cond then candV else bestV) ∧
      s'.getReg .x6 = (if cond then BitVec.signExtend 64 candImm else bestW) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  intro bestV bestW candV cond
  have f0 : s.code s.pc = some (encode (.SLTU .x31 .x7 rBid)) := by rw [hsc, hpc]; exact fetch_at idx _ h0 (by omega)
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_obs_reg (by
    have hst := obs_alu_step f0 trivial rfl rfl (step_SLTU s .x31 .x7 rBid f0)
    rw [hpc] at hst; simpa [pc_add4_idx0 idx (by omega)] using hst)
  rw [hsc] at hc1
  have f1 : s1.code s1.pc = some (encode (.SUB .x31 .x0 .x31)) := by rw [hc1, hp1]; exact fetch_at (idx + 1) _ h1 (by omega)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_obs_reg (by
    have hx0 : s1.getReg .x0 = 0#64 := rfl
    have hx31 : s1.getReg .x31 = if BitVec.ult bestV candV = true then 1#64 else 0#64 := by
      rw [hr1]; rfl
    have hst := obs_alu_step f1 trivial rfl rfl (step_SUB s1 .x31 .x0 .x31 f1)
    rw [hp1, hx0, hx31] at hst
    simpa [pc_add4_idx idx 1 (by omega)] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  have f2 : s2.code s2.pc = some (encode (.XOR .x30 .x7 rBid)) := by rw [hc2, hp2]; exact fetch_at (idx + 2) _ h2 (by omega)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_obs_reg (by
    have hx7 : s2.getReg .x7 = bestV := by rw [hr2]; simp [hr1, bestV]
    have hrb : s2.getReg rBid = candV := by rw [hr2]; simp [hrBid.2.2.2.2, hr1, candV]
    have hst := obs_alu_step f2 trivial rfl rfl (step_XOR s2 .x30 .x7 rBid f2)
    rw [hp2, hx7, hrb] at hst; simpa [pc_add4_idx idx 2 (by omega)] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  have f3 : s3.code s3.pc = some (encode (.AND .x30 .x30 .x31)) := by rw [hc3, hp3]; exact fetch_at (idx + 3) _ h3 (by omega)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_obs_reg (by
    have hx30 : s3.getReg .x30 = bestV ^^^ candV := by rw [hr3]; rfl
    have hx31 : s3.getReg .x31 = 0#64 - (if BitVec.ult bestV candV then 1#64 else 0#64) := by rw [hr3]; simp [hr2, bestV, candV]
    have hst := obs_alu_step f3 trivial rfl rfl (step_AND s3 .x30 .x30 .x31 f3)
    rw [hp3, hx30, hx31] at hst; simpa [pc_add4_idx idx 3 (by omega)] using hst)
  rw [hc3] at hc4; rw [hco3] at hco4
  have f4 : s4.code s4.pc = some (encode (.XOR .x7 .x7 .x30)) := by rw [hc4, hp4]; exact fetch_at (idx + 4) _ h4 (by omega)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_obs_reg (by
    have hx7 : s4.getReg .x7 = bestV := by rw [hr4]; simp [hr3, hr2, hr1, bestV]
    have hx30 : s4.getReg .x30 = (bestV ^^^ candV) &&& (0#64 - (if BitVec.ult bestV candV then 1#64 else 0#64)) := by rw [hr4]; rfl
    have hst := obs_alu_step f4 trivial rfl rfl (step_XOR s4 .x7 .x7 .x30 f4)
    rw [hp4, hx7, hx30, cmov_select] at hst; simpa [pc_add4_idx idx 4 (by omega)] using hst)
  rw [hc4] at hc5; rw [hco4] at hco5
  have f5 : s5.code s5.pc = some (encode (.ADDI .x29 .x0 candImm)) := by rw [hc5, hp5]; exact fetch_at (idx + 5) _ h5 (by omega)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_obs_reg (by
    have hst := obs_alu_step f5 trivial rfl rfl (step_ADDI s5 .x29 .x0 candImm f5)
    rw [hp5] at hst; simpa [pc_add4_idx idx 5 (by omega)] using hst)
  rw [hc5] at hc6; rw [hco5] at hco6
  have f6 : s6.code s6.pc = some (encode (.XOR .x30 .x6 .x29)) := by rw [hc6, hp6]; exact fetch_at (idx + 6) _ h6 (by omega)
  obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_obs_reg (by
    have hx6 : s6.getReg .x6 = bestW := by rw [hr6]; simp [hr5, hr4, hr3, hr2, hr1, bestW]
    have hx29 : s6.getReg .x29 = BitVec.signExtend 64 candImm := by rw [hr6]; simp
    have hst := obs_alu_step f6 trivial rfl rfl (step_XOR s6 .x30 .x6 .x29 f6)
    rw [hp6, hx6, hx29] at hst; simpa [pc_add4_idx idx 6 (by omega)] using hst)
  rw [hc6] at hc7; rw [hco6] at hco7
  have f7 : s7.code s7.pc = some (encode (.AND .x30 .x30 .x31)) := by rw [hc7, hp7]; exact fetch_at (idx + 7) _ h7 (by omega)
  obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_obs_reg (by
    have hx30 : s7.getReg .x30 = bestW ^^^ BitVec.signExtend 64 candImm := by rw [hr7]; rfl
    have hx31 : s7.getReg .x31 = 0#64 - (if BitVec.ult bestV candV then 1#64 else 0#64) := by
      rw [hr7]; simp [hr6, hr5, hr4, hr3, hr2, bestV, candV]
    have hst := obs_alu_step f7 trivial rfl rfl (step_AND s7 .x30 .x30 .x31 f7)
    rw [hp7, hx30, hx31] at hst; simpa [pc_add4_idx idx 7 (by omega)] using hst)
  rw [hc7] at hc8; rw [hco7] at hco8
  have f8 : s8.code s8.pc = some (encode (.XOR .x6 .x6 .x30)) := by rw [hc8, hp8]; exact fetch_at (idx + 8) _ h8 (by omega)
  obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_obs_reg (by
    have hx6 : s8.getReg .x6 = bestW := by rw [hr8]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, bestW]
    have hx30 : s8.getReg .x30 = (bestW ^^^ BitVec.signExtend 64 candImm) &&&
        (0#64 - (if BitVec.ult bestV candV then 1#64 else 0#64)) := by rw [hr8]; rfl
    have hst := obs_alu_step f8 trivial rfl rfl (step_XOR s8 .x6 .x6 .x30 f8)
    rw [hp8, hx6, hx30, cmov_select] at hst; simpa [pc_add4_idx idx 8 (by omega)] using hst)
  rw [hc8] at hc9; rw [hco8] at hco9
  have hult : BitVec.ult bestV candV = decide cond := rfl
  refine ⟨s9,
    stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3
      (stepNWithObs_cons hs4 (stepNWithObs_cons hs5 (stepNWithObs_cons hs6
        (stepNWithObs_cons hs7 (stepNWithObs_cons hs8 (stepNWithObs_cons hs9 rfl)))))))),
    hp9, by rw [hc9, hsc], by rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hco9]; simp only [CostVec.add_assoc]; rfl,
    by rw [hr9]; simp [hr8, hr7, hr6, hr5, hult],
    by rw [hr9]; simp [hult],
    fun r h1 h2 h3 h4 h5 => by rw [hr9]; simp [h1, h2, h3, h4, h5, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]⟩

/-- Gadget 5: Emit 3-word effect record `(0, arg0Reg, arg1Reg)` at `EFFECT_BASE`. -/
private theorem exec_eff3_obs (s : MachineState) (idx : Nat) (rArg0 rArg1 : Reg)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hb : 4 * (idx + 3) < 2 ^ 64)
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (h0 : candidateWords[idx]? = some (encode (.SD .x17 .x0 0#12)))
    (h1 : candidateWords[idx + 1]? = some (encode (.SD .x17 rArg0 8#12)))
    (h2 : candidateWords[idx + 2]? = some (encode (.SD .x17 rArg1 16#12))) :
    ∃ s', stepNWithObs 3 s = some (s', eff3Trace idx) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)) ∧
      s'.code = s.code ∧
      s'.cost = s.cost + { mem := 3 } ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      readDword s'.mem EFFECT_BASE = 0#64 ∧
      readDword s'.mem (EFFECT_BASE + 8#64) = s.getReg rArg0 ∧
      readDword s'.mem (EFFECT_BASE + 16#64) = s.getReg rArg1 := by
  have f0 : s.code s.pc = some (encode (.SD .x17 .x0 0#12)) := by rw [hsc, hpc]; exact fetch_at idx _ h0 (by omega)
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_obs_mem (by
    have hst := obs_sd_step f0 (step_SD s .x17 .x0 0#12 f0 (by rw [hx17]; decide))
    rw [hpc, hx17] at hst
    simpa [pc_add4_idx0 idx (by omega), show EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE + 0#64 by decide] using hst)
  rw [hsc] at hc1
  have f1 : s1.code s1.pc = some (encode (.SD .x17 rArg0 8#12)) := by rw [hc1, hp1]; exact fetch_at (idx + 1) _ h1 (by omega)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_obs_mem (by
    have hst := obs_sd_step f1 (step_SD s1 .x17 rArg0 8#12 f1 (by rw [hr1, hx17]; decide))
    rw [hp1, hr1, hx17, hr1] at hst
    simpa [pc_add4_idx idx 1 (by omega), show EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + 8#64 by decide] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  have f2 : s2.code s2.pc = some (encode (.SD .x17 rArg1 16#12)) := by rw [hc2, hp2]; exact fetch_at (idx + 2) _ h2 (by omega)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_obs_mem (by
    have hst := obs_sd_step f2 (step_SD s2 .x17 rArg1 16#12 f2 (by rw [hr2, hr1, hx17]; decide))
    rw [hp2, hr2, hr1, hx17, hr2, hr1] at hst
    simpa [pc_add4_idx idx 2 (by omega), show EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + 16#64 by decide] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  have hmFin : s3.mem = writeDword (writeDword (writeDword s.mem EFFECT_BASE 0#64)
      (EFFECT_BASE + 8#64) (s.getReg rArg0)) (EFFECT_BASE + 16#64) (s.getReg rArg1) := by
    rw [hm3, hm2, hm1]
  refine ⟨s3, stepNWithObs_cons hs1 (stepNWithObs_cons hs2 (stepNWithObs_cons hs3 rfl)),
    hp3, by rw [hc3, hsc], by rw [hco3]; simp only [CostVec.add_assoc]; rfl,
    fun r => by rw [hr3, hr2, hr1], ?_, ?_, ?_⟩
  · rw [hmFin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · rw [hmFin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  · rw [hmFin, readDword_writeDword_same]

/-- Publicly-determined `ObsEvent` trace of `secret_auction.bin` for every handler and public
    status/count combination. Notice it NEVER takes `(bid0, bid1, bid2, bid3, bidder, secret_bid)`! -/
def auctionObsTrace (hIdx : Nat) (wSt wCnt : Word) : List ObsEvent :=
  match hIdx with
  | 0 => -- open
    let disp : List ObsEvent := [{ pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }]
    if wSt == 0#64 then
      load8Trace ++ disp ++
      [ { pc := CODE_BASE + 120#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 124#64, memAddr := none, cost := { alu := 1 } } ] ++
      eff2Trace 32 ++ store8RetTrace 34
    else
      load8Trace ++ disp ++
      [{ pc := CODE_BASE + 120#64, memAddr := none, cost := { branch := 1 } }] ++
      store8RetTrace 138
  | 1 => -- submit_bid
    let disp : List ObsEvent :=
      [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } } ]
    if wSt != 1#64 then
      load8Trace ++ disp ++
      [ { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } } ] ++
      store8RetTrace 138
    else if BitVec.ult wCnt 1000000#64 then
      load8Trace ++ disp ++
      [ { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 192#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 196#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 200#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 204#64, memAddr := none, cost := { alu := 1 } } ] ++
      bidCmovTrace 52 ++ bidCmovTrace 58 ++ bidCmovTrace 64 ++ bidCmovTrace 70 ++
      eff3Trace 76 ++ store8RetTrace 79
    else
      load8Trace ++ disp ++
      [ { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 192#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 196#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 200#64, memAddr := none, cost := { branch := 1 } } ] ++
      store8RetTrace 138
  | 2 => -- close
    let disp : List ObsEvent :=
      [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } } ]
    if wSt == 1#64 then
      load8Trace ++ disp ++
      [ { pc := CODE_BASE + 364#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 368#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 372#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 376#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 380#64, memAddr := none, cost := { alu := 1 } } ] ++
      argmaxStepTrace 96 ++ argmaxStepTrace 105 ++ argmaxStepTrace 114 ++
      eff3Trace 123 ++ store8RetTrace 126
    else
      load8Trace ++ disp ++
      [ { pc := CODE_BASE + 364#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 368#64, memAddr := none, cost := { branch := 1 } } ] ++
      store8RetTrace 138
  | _ => -- reveal_winner (hIdx = 3)
    let disp : List ObsEvent :=
      [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
      , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
      , { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } } ]
    if wSt == 2#64 then
      load8Trace ++ disp ++
      [{ pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } }] ++
      eff3Trace 15 ++ store8RetTrace 18
    else
      load8Trace ++ disp ++
      [{ pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } }] ++
      store8RetTrace 138

/-- Exact mathematical state & reply specification realized by `secret_auction.bin`. -/
def auctionExpected (hIdx : Nat) (wSt wWin wPr wCnt wb0 wb1 wb2 wb3 a0 a1 : Word) :
    List Word × Word × Word × Word × Option (Word × Word × Word) :=
  match hIdx with
  | 0 =>
    if wSt == 0#64 then
      ([1#64, wWin, wPr, wCnt, wb0, wb1, wb2, wb3], 0#64, 1#64, 1#64, some (0#64, 1#64, 0#64))
    else
      ([wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3], 1#64, 1#64, 0#64, none)
  | 1 =>
    if wSt == 1#64 && BitVec.ult wCnt 1000000#64 then
      let b0' := if a0 == 0#64 then a1 else wb0
      let b1' := if a0 == 1#64 then a1 else wb1
      let b2' := if a0 == 2#64 then a1 else wb2
      let b3' := if a0 == 3#64 then a1 else wb3
      ([wSt, wWin, wPr, wCnt + 1#64, b0', b1', b2', b3'], 0#64, wCnt + 1#64, 1#64, some (0#64, a0, wCnt + 1#64))
    else
      ([wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3], 1#64, 1#64, 0#64, none)
  | 2 =>
    if wSt == 1#64 then
      let wp := computeWinner wb0 wb1 wb2 wb3
      ([2#64, wp.1, wp.2, wCnt, wb0, wb1, wb2, wb3], 0#64, wp.1, 1#64, some (0#64, wp.1, wp.2))
    else
      ([wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3], 1#64, 1#64, 0#64, none)
  | _ =>
    if wSt == 2#64 then
      ([wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3], 0#64, wWin, 1#64, some (0#64, wWin, wPr))
    else
      ([wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3], 1#64, 1#64, 0#64, none)

/-- Unified master RV64IM observed-execution theorem for `secret_auction.bin`:
    for ALL 8-word states, ALL 4 handlers (`hIdx < 4`), ALL arguments `(a0, a1, a2)`, and
    ALL entropy tapes, `candidateWords` halts at `HALT_ADDR` emitting the EXACT publicly-determined
    `auctionObsTrace hIdx wSt wCnt` with exact cost `≤ candidateCostBound.eval 8` and exact
    functional outputs `auctionExpected`! -/
theorem secretAuction_rv64_exec_obs (wSt wWin wPr wCnt wb0 wb1 wb2 wb3 : Word)
    (hIdx : Nat) (hh : hIdx < 4) (a0 a1 a2 : Word)
    (eT : Nat → Word) (sT : Nat → SeedOpst) :
    let st := [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3]
    let s0 := initMachineStateAtFrame standardFrame candidateWords st (BitVec.ofNat 64 hIdx) a0 a1 a2 eT sT
    let exp := auctionExpected hIdx wSt wWin wPr wCnt wb0 wb1 wb2 wb3 a0 a1
    let tr := auctionObsTrace hIdx wSt wCnt
    ∃ s',
      stepNWithObs tr.length s0 = some (s', tr) ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 8) ∧
      s'.getReg .x10 = exp.2.1 ∧
      s'.getReg .x11 = exp.2.2.1 ∧
      s'.getReg .x12 = exp.2.2.2.1 ∧
      readOutWordsAt standardFrame.outBase s'.mem 8 = exp.1 ∧
      (∀ t e0 e1, exp.2.2.2.2 = some (t, e0, e1) →
        readDword s'.mem EFFECT_BASE = t ∧
        readDword s'.mem (EFFECT_BASE + 8#64) = e0 ∧
        (hIdx ≠ 0 → readDword s'.mem (EFFECT_BASE + 16#64) = e1)) := by
  intro st s0 exp tr
  obtain ⟨s8, hs8, hp8, hc8, _, hco8, hx1, hx5, hx6, hx7, hx8, hx12, hx13, hx14, hx16, hx17,
          hx18, hx19, hx20, hx21⟩ :=
    exec_load8_obs wSt wWin wPr wCnt wb0 wb1 wb2 wb3 (BitVec.ofNat 64 hIdx) a0 a1 a2 eT sT
  have hCases : hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · -- Handler 0: open()
    have f8 : s8.code s8.pc = some (encode (.BEQ .x12 .x0 88#13)) := by
      rw [hc8, hp8]; exact fetch_at 8 (.BEQ .x12 .x0 88#13) rfl (by decide)
    obtain ⟨s9, hs9, hp9, hc9, _, hco9, hr9⟩ := mk_obs_pc (by
      have hst := obs_br_step f8 rfl rfl rfl (step_BEQ s8 .x12 .x0 88#13 f8 rfl (fun _ => by rw [hp8]; decide))
      rw [hp8, hx12] at hst
      simpa [show (CODE_BASE + 32#64) + BitVec.signExtend 64 88#13 = CODE_BASE + 120#64 by decide] using hst)
    rw [hc8] at hc9; rw [hco8] at hco9
    have f30 : s9.code s9.pc = some (encode (.BNE .x5 .x0 432#13)) := by
      rw [hc9, hp9]; exact fetch_at 30 (.BNE .x5 .x0 432#13) rfl (by decide)
    by_cases hOpen : wSt = 0#64
    · subst hOpen
      obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_obs_pc (by
        have hst := obs_br_step f30 rfl rfl rfl (step_BNE s9 .x5 .x0 432#13 f30 rfl (fun _ => by rw [hp9]; decide))
        rw [hp9, hr9, hx5] at hst
        simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst)
      rw [hc9] at hc10; rw [hco9] at hco10
      have f31 : s10.code s10.pc = some (encode (.ADDI .x5 .x0 1#12)) := by
        rw [hc10, hp10]; exact fetch_at 31 (.ADDI .x5 .x0 1#12) rfl (by decide)
      obtain ⟨s11, hs11, hp11, hc11, _, hco11, hr11⟩ := mk_obs_reg (by
        have hst := obs_alu_step f31 trivial rfl rfl (step_ADDI s10 .x5 .x0 1#12 f31)
        rw [hp10] at hst
        simpa [show (CODE_BASE + 124#64) + 4#64 = CODE_BASE + 128#64 by decide,
               show s10.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst)
      rw [hc10] at hc11; rw [hco10] at hco11
      -- eff2Trace 32 (idx 32..33)
      have f32 : s11.code s11.pc = some (encode (.SD .x17 .x0 0#12)) := by
        rw [hc11, hp11]; exact fetch_at 32 (.SD .x17 .x0 0#12) rfl (by decide)
      obtain ⟨s12, hs12, hp12, hc12, hm12, hco12, hr12⟩ := mk_obs_mem (by
        have hx17_11 : s11.getReg .x17 = EFFECT_BASE := by rw [hr11]; simp [hr10, hr9, hx17]
        have hst := obs_sd_step f32 (step_SD s11 .x17 .x0 0#12 f32 (by rw [hx17_11]; decide))
        rw [hp11, hx17_11] at hst
        simpa [show (CODE_BASE + 128#64) + 4#64 = CODE_BASE + 132#64 by decide,
               show EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE + 0#64 by decide] using hst)
      rw [hc11] at hc12; rw [hco11] at hco12
      have f33 : s12.code s12.pc = some (encode (.SD .x17 .x5 8#12)) := by
        rw [hc12, hp12]; exact fetch_at 33 (.SD .x17 .x5 8#12) rfl (by decide)
      obtain ⟨s13, hs13, hp13, hc13, hm13, hco13, hr13⟩ := mk_obs_mem (by
        have hx17_12 : s12.getReg .x17 = EFFECT_BASE := by rw [hr12, hr11]; simp [hr10, hr9, hx17]
        have hx5_12 : s12.getReg .x5 = 1#64 := by rw [hr12, hr11]; rfl
        have hst := obs_sd_step f33 (step_SD s12 .x17 .x5 8#12 f33 (by rw [hx17_12]; decide))
        rw [hp12, hx17_12, hx5_12] at hst
        simpa [show (CODE_BASE + 132#64) + 4#64 = CODE_BASE + 136#64 by decide,
               show EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + 8#64 by decide] using hst)
      rw [hc12] at hc13; rw [hco12] at hco13
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, hE0, hE1, _⟩ :=
        exec_store8_ret_obs s13 34 0#12 1#12 0#12 .x5 1#64 wWin wPr wCnt wb0 wb1 wb2 wb3
          hc13 hp13 (by decide)
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx1])
          (by rw [hr13, hr12, hr11]; rfl)
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx6])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx7])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx8])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx16])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx18])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx19])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx20])
          (by rw [hr13, hr12, hr11]; simp [hr10, hr9, hx21])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 5 s8 = some (s13,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 120#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 124#64, memAddr := none, cost := { alu := 1 } } ] ++ eff2Trace 32) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
          (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 rfl))))
      have hTot := stepNWithObs_append (stepNWithObs_append hs8 hmid) hsf
      have hTrEq : tr = load8Trace ++
          ([ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
           , { pc := CODE_BASE + 120#64, memAddr := none, cost := { branch := 1 } }
           , { pc := CODE_BASE + 124#64, memAddr := none, cost := { alu := 1 } } ] ++ eff2Trace 32) ++
          store8RetTrace 34 := rfl
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hco13]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected] using hx10f,
        by rw [hx11f, hr13, hr12, hr11]; simp [exp, auctionExpected],
        by simpa [exp, auctionExpected] using hx12f,
        by simpa [exp, auctionExpected] using hOut, ?_⟩
      intro t e0 e1 heq
      simp [exp, auctionExpected] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_, fun h0 => absurd rfl h0⟩
      · rw [hE0, hm13, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide), hm12]
        have hEqE : EFFECT_BASE = EFFECT_BASE + 0#64 := by decide
        rw [hEqE, readDword_writeDword_same]
      · rw [hE1, hm13, readDword_writeDword_same]
    · have hne : (wSt == 0#64) = false := beq_false_of_ne hOpen
      have hneB : (wSt != 0#64) = true := bne_iff_ne.mpr hOpen
      obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_obs_pc (by
        have hst := obs_br_step f30 rfl rfl rfl (step_BNE s9 .x5 .x0 432#13 f30 rfl (fun _ => by rw [hp9]; decide))
        rw [hp9, hr9, hx5] at hst
        simp only [show s9.getReg .x0 = 0#64 from rfl, hneB, ↓reduceIte] at hst
        simpa [show (CODE_BASE + 120#64) + BitVec.signExtend 64 432#13 = CODE_BASE + 552#64 by decide] using hst)
      rw [hc9] at hc10; rw [hco9] at hco10
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, _, _, _⟩ :=
        exec_store8_ret_obs s10 138 1#12 0#12 1#12 .x0 wSt wWin wPr wCnt wb0 wb1 wb2 wb3
          hc10 hp10 (by decide)
          (by rw [hr10, hr9]; exact hx1) (by rw [hr10, hr9]; exact hx5)
          (by rw [hr10, hr9]; exact hx6) (by rw [hr10, hr9]; exact hx7)
          (by rw [hr10, hr9]; exact hx8) (by rw [hr10, hr9]; exact hx16)
          (by rw [hr10, hr9]; exact hx18) (by rw [hr10, hr9]; exact hx19)
          (by rw [hr10, hr9]; exact hx20) (by rw [hr10, hr9]; exact hx21)
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 2 s8 = some (s10,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 120#64, memAddr := none, cost := { branch := 1 } } ]) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 rfl)
      have hTot := stepNWithObs_append (stepNWithObs_append hs8 hmid) hsf
      have hTrEq : tr = load8Trace ++
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 120#64, memAddr := none, cost := { branch := 1 } } ] ++
          store8RetTrace 138 := by simp [tr, auctionObsTrace, hne]
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hco10]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected, hne] using hx10f,
        by rw [hx11f]; simp [exp, auctionExpected, hne],
        by simpa [exp, auctionExpected, hne] using hx12f,
        by simpa [exp, auctionExpected, hne] using hOut,
        fun _ _ _ h => by simp [exp, auctionExpected, hne] at h⟩
  · -- Handler 1: submit_bid(bidder = a0, secret_bid = a1)
    have f8 : s8.code s8.pc = some (encode (.BEQ .x12 .x0 88#13)) := by
      rw [hc8, hp8]; exact fetch_at 8 (.BEQ .x12 .x0 88#13) rfl (by decide)
    obtain ⟨s9, hs9, hp9, hc9, _, hco9, hr9⟩ := mk_obs_pc (by
      have hst := obs_br_step f8 rfl rfl rfl (step_BEQ s8 .x12 .x0 88#13 f8 rfl (fun _ => by rw [hp8]; decide))
      rw [hp8, hx12] at hst
      simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
    rw [hc8] at hc9; rw [hco8] at hco9
    have f9 : s9.code s9.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc9, hp9]; exact fetch_at 9 (.ADDI .x28 .x0 1#12) rfl (by decide)
    obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_obs_reg (by
      have hst := obs_alu_step f9 trivial rfl rfl (step_ADDI s9 .x28 .x0 1#12 f9)
      rw [hp9] at hst
      simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide,
             show s9.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst)
    rw [hc9] at hc10; rw [hco9] at hco10
    have f10 : s10.code s10.pc = some (encode (.BEQ .x12 .x28 144#13)) := by
      rw [hc10, hp10]; exact fetch_at 10 (.BEQ .x12 .x28 144#13) rfl (by decide)
    obtain ⟨s11, hs11, hp11, hc11, _, hco11, hr11⟩ := mk_obs_pc (by
      have hst := obs_br_step f10 rfl rfl rfl (step_BEQ s10 .x12 .x28 144#13 f10 rfl (fun _ => by rw [hp10]; decide))
      have hx12_10 : s10.getReg .x12 = 1#64 := by rw [hr10]; simp [hr9, hx12]
      have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10]; rfl
      rw [hp10, hx12_10, hx28_10] at hst
      simpa [show (CODE_BASE + 40#64) + BitVec.signExtend 64 144#13 = CODE_BASE + 184#64 by decide] using hst)
    rw [hc10] at hc11; rw [hco10] at hco11
    have f46 : s11.code s11.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc11, hp11]; exact fetch_at 46 (.ADDI .x28 .x0 1#12) rfl (by decide)
    obtain ⟨s12, hs12, hp12, hc12, _, hco12, hr12⟩ := mk_obs_reg (by
      have hst := obs_alu_step f46 trivial rfl rfl (step_ADDI s11 .x28 .x0 1#12 f46)
      rw [hp11] at hst
      simpa [show (CODE_BASE + 184#64) + 4#64 = CODE_BASE + 188#64 by decide,
             show s11.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst)
    rw [hc11] at hc12; rw [hco11] at hco12
    have f47 : s12.code s12.pc = some (encode (.BNE .x5 .x28 364#13)) := by
      rw [hc12, hp12]; exact fetch_at 47 (.BNE .x5 .x28 364#13) rfl (by decide)
    by_cases hOpen : wSt = 1#64
    · subst hOpen
      obtain ⟨s13, hs13, hp13, hc13, _, hco13, hr13⟩ := mk_obs_pc (by
        have hx5_12 : s12.getReg .x5 = 1#64 := by rw [hr12]; simp [hr11, hr10, hr9, hx5]
        have hx28_12 : s12.getReg .x28 = 1#64 := by rw [hr12]; rfl
        have hst := obs_br_step f47 rfl rfl rfl (step_BNE s12 .x5 .x28 364#13 f47 rfl (fun _ => by rw [hp12]; decide))
        rw [hp12, hx5_12, hx28_12] at hst
        simpa [show (CODE_BASE + 188#64) + 4#64 = CODE_BASE + 192#64 by decide] using hst)
      rw [hc12] at hc13; rw [hco12] at hco13
      have f48 : s13.code s13.pc = some (encode (.LUI .x29 0x000F4#20)) := by
        rw [hc13, hp13]; exact fetch_at 48 (.LUI .x29 0x000F4#20) rfl (by decide)
      obtain ⟨s14, hs14, hp14, hc14, _, hco14, hr14⟩ := mk_obs_reg (by
        have hst := obs_alu_step f48 trivial rfl rfl (step_LUI s13 .x29 0x000F4#20 f48)
        rw [hp13] at hst
        simpa [show (CODE_BASE + 192#64) + 4#64 = CODE_BASE + 196#64 by decide,
               show BitVec.signExtend 64 (0x000F4#20 ++ 0#12) = 0x000F4000#64 by decide] using hst)
      rw [hc13] at hc14; rw [hco13] at hco14
      have f49 : s14.code s14.pc = some (encode (.ADDI .x29 .x29 0x240#12)) := by
        rw [hc14, hp14]; exact fetch_at 49 (.ADDI .x29 .x29 0x240#12) rfl (by decide)
      obtain ⟨s15, hs15, hp15, hc15, _, hco15, hr15⟩ := mk_obs_reg (by
        have hx29_14 : s14.getReg .x29 = 0x000F4000#64 := by rw [hr14]; rfl
        have hst := obs_alu_step f49 trivial rfl rfl (step_ADDI s14 .x29 .x29 0x240#12 f49)
        rw [hp14, hx29_14] at hst
        simpa [show (CODE_BASE + 196#64) + 4#64 = CODE_BASE + 200#64 by decide,
               show 0x000F4000#64 + BitVec.signExtend 64 0x240#12 = 1000000#64 by decide] using hst)
      rw [hc14] at hc15; rw [hco14] at hco15
      have f50 : s15.code s15.pc = some (encode (.BGEU .x8 .x29 352#13)) := by
        rw [hc15, hp15]; exact fetch_at 50 (.BGEU .x8 .x29 352#13) rfl (by decide)
      by_cases hCntOk : BitVec.ult wCnt 1000000#64 = true
      · obtain ⟨s16, hs16, hp16, hc16, _, hco16, hr16⟩ := mk_obs_pc (by
          have hx8_15 : s15.getReg .x8 = wCnt := by rw [hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx8]
          have hx29_15 : s15.getReg .x29 = 1000000#64 := by rw [hr15]; rfl
          have hst := obs_br_step f50 rfl rfl rfl (step_BGEU s15 .x8 .x29 352#13 f50 rfl (fun _ => by rw [hp15]; decide))
          rw [hp15, hx8_15, hx29_15, hCntOk] at hst
          simpa [show (CODE_BASE + 200#64) + 4#64 = CODE_BASE + 204#64 by decide] using hst)
        rw [hc15] at hc16; rw [hco15] at hco16
        have f51 : s16.code s16.pc = some (encode (.ADDI .x8 .x8 1#12)) := by
          rw [hc16, hp16]; exact fetch_at 51 (.ADDI .x8 .x8 1#12) rfl (by decide)
        obtain ⟨s17, hs17, hp17, hc17, _, hco17, hr17⟩ := mk_obs_reg (by
          have hx8_16 : s16.getReg .x8 = wCnt := by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx8]
          have hst := obs_alu_step f51 trivial rfl rfl (step_ADDI s16 .x8 .x8 1#12 f51)
          rw [hp16, hx8_16, add_one_imm wCnt] at hst
          simpa [show (CODE_BASE + 204#64) + 4#64 = CODE_BASE + 208#64 by decide] using hst)
        rw [hc16] at hc17; rw [hco16] at hco17
        -- 4 branchless bid slot updates (idx 52..75)
        obtain ⟨sb0, hsb0, hpb0, hcb0, _, hcob0, hb0Val, hrb0⟩ :=
          exec_bid_cmov_obs s17 52 0#12 .x18 (by decide) hc17 hp17 (by decide) rfl rfl rfl rfl rfl rfl
        rw [hc17] at hcb0; rw [hco17] at hcob0
        obtain ⟨sb1, hsb1, hpb1, hcb1, _, hcob1, hb1Val, hrb1⟩ :=
          exec_bid_cmov_obs sb0 58 1#12 .x19 (by decide) hcb0 hpb0 (by decide) rfl rfl rfl rfl rfl rfl
        rw [hcb0] at hcb1; rw [hcob0] at hcob1
        obtain ⟨sb2, hsb2, hpb2, hcb2, _, hcob2, hb2Val, hrb2⟩ :=
          exec_bid_cmov_obs sb1 64 2#12 .x20 (by decide) hcb1 hpb1 (by decide) rfl rfl rfl rfl rfl rfl
        rw [hcb1] at hcb2; rw [hcob1] at hcob2
        obtain ⟨sb3, hsb3, hpb3, hcb3, _, hcob3, hb3Val, hrb3⟩ :=
          exec_bid_cmov_obs sb2 70 3#12 .x21 (by decide) hcb2 hpb2 (by decide) rfl rfl rfl rfl rfl rfl
        rw [hcb2] at hcb3; rw [hcob2] at hcob3
        have hx13_17 : s17.getReg .x13 = a0 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx13]
        have hx14_17 : s17.getReg .x14 = a1 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx14]
        have hx18_17 : s17.getReg .x18 = wb0 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx18]
        have hx19_17 : s17.getReg .x19 = wb1 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx19]
        have hx20_17 : s17.getReg .x20 = wb2 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx20]
        have hx21_17 : s17.getReg .x21 = wb3 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx21]
        have hb0Fin : sb3.getReg .x18 = (if a0 == 0#64 then a1 else wb0) := by
          rw [hrb3 .x18 (by decide) (by decide) (by decide),
              hrb2 .x18 (by decide) (by decide) (by decide),
              hrb1 .x18 (by decide) (by decide) (by decide), hb0Val, hx13_17, hx14_17, hx18_17]; rfl
        have hb1Fin : sb3.getReg .x19 = (if a0 == 1#64 then a1 else wb1) := by
          rw [hrb3 .x19 (by decide) (by decide) (by decide),
              hrb2 .x19 (by decide) (by decide) (by decide), hb1Val,
              hrb0 .x13 (by decide) (by decide) (by decide),
              hrb0 .x14 (by decide) (by decide) (by decide),
              hrb0 .x19 (by decide) (by decide) (by decide), hx13_17, hx14_17, hx19_17]; rfl
        have hb2Fin : sb3.getReg .x20 = (if a0 == 2#64 then a1 else wb2) := by
          rw [hrb3 .x20 (by decide) (by decide) (by decide), hb2Val,
              hrb1 .x13 (by decide) (by decide) (by decide), hrb0 .x13 (by decide) (by decide) (by decide),
              hrb1 .x14 (by decide) (by decide) (by decide), hrb0 .x14 (by decide) (by decide) (by decide),
              hrb1 .x20 (by decide) (by decide) (by decide), hrb0 .x20 (by decide) (by decide) (by decide),
              hx13_17, hx14_17, hx20_17]; rfl
        have hb3Fin : sb3.getReg .x21 = (if a0 == 3#64 then a1 else wb3) := by
          rw [hb3Val,
              hrb2 .x13 (by decide) (by decide) (by decide), hrb1 .x13 (by decide) (by decide) (by decide), hrb0 .x13 (by decide) (by decide) (by decide),
              hrb2 .x14 (by decide) (by decide) (by decide), hrb1 .x14 (by decide) (by decide) (by decide), hrb0 .x14 (by decide) (by decide) (by decide),
              hrb2 .x21 (by decide) (by decide) (by decide), hrb1 .x21 (by decide) (by decide) (by decide), hrb0 .x21 (by decide) (by decide) (by decide),
              hx13_17, hx14_17, hx21_17]; rfl
        have hPres : ∀ r, r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x30 → r ≠ .x31 →
            sb3.getReg r = s17.getReg r := by
          intro r h18 h19 h20 h21 h30 h31
          rw [hrb3 r h21 h30 h31, hrb2 r h20 h30 h31, hrb1 r h19 h30 h31, hrb0 r h18 h30 h31]
        -- Effect emit (idx 76..78) + store8_ret (idx 79..90)
        obtain ⟨se, hse, hpe, hce, hcoe, hre, hE0, hE1, hE2⟩ :=
          exec_eff3_obs sb3 76 .x13 .x8 hcb3 hpb3 (by decide)
            (by rw [hPres .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx17])
            rfl rfl rfl
        rw [hcb3] at hce; rw [hcob3] at hcoe
        obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, hF0, hF1, hF2⟩ :=
          exec_store8_ret_obs se 79 0#12 1#12 0#12 .x8 1#64 wWin wPr (wCnt + 1#64)
            (if a0 == 0#64 then a1 else wb0) (if a0 == 1#64 then a1 else wb1)
            (if a0 == 2#64 then a1 else wb2) (if a0 == 3#64 then a1 else wb3)
            hce hpe (by decide)
            (by rw [hre, hPres .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx1])
            (by rw [hre, hPres .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx5])
            (by rw [hre, hPres .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx6])
            (by rw [hre, hPres .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx7])
            (by rw [hre, hPres .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; rfl)
            (by rw [hre, hPres .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx16])
            (by rw [hre, hb0Fin]) (by rw [hre, hb1Fin]) (by rw [hre, hb2Fin]) (by rw [hre, hb3Fin])
            (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hmid : stepNWithObs 9 s8 = some (s17,
            [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 192#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 196#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 200#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 204#64, memAddr := none, cost := { alu := 1 } } ]) :=
          stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
            (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 (stepNWithObs_cons hs14
              (stepNWithObs_cons hs15 (stepNWithObs_cons hs16 (stepNWithObs_cons hs17 rfl))))))))
        have hTot := stepNWithObs_append (stepNWithObs_append (stepNWithObs_append (stepNWithObs_append
          (stepNWithObs_append (stepNWithObs_append (stepNWithObs_append hs8 hmid) hsb0) hsb1) hsb2) hsb3) hse) hsf
        have hTrEq : tr = ((((((load8Trace ++
            [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 192#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 196#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 200#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 204#64, memAddr := none, cost := { alu := 1 } } ]) ++
            bidCmovTrace 52) ++ bidCmovTrace 58) ++ bidCmovTrace 64) ++ bidCmovTrace 70) ++
            eff3Trace 76) ++ store8RetTrace 79 := by
          simp [tr, auctionObsTrace, hCntOk, List.append_assoc]
        refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
          by rw [hcostf, hcoe]; exact ⟨by decide, by decide, by decide, by decide⟩,
          by simpa [exp, auctionExpected, hCntOk] using hx10f,
          by rw [hx11f, hre, hPres .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]
             simp [exp, auctionExpected, hCntOk],
          by simpa [exp, auctionExpected, hCntOk] using hx12f,
          by simpa [exp, auctionExpected, hCntOk] using hOut, ?_⟩
        intro t e0 e1 heq
        simp [exp, auctionExpected, hCntOk] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨by rw [hF0, hE0],
          by rw [hF1, hE1, hPres .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13_17],
          fun _ => by rw [hF2, hE2, hPres .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr17]; rfl⟩
      · have hCntF : BitVec.ult wCnt 1000000#64 = false := Bool.eq_false_iff.mpr hCntOk
        obtain ⟨s16, hs16, hp16, hc16, _, hco16, hr16⟩ := mk_obs_pc (by
          have hx8_15 : s15.getReg .x8 = wCnt := by rw [hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx8]
          have hx29_15 : s15.getReg .x29 = 1000000#64 := by rw [hr15]; rfl
          have hst := obs_br_step f50 rfl rfl rfl (step_BGEU s15 .x8 .x29 352#13 f50 rfl (fun _ => by rw [hp15]; decide))
          rw [hp15, hx8_15, hx29_15, hCntF] at hst
          simpa [show (CODE_BASE + 200#64) + BitVec.signExtend 64 352#13 = CODE_BASE + 552#64 by decide] using hst)
        rw [hc15] at hc16; rw [hco15] at hco16
        obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, _, _, _⟩ :=
          exec_store8_ret_obs s16 138 1#12 0#12 1#12 .x0 1#64 wWin wPr wCnt wb0 wb1 wb2 wb3
            hc16 hp16 (by decide)
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx1])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx5])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx6])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx7])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx8])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx16])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx18])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx19])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx20])
            (by rw [hr16, hr15]; simp [hr14, hr13, hr12, hr11, hr10, hr9, hx21])
            (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hmid : stepNWithObs 8 s8 = some (s16,
            [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 192#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 196#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 200#64, memAddr := none, cost := { branch := 1 } } ]) :=
          stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
            (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 (stepNWithObs_cons hs14
              (stepNWithObs_cons hs15 (stepNWithObs_cons hs16 rfl)))))))
        have hTot := stepNWithObs_append (stepNWithObs_append hs8 hmid) hsf
        have hTrEq : tr = (load8Trace ++
            [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } }
            , { pc := CODE_BASE + 192#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 196#64, memAddr := none, cost := { alu := 1 } }
            , { pc := CODE_BASE + 200#64, memAddr := none, cost := { branch := 1 } } ]) ++
            store8RetTrace 138 := by simp [tr, auctionObsTrace, hCntF, List.append_assoc]
        refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
          by rw [hcostf, hco16]; exact ⟨by decide, by decide, by decide, by decide⟩,
          by simpa [exp, auctionExpected, hCntF] using hx10f,
          by rw [hx11f]; simp [exp, auctionExpected, hCntF],
          by simpa [exp, auctionExpected, hCntF] using hx12f,
          by simpa [exp, auctionExpected, hCntF] using hOut,
          fun _ _ _ h => by simp [exp, auctionExpected, hCntF] at h⟩
    · have hne : (wSt == 1#64) = false := beq_false_of_ne hOpen
      have hneB : (wSt != 1#64) = true := bne_iff_ne.mpr hOpen
      obtain ⟨s13, hs13, hp13, hc13, _, hco13, hr13⟩ := mk_obs_pc (by
        have hx5_12 : s12.getReg .x5 = wSt := by rw [hr12]; simp [hr11, hr10, hr9, hx5]
        have hx28_12 : s12.getReg .x28 = 1#64 := by rw [hr12]; rfl
        have hst := obs_br_step f47 rfl rfl rfl (step_BNE s12 .x5 .x28 364#13 f47 rfl (fun _ => by rw [hp12]; decide))
        rw [hp12, hx5_12, hx28_12, hneB] at hst
        simpa [show (CODE_BASE + 188#64) + BitVec.signExtend 64 364#13 = CODE_BASE + 552#64 by decide] using hst)
      rw [hc12] at hc13; rw [hco12] at hco13
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, _, _, _⟩ :=
        exec_store8_ret_obs s13 138 1#12 0#12 1#12 .x0 wSt wWin wPr wCnt wb0 wb1 wb2 wb3
          hc13 hp13 (by decide)
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx1])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx5])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx6])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx7])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx8])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx16])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx18])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx19])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx20])
          (by rw [hr13, hr12]; simp [hr11, hr10, hr9, hx21])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 5 s8 = some (s13,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } } ]) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
          (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 rfl))))
      have hTot := stepNWithObs_append (stepNWithObs_append hs8 hmid) hsf
      have hTrEq : tr = (load8Trace ++
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 184#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 188#64, memAddr := none, cost := { branch := 1 } } ]) ++
          store8RetTrace 138 := by simp [tr, auctionObsTrace, hneB, List.append_assoc]
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hco13]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected, hne] using hx10f,
        by rw [hx11f]; simp [exp, auctionExpected, hne],
        by simpa [exp, auctionExpected, hne] using hx12f,
        by simpa [exp, auctionExpected, hne] using hOut,
        fun _ _ _ h => by simp [exp, auctionExpected, hne] at h⟩
  · -- Handler 2: close()
    have f8 : s8.code s8.pc = some (encode (.BEQ .x12 .x0 88#13)) := by
      rw [hc8, hp8]; exact fetch_at 8 (.BEQ .x12 .x0 88#13) rfl (by decide)
    obtain ⟨s9, hs9, hp9, hc9, _, hco9, hr9⟩ := mk_obs_pc (by
      have hst := obs_br_step f8 rfl rfl rfl (step_BEQ s8 .x12 .x0 88#13 f8 rfl (fun _ => by rw [hp8]; decide))
      rw [hp8, hx12] at hst
      simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
    rw [hc8] at hc9; rw [hco8] at hco9
    have f9 : s9.code s9.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc9, hp9]; exact fetch_at 9 (.ADDI .x28 .x0 1#12) rfl (by decide)
    obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_obs_reg (by
      have hst := obs_alu_step f9 trivial rfl rfl (step_ADDI s9 .x28 .x0 1#12 f9)
      rw [hp9] at hst
      simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide,
             show s9.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst)
    rw [hc9] at hc10; rw [hco9] at hco10
    have f10 : s10.code s10.pc = some (encode (.BEQ .x12 .x28 144#13)) := by
      rw [hc10, hp10]; exact fetch_at 10 (.BEQ .x12 .x28 144#13) rfl (by decide)
    obtain ⟨s11, hs11, hp11, hc11, _, hco11, hr11⟩ := mk_obs_pc (by
      have hx12_10 : s10.getReg .x12 = 2#64 := by rw [hr10]; simp [hr9, hx12]
      have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10]; rfl
      have hst := obs_br_step f10 rfl rfl rfl (step_BEQ s10 .x12 .x28 144#13 f10 rfl (fun _ => by rw [hp10]; decide))
      rw [hp10, hx12_10, hx28_10] at hst
      simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
    rw [hc10] at hc11; rw [hco10] at hco11
    have f11 : s11.code s11.pc = some (encode (.ADDI .x28 .x0 2#12)) := by
      rw [hc11, hp11]; exact fetch_at 11 (.ADDI .x28 .x0 2#12) rfl (by decide)
    obtain ⟨s12, hs12, hp12, hc12, _, hco12, hr12⟩ := mk_obs_reg (by
      have hst := obs_alu_step f11 trivial rfl rfl (step_ADDI s11 .x28 .x0 2#12 f11)
      rw [hp11] at hst
      simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide,
             show s11.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst)
    rw [hc11] at hc12; rw [hco11] at hco12
    have f12 : s12.code s12.pc = some (encode (.BEQ .x12 .x28 316#13)) := by
      rw [hc12, hp12]; exact fetch_at 12 (.BEQ .x12 .x28 316#13) rfl (by decide)
    obtain ⟨s13, hs13, hp13, hc13, _, hco13, hr13⟩ := mk_obs_pc (by
      have hx12_12 : s12.getReg .x12 = 2#64 := by rw [hr12]; simp [hr11, hr10, hr9, hx12]
      have hx28_12 : s12.getReg .x28 = 2#64 := by rw [hr12]; rfl
      have hst := obs_br_step f12 rfl rfl rfl (step_BEQ s12 .x12 .x28 316#13 f12 rfl (fun _ => by rw [hp12]; decide))
      rw [hp12, hx12_12, hx28_12] at hst
      simpa [show (CODE_BASE + 48#64) + BitVec.signExtend 64 316#13 = CODE_BASE + 364#64 by decide] using hst)
    rw [hc12] at hc13; rw [hco12] at hco13
    have f91 : s13.code s13.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc13, hp13]; exact fetch_at 91 (.ADDI .x28 .x0 1#12) rfl (by decide)
    obtain ⟨s14, hs14, hp14, hc14, _, hco14, hr14⟩ := mk_obs_reg (by
      have hst := obs_alu_step f91 trivial rfl rfl (step_ADDI s13 .x28 .x0 1#12 f91)
      rw [hp13] at hst
      simpa [show (CODE_BASE + 364#64) + 4#64 = CODE_BASE + 368#64 by decide,
             show s13.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst)
    rw [hc13] at hc14; rw [hco13] at hco14
    have f92 : s14.code s14.pc = some (encode (.BNE .x5 .x28 184#13)) := by
      rw [hc14, hp14]; exact fetch_at 92 (.BNE .x5 .x28 184#13) rfl (by decide)
    by_cases hOpen : wSt = 1#64
    · subst hOpen
      obtain ⟨s15, hs15, hp15, hc15, _, hco15, hr15⟩ := mk_obs_pc (by
        have hx5_14 : s14.getReg .x5 = 1#64 := by rw [hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5]
        have hx28_14 : s14.getReg .x28 = 1#64 := by rw [hr14]; rfl
        have hst := obs_br_step f92 rfl rfl rfl (step_BNE s14 .x5 .x28 184#13 f92 rfl (fun _ => by rw [hp14]; decide))
        rw [hp14, hx5_14, hx28_14] at hst
        simpa [show (CODE_BASE + 368#64) + 4#64 = CODE_BASE + 372#64 by decide] using hst)
      rw [hc14] at hc15; rw [hco14] at hco15
      have f93 : s15.code s15.pc = some (encode (.ADDI .x5 .x0 2#12)) := by
        rw [hc15, hp15]; exact fetch_at 93 (.ADDI .x5 .x0 2#12) rfl (by decide)
      obtain ⟨s16, hs16, hp16, hc16, _, hco16, hr16⟩ := mk_obs_reg (by
        have hst := obs_alu_step f93 trivial rfl rfl (step_ADDI s15 .x5 .x0 2#12 f93)
        rw [hp15] at hst
        simpa [show (CODE_BASE + 372#64) + 4#64 = CODE_BASE + 376#64 by decide,
               show s15.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst)
      rw [hc15] at hc16; rw [hco15] at hco16
      have f94 : s16.code s16.pc = some (encode (.ADDI .x6 .x0 0#12)) := by
        rw [hc16, hp16]; exact fetch_at 94 (.ADDI .x6 .x0 0#12) rfl (by decide)
      obtain ⟨s17, hs17, hp17, hc17, _, hco17, hr17⟩ := mk_obs_reg (by
        have hst := obs_alu_step f94 trivial rfl rfl (step_ADDI s16 .x6 .x0 0#12 f94)
        rw [hp16] at hst
        simpa [show (CODE_BASE + 376#64) + 4#64 = CODE_BASE + 380#64 by decide,
               show s16.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst)
      rw [hc16] at hc17; rw [hco16] at hco17
      have f95 : s17.code s17.pc = some (encode (.ADDI .x7 .x18 0#12)) := by
        rw [hc17, hp17]; exact fetch_at 95 (.ADDI .x7 .x18 0#12) rfl (by decide)
      obtain ⟨s18, hs18, hp18, hc18, _, hco18, hr18⟩ := mk_obs_reg (by
        have hx18_17 : s17.getReg .x18 = wb0 := by rw [hr17]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx18]
        have hst := obs_alu_step f95 trivial rfl rfl (step_ADDI s17 .x7 .x18 0#12 f95)
        rw [hp17, hx18_17, add_zero_imm wb0] at hst
        simpa [show (CODE_BASE + 380#64) + 4#64 = CODE_BASE + 384#64 by decide] using hst)
      rw [hc17] at hc18; rw [hco17] at hco18
      -- 3 branchless argmax steps (idx 96..122)
      obtain ⟨sa1, hsa1, hpa1, hca1, _, hcoa1, hv1, hw1, hra1⟩ :=
        exec_argmax_step_obs s18 96 1#12 .x19 (by decide) hc18 hp18 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hc18] at hca1; rw [hco18] at hcoa1
      obtain ⟨sa2, hsa2, hpa2, hca2, _, hcoa2, hv2, hw2, hra2⟩ :=
        exec_argmax_step_obs sa1 105 2#12 .x20 (by decide) hca1 hpa1 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hca1] at hca2; rw [hcoa1] at hcoa2
      obtain ⟨sa3, hsa3, hpa3, hca3, _, hcoa3, hv3, hw3, hra3⟩ :=
        exec_argmax_step_obs sa2 114 3#12 .x21 (by decide) hca2 hpa2 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hca2] at hca3; rw [hcoa2] at hcoa3
      have hPresA : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
          sa3.getReg r = s18.getReg r := by
        intro r h6 h7 h29 h30 h31
        rw [hra3 r h6 h7 h29 h30 h31, hra2 r h6 h7 h29 h30 h31, hra1 r h6 h7 h29 h30 h31]
      have hx19_18 : s18.getReg .x19 = wb1 := by rw [hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx19]
      have hx20_18 : s18.getReg .x20 = wb2 := by rw [hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx20]
      have hx21_18 : s18.getReg .x21 = wb3 := by rw [hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx21]
      have hx6_18 : s18.getReg .x6 = 0#64 := by rw [hr18]; simp [hr17]
      have hx7_18 : s18.getReg .x7 = wb0 := by rw [hr18]; rfl
      have hPriceFin : sa3.getReg .x7 = (computeWinner wb0 wb1 wb2 wb3).2 := by
        rw [hv3, hra2 .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_18,
            hv2, hra1 .x20 (by decide) (by decide) (by decide) (by decide) (by decide), hx20_18,
            hv1, hx19_18, hx7_18]; rfl
      have hWinFin : sa3.getReg .x6 = (computeWinner wb0 wb1 wb2 wb3).1 := by
        rw [hw3, hra2 .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
            hra1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_18,
            hv2, hw2, hra1 .x20 (by decide) (by decide) (by decide) (by decide) (by decide), hx20_18,
            hv1, hw1, hx19_18, hx7_18, hx6_18]; rfl
      -- Effect emit (idx 123..125) + store8_ret (idx 126..137)
      obtain ⟨se, hse, hpe, hce, hcoe, hre, hE0, hE1, hE2⟩ :=
        exec_eff3_obs sa3 123 .x6 .x7 hca3 hpa3 (by decide)
          (by rw [hPresA .x17 (by decide) (by decide) (by decide) (by decide) (by decide), hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx17])
          rfl rfl rfl
      rw [hca3] at hce; rw [hcoa3] at hcoe
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, hF0, hF1, hF2⟩ :=
        exec_store8_ret_obs se 126 0#12 1#12 0#12 .x6 2#64 (computeWinner wb0 wb1 wb2 wb3).1
          (computeWinner wb0 wb1 wb2 wb3).2 wCnt wb0 wb1 wb2 wb3
          hce hpe (by decide)
          (by rw [hre, hPresA .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx1])
          (by rw [hre, hPresA .x5 (by decide) (by decide) (by decide) (by decide) (by decide), hr18]; simp [hr17, hr16])
          (by rw [hre, hWinFin]) (by rw [hre, hPriceFin])
          (by rw [hre, hPresA .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx8])
          (by rw [hre, hPresA .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx16])
          (by rw [hre, hPresA .x18 (by decide) (by decide) (by decide) (by decide) (by decide), hr18]; simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hx18])
          (by rw [hre, hPresA .x19 (by decide) (by decide) (by decide) (by decide) (by decide), hx19_18])
          (by rw [hre, hPresA .x20 (by decide) (by decide) (by decide) (by decide) (by decide), hx20_18])
          (by rw [hre, hPresA .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_18])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 10 s8 = some (s18,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 364#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 368#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 372#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 376#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 380#64, memAddr := none, cost := { alu := 1 } } ]) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
          (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 (stepNWithObs_cons hs14
            (stepNWithObs_cons hs15 (stepNWithObs_cons hs16 (stepNWithObs_cons hs17
              (stepNWithObs_cons hs18 rfl)))))))))
      have hTot := stepNWithObs_append (stepNWithObs_append (stepNWithObs_append (stepNWithObs_append
        (stepNWithObs_append (stepNWithObs_append hs8 hmid) hsa1) hsa2) hsa3) hse) hsf
      have hTrEq : tr = (((((load8Trace ++
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 364#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 368#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 372#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 376#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 380#64, memAddr := none, cost := { alu := 1 } } ]) ++
          argmaxStepTrace 96) ++ argmaxStepTrace 105) ++ argmaxStepTrace 114) ++
          eff3Trace 123) ++ store8RetTrace 126 := by simp [tr, auctionObsTrace, List.append_assoc]
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hcoe]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected] using hx10f,
        by rw [hx11f, hre, hWinFin, add_zero_imm]; rfl,
        by simpa [exp, auctionExpected] using hx12f,
        by simpa [exp, auctionExpected] using hOut, ?_⟩
      intro t e0 e1 heq
      simp [exp, auctionExpected] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨by rw [hF0, hE0], by rw [hF1, hE1, hWinFin], fun _ => by rw [hF2, hE2, hPriceFin]⟩
    · have hne : (wSt == 1#64) = false := beq_false_of_ne hOpen
      have hneB : (wSt != 1#64) = true := bne_iff_ne.mpr hOpen
      obtain ⟨s15, hs15, hp15, hc15, _, hco15, hr15⟩ := mk_obs_pc (by
        have hx5_14 : s14.getReg .x5 = wSt := by rw [hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5]
        have hx28_14 : s14.getReg .x28 = 1#64 := by rw [hr14]; rfl
        have hst := obs_br_step f92 rfl rfl rfl (step_BNE s14 .x5 .x28 184#13 f92 rfl (fun _ => by rw [hp14]; decide))
        rw [hp14, hx5_14, hx28_14, hneB] at hst
        simpa [show (CODE_BASE + 368#64) + BitVec.signExtend 64 184#13 = CODE_BASE + 552#64 by decide] using hst)
      rw [hc14] at hc15; rw [hco14] at hco15
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, _, _, _⟩ :=
        exec_store8_ret_obs s15 138 1#12 0#12 1#12 .x0 wSt wWin wPr wCnt wb0 wb1 wb2 wb3
          hc15 hp15 (by decide)
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx1])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx6])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx7])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx8])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx16])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx18])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx19])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx20])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx21])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 7 s8 = some (s15,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 364#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 368#64, memAddr := none, cost := { branch := 1 } } ]) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
          (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 (stepNWithObs_cons hs14
            (stepNWithObs_cons hs15 rfl))))))
      have hTot := stepNWithObs_append (stepNWithObs_append hs8 hmid) hsf
      have hTrEq : tr = (load8Trace ++
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 364#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 368#64, memAddr := none, cost := { branch := 1 } } ]) ++
          store8RetTrace 138 := by simp [tr, auctionObsTrace, hne, List.append_assoc]
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hco15]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected, hne] using hx10f,
        by rw [hx11f]; simp [exp, auctionExpected, hne],
        by simpa [exp, auctionExpected, hne] using hx12f,
        by simpa [exp, auctionExpected, hne] using hOut,
        fun _ _ _ h => by simp [exp, auctionExpected, hne] at h⟩
  · -- Handler 3: reveal_winner()
    have f8 : s8.code s8.pc = some (encode (.BEQ .x12 .x0 88#13)) := by
      rw [hc8, hp8]; exact fetch_at 8 (.BEQ .x12 .x0 88#13) rfl (by decide)
    obtain ⟨s9, hs9, hp9, hc9, _, hco9, hr9⟩ := mk_obs_pc (by
      have hst := obs_br_step f8 rfl rfl rfl (step_BEQ s8 .x12 .x0 88#13 f8 rfl (fun _ => by rw [hp8]; decide))
      rw [hp8, hx12] at hst
      simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
    rw [hc8] at hc9; rw [hco8] at hco9
    have f9 : s9.code s9.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc9, hp9]; exact fetch_at 9 (.ADDI .x28 .x0 1#12) rfl (by decide)
    obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_obs_reg (by
      have hst := obs_alu_step f9 trivial rfl rfl (step_ADDI s9 .x28 .x0 1#12 f9)
      rw [hp9] at hst
      simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide,
             show s9.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst)
    rw [hc9] at hc10; rw [hco9] at hco10
    have f10 : s10.code s10.pc = some (encode (.BEQ .x12 .x28 144#13)) := by
      rw [hc10, hp10]; exact fetch_at 10 (.BEQ .x12 .x28 144#13) rfl (by decide)
    obtain ⟨s11, hs11, hp11, hc11, _, hco11, hr11⟩ := mk_obs_pc (by
      have hx12_10 : s10.getReg .x12 = 3#64 := by rw [hr10]; simp [hr9, hx12]
      have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10]; rfl
      have hst := obs_br_step f10 rfl rfl rfl (step_BEQ s10 .x12 .x28 144#13 f10 rfl (fun _ => by rw [hp10]; decide))
      rw [hp10, hx12_10, hx28_10] at hst
      simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
    rw [hc10] at hc11; rw [hco10] at hco11
    have f11 : s11.code s11.pc = some (encode (.ADDI .x28 .x0 2#12)) := by
      rw [hc11, hp11]; exact fetch_at 11 (.ADDI .x28 .x0 2#12) rfl (by decide)
    obtain ⟨s12, hs12, hp12, hc12, _, hco12, hr12⟩ := mk_obs_reg (by
      have hst := obs_alu_step f11 trivial rfl rfl (step_ADDI s11 .x28 .x0 2#12 f11)
      rw [hp11] at hst
      simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide,
             show s11.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst)
    rw [hc11] at hc12; rw [hco11] at hco12
    have f12 : s12.code s12.pc = some (encode (.BEQ .x12 .x28 316#13)) := by
      rw [hc12, hp12]; exact fetch_at 12 (.BEQ .x12 .x28 316#13) rfl (by decide)
    obtain ⟨s13, hs13, hp13, hc13, _, hco13, hr13⟩ := mk_obs_pc (by
      have hx12_12 : s12.getReg .x12 = 3#64 := by rw [hr12]; simp [hr11, hr10, hr9, hx12]
      have hx28_12 : s12.getReg .x28 = 2#64 := by rw [hr12]; rfl
      have hst := obs_br_step f12 rfl rfl rfl (step_BEQ s12 .x12 .x28 316#13 f12 rfl (fun _ => by rw [hp12]; decide))
      rw [hp12, hx12_12, hx28_12] at hst
      simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
    rw [hc12] at hc13; rw [hco12] at hco13
    have f13 : s13.code s13.pc = some (encode (.ADDI .x28 .x0 2#12)) := by
      rw [hc13, hp13]; exact fetch_at 13 (.ADDI .x28 .x0 2#12) rfl (by decide)
    obtain ⟨s14, hs14, hp14, hc14, _, hco14, hr14⟩ := mk_obs_reg (by
      have hst := obs_alu_step f13 trivial rfl rfl (step_ADDI s13 .x28 .x0 2#12 f13)
      rw [hp13] at hst
      simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide,
             show s13.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst)
    rw [hc13] at hc14; rw [hco13] at hco14
    have f14 : s14.code s14.pc = some (encode (.BNE .x5 .x28 496#13)) := by
      rw [hc14, hp14]; exact fetch_at 14 (.BNE .x5 .x28 496#13) rfl (by decide)
    by_cases hClosed : wSt = 2#64
    · subst hClosed
      obtain ⟨s15, hs15, hp15, hc15, _, hco15, hr15⟩ := mk_obs_pc (by
        have hx5_14 : s14.getReg .x5 = 2#64 := by rw [hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5]
        have hx28_14 : s14.getReg .x28 = 2#64 := by rw [hr14]; rfl
        have hst := obs_br_step f14 rfl rfl rfl (step_BNE s14 .x5 .x28 496#13 f14 rfl (fun _ => by rw [hp14]; decide))
        rw [hp14, hx5_14, hx28_14] at hst
        simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst)
      rw [hc14] at hc15; rw [hco14] at hco15
      obtain ⟨se, hse, hpe, hce, hcoe, hre, hE0, hE1, hE2⟩ :=
        exec_eff3_obs s15 15 .x6 .x7 hc15 hp15 (by decide)
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx17]) rfl rfl rfl
      rw [hc15] at hce; rw [hco15] at hcoe
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, hF0, hF1, hF2⟩ :=
        exec_store8_ret_obs se 18 0#12 1#12 0#12 .x6 2#64 wWin wPr wCnt wb0 wb1 wb2 wb3
          hce hpe (by decide)
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx1])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx6])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx7])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx8])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx16])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx18])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx19])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx20])
          (by rw [hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx21])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 7 s8 = some (s15,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } } ]) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
          (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 (stepNWithObs_cons hs14
            (stepNWithObs_cons hs15 rfl))))))
      have hTot := stepNWithObs_append (stepNWithObs_append (stepNWithObs_append hs8 hmid) hse) hsf
      have hTrEq : tr = ((load8Trace ++
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } } ]) ++
          eff3Trace 15) ++ store8RetTrace 18 := by simp [tr, auctionObsTrace, List.append_assoc]
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hcoe]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected] using hx10f,
        by rw [hx11f, hre, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx6, exp, auctionExpected],
        by simpa [exp, auctionExpected] using hx12f,
        by simpa [exp, auctionExpected] using hOut, ?_⟩
      intro t e0 e1 heq
      simp [exp, auctionExpected] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨by rw [hF0, hE0],
        by rw [hF1, hE1, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx6],
        fun _ => by rw [hF2, hE2, hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx7]⟩
    · have hne : (wSt == 2#64) = false := beq_false_of_ne hClosed
      have hneB : (wSt != 2#64) = true := bne_iff_ne.mpr hClosed
      obtain ⟨s15, hs15, hp15, hc15, _, hco15, hr15⟩ := mk_obs_pc (by
        have hx5_14 : s14.getReg .x5 = wSt := by rw [hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5]
        have hx28_14 : s14.getReg .x28 = 2#64 := by rw [hr14]; rfl
        have hst := obs_br_step f14 rfl rfl rfl (step_BNE s14 .x5 .x28 496#13 f14 rfl (fun _ => by rw [hp14]; decide))
        rw [hp14, hx5_14, hx28_14, hneB] at hst
        simpa [show (CODE_BASE + 56#64) + BitVec.signExtend 64 496#13 = CODE_BASE + 552#64 by decide] using hst)
      rw [hc14] at hc15; rw [hco14] at hco15
      obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, _, _, _⟩ :=
        exec_store8_ret_obs s15 138 1#12 0#12 1#12 .x0 wSt wWin wPr wCnt wb0 wb1 wb2 wb3
          hc15 hp15 (by decide)
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx1])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx5])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx6])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx7])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx8])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx16])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx18])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx19])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx20])
          (by rw [hr15, hr14]; simp [hr13, hr12, hr11, hr10, hr9, hx21])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hmid : stepNWithObs 7 s8 = some (s15,
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } } ]) :=
        stepNWithObs_cons hs9 (stepNWithObs_cons hs10 (stepNWithObs_cons hs11
          (stepNWithObs_cons hs12 (stepNWithObs_cons hs13 (stepNWithObs_cons hs14
            (stepNWithObs_cons hs15 rfl))))))
      have hTot := stepNWithObs_append (stepNWithObs_append hs8 hmid) hsf
      have hTrEq : tr = (load8Trace ++
          [ { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 44#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }
          , { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } }
          , { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } } ]) ++
          store8RetTrace 138 := by simp [tr, auctionObsTrace, hne, List.append_assoc]
      refine ⟨sf, by rw [hTrEq]; exact hTot, hpcf,
        by rw [hcostf, hco15]; exact ⟨by decide, by decide, by decide, by decide⟩,
        by simpa [exp, auctionExpected, hne] using hx10f,
        by rw [hx11f]; simp [exp, auctionExpected, hne],
        by simpa [exp, auctionExpected, hne] using hx12f,
        by simpa [exp, auctionExpected, hne] using hOut,
        fun _ _ _ h => by simp [exp, auctionExpected, hne] at h⟩

/-! ### Canonical RV64 Admission Theorems (`TotalCorrectRv64`, `WithinBudgetRv64`, `NonVacuous`) -/

private theorem eval_and_elim {f : Nat} {o c n : CanonEnv} {e1 e2 : CanonExpr}
    (h : WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.binOp .and e1 e2) = some (.bool true)) :
    WrelaCore.Core.Canonical.evalExpr f o c n e1 = some (.bool true) ∧ WrelaCore.Core.Canonical.evalExpr f o c n e2 = some (.bool true) := by
  simp only [WrelaCore.Core.Canonical.evalExpr] at h
  cases h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 with
  | none => rw [h1] at h; cases h
  | some v1 =>
    rw [h1] at h
    cases h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 with
    | none => rw [h2] at h; cases h
    | some v2 =>
      rw [h2] at h
      cases v1 <;> cases v2 <;> simp [evalBinOp] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem inv_extract (wSt wWin wPr wCnt wb0 wb1 wb2 wb3 : Word)
    (hInv : (toTransitionContract canonicalBehavior).inv
      (wordsToStateEnv
        (match canonicalBehavior with | .transition t => t.states | _ => [])
        [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3])) :
    wSt.toNat ≤ 2 ∧ wWin.toNat < 4 ∧ wCnt.toNat ≤ 1000000 ∧
    (wSt.toNat < 2 → wWin.toNat = 0 ∧ wPr.toNat = 0) ∧
    wb0.toNat ≤ 1000000000 ∧ wb1.toNat ≤ 1000000000 ∧
    wb2.toNat ≤ 1000000000 ∧ wb3.toNat ≤ 1000000000 := by
  have h0 := hInv _ (List.Mem.head _)
  unfold evalProp CANON_EVAL_FUEL at h0
  have ⟨c1, r1⟩ := eval_and_elim h0
  have ⟨c2, r2⟩ := eval_and_elim r1
  have ⟨c3, r3⟩ := eval_and_elim r2
  have ⟨c4, r4⟩ := eval_and_elim r3
  have ⟨c5, r5⟩ := eval_and_elim r4
  have ⟨c6, r6⟩ := eval_and_elim r5
  have ⟨c7, c8⟩ := eval_and_elim r6
  simp [canonicalBehavior, wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange, evalValEq] at c1 c2 c3 c4 c5 c6 c7 c8
  refine ⟨c1, c2, c3, ?_, c5, c6, c7, c8⟩
  intro hlt
  rcases c4 with hge | ⟨hw, hp⟩
  · omega
  · exact ⟨hw, hp⟩

private theorem inv_make (st win pr cnt b0 b1 b2 b3 : Nat)
    (h1 : st ≤ 2) (h2 : win < 4) (h3 : cnt ≤ 1000000)
    (h4 : st < 2 → win = 0 ∧ pr = 0)
    (h5 : b0 ≤ 1000000000) (h6 : b1 ≤ 1000000000) (h7 : b2 ≤ 1000000000) (h8 : b3 ≤ 1000000000) :
    (toTransitionContract canonicalBehavior).inv
      [("status", .u64 st), ("winner_id", .u64 win), ("clearing_price", .u64 pr),
       ("bid_count", .u64 cnt), ("bid0", .u64 b0), ("bid1", .u64 b1),
       ("bid2", .u64 b2), ("bid3", .u64 b3)] := by
  intro invE hinvE
  simp at hinvE; subst hinvE
  have d1 : decide (st ≤ 2) = true := decide_eq_true h1
  have d2 : decide (win < 4) = true := decide_eq_true h2
  have d3 : decide (cnt ≤ 1000000) = true := decide_eq_true h3
  have d5 : decide (b0 ≤ 1000000000) = true := decide_eq_true h5
  have d6 : decide (b1 ≤ 1000000000) = true := decide_eq_true h6
  have d7 : decide (b2 ≤ 1000000000) = true := decide_eq_true h7
  have d8 : decide (b3 ≤ 1000000000) = true := decide_eq_true h8
  have d4 : (!(decide (st < 2)) || ((win == 0) && (pr == 0))) = true := by
    by_cases hlt : st < 2
    · obtain ⟨hw, hp⟩ := h4 hlt
      simp [hlt, hw, hp]
    · simp [hlt]
  unfold evalProp
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
        d1, d2, d3, d4, d5, d6, d7, d8]

private theorem dom_submit_extract (sEnv : CanonEnv) (a0 a1 : Word)
    (hDom : evalProp sEnv ([("bidder", .u64 a0.toNat), ("secret_bid", .u64 a1.toNat)] ++ sEnv) sEnv
      (.binOp .and (.binOp .lt (.var "bidder") (.u64Lit 4))
                   (.binOp .le (.var "secret_bid") (.u64Lit 1000000000)))) :
    a0.toNat < 4 ∧ a1.toNat ≤ 1000000000 := by
  unfold evalProp at hDom
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hDom
  exact hDom

private def closeEnsureExpr : CanonExpr :=
  match canonicalBehavior with
  | .transition t =>
    match t.handlers with
    | _ :: _ :: h2 :: _ => h2.ensure
    | _ => .boolLit false
  | _ => .boolLit false

private theorem eval_close_ensure (wSt wWin wPr wCnt wb0 wb1 wb2 wb3 : Word) :
    let wp := computeWinner wb0 wb1 wb2 wb3
    let sOld : CanonEnv :=
      [("status", .u64 wSt.toNat), ("winner_id", .u64 wWin.toNat),
       ("clearing_price", .u64 wPr.toNat), ("bid_count", .u64 wCnt.toNat),
       ("bid0", .u64 wb0.toNat), ("bid1", .u64 wb1.toNat),
       ("bid2", .u64 wb2.toNat), ("bid3", .u64 wb3.toNat)]
    let sNew : CanonEnv :=
      [("status", .u64 2), ("winner_id", .u64 wp.1.toNat),
       ("clearing_price", .u64 wp.2.toNat), ("bid_count", .u64 wCnt.toNat),
       ("bid0", .u64 wb0.toNat), ("bid1", .u64 wb1.toNat),
       ("bid2", .u64 wb2.toNat), ("bid3", .u64 wb3.toNat)]
    evalProp sOld (envBind sOld "result" (.u64 wp.1.toNat)) sNew closeEnsureExpr := by
  intro wp sOld sNew
  unfold evalProp CANON_EVAL_FUEL closeEnsureExpr
  dsimp only [canonicalBehavior, sOld, sNew, wp, computeWinner]
  by_cases h1 : wb0.toNat < wb1.toNat
  · by_cases h2 : wb1.toNat < wb2.toNat
    · by_cases h3 : wb2.toNat < wb3.toNat
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
    · by_cases h3 : wb1.toNat < wb3.toNat
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
  · by_cases h2 : wb0.toNat < wb2.toNat
    · by_cases h3 : wb2.toNat < wb3.toNat
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
    · by_cases h3 : wb0.toNat < wb3.toNat
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]
      · simp [WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq, u64InRange, h1, h2, h3]

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨by decide, (fun _ h => by cases h), (fun ec hec => by simp at hec; subst hec; decide)⟩
    · refine ⟨by decide, ?_, ?_⟩
      · intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl
      · intro ec hec; simp at hec; subst hec; decide
    · exact ⟨by decide, (fun _ h => by cases h), (fun ec hec => by simp at hec; subst hec; decide)⟩
    · exact ⟨by decide, (fun _ h => by cases h), (fun ec hec => by simp at hec; subst hec; decide)⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv hDom
    rcases st with _ | ⟨wSt, _ | ⟨wWin, _ | ⟨wPr, _ | ⟨wCnt, _ | ⟨wb0, _ | ⟨wb1, _ | ⟨wb2, _ | ⟨wb3, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hStLen; done)
    have ⟨hStLe2, hWinLt4, hCntLeM, hPreZero, hb0Le, hb1Le, hb2Le, hb3Le⟩ :=
      inv_extract wSt wWin wPr wCnt wb0 wb1 wb2 wb3 hInv
    have hh4 : hIdx < 4 := by simp at hh; exact hh
    obtain ⟨s', hObs, hPc, hCost, hx10, hx11, hx12, hOut, hEff⟩ :=
      secretAuction_rv64_exec_obs wSt wWin wPr wCnt wb0 wb1 wb2 wb3 hIdx hh4 a0 a1 a2 entropyTape seedOpstTape
    have hStepN : stepN (auctionObsTrace hIdx wSt wCnt).length
        (initMachineStateAtFrame standardFrame candidateWords [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3]
          (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape) = some s' := by
      have h := stepNWithObs_fst_eq_stepN (auctionObsTrace hIdx wSt wCnt).length
        (initMachineStateAtFrame standardFrame candidateWords [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3]
          (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape)
      rw [hObs] at h
      exact h.symm
    have hCases : hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 := by omega
    rcases hCases with rfl | rfl | rfl | rfl
    · -- Handler 0: open()
      by_cases hOpen : wSt = 0#64
      · subst hOpen
        have ⟨hE0, hE1, _⟩ := hEff 0#64 1#64 0#64 rfl
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [1#64, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := hOut
        refine ⟨(auctionObsTrace 0 0#64 wCnt).length, s', [("auction_opened", [.u64 1])], hStepN, hPc, hCost,
          by rw [hx12]; simp [auctionExpected]; decide, ?_, ?_, ?_⟩
        · have hx12N : (s'.getReg .x12).toNat = 1 := by rw [hx12]; rfl
          simp [hx12N, readEffectsAt, readEffectAt, standardFrame, rv64EffectsToCanon?, rv64EffectToCanon?,
                hE0, hE1, wordToCanonVal]
        · dsimp only [List.length]; rw [hPost]
          simp only [wordsToStateEnv, wordToCanonVal, List.zip]
          exact inv_make 1 wWin.toNat wPr.toNat wCnt.toNat wb0.toNat wb1.toNat wb2.toNat wb3.toNat
            (by decide) hWinLt4 hCntLeM (fun _ => hPreZero (by decide)) hb0Le hb1Le hb2Le hb3Le
        · dsimp only [List.length]
          simp only [hx10, hx11, hPost]
          refine ⟨_, by simp, rfl, [], rfl, ?_, rfl, rfl, rfl, fun _ hc => by cases hc⟩
          intro sf hsf hnot
          simp at hsf hnot
          rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hnot
          all_goals rfl
      · have hne : (wSt == 0#64) = false := beq_false_of_ne hOpen
        have hStNe0 : wSt.toNat ≠ 0 := fun h => hOpen (BitVec.eq_of_toNat_eq h)
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := by
          simpa [auctionExpected, hne] using hOut
        refine ⟨(auctionObsTrace 0 wSt wCnt).length, s', [], hStepN, hPc, hCost,
          by rw [hx12]; simp [auctionExpected, hne], ?_, ?_, ?_⟩
        · have hx12Z : s'.getReg .x12 = 0#64 := by simpa [auctionExpected, hne] using hx12
          simp [hx12Z, readEffectsAt, rv64EffectsToCanon?]
        · dsimp only [List.length]; rw [hPost]; exact hInv
        · have hx10F : (s'.getReg .x10 == 0#64) = false := by rw [hx10]; simp [auctionExpected, hne]
          dsimp only [List.length]; simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
          refine ⟨_, by simp, rfl, [], rfl, (fun _ _ _ => rfl), ?_, rfl, rfl⟩
          intro hAcc
          unfold evalProp at hAcc
          simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
          exact hStNe0 hAcc
    · -- Handler 1: submit_bid(bidder = a0, secret_bid = a1)
      have ⟨ha0Lt4, ha1Le⟩ : a0.toNat < 4 ∧ a1.toNat ≤ 1000000000 := by
        rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
        simp at hh' hNm
        rcases hh' with rfl | rfl | rfl | rfl
        · simp at hNm
        · have hpEq : pEnv = [("bidder", .u64 a0.toNat), ("secret_bid", .u64 a1.toNat)] := by
            simp [bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
          subst hpEq; exact dom_submit_extract _ a0 a1 hDomE
        · simp at hNm
        · simp at hNm
      by_cases hAccCond : wSt = 1#64 ∧ BitVec.ult wCnt 1000000#64 = true
      · rcases hAccCond with ⟨rfl, hCntOk⟩
        have hCntLt : wCnt.toNat < 1000000 := by
          have : wCnt.toNat < (1000000#64 : Word).toNat := by simpa [BitVec.ult] using hCntOk
          have h1m : (1000000#64 : Word).toNat = 1000000 := rfl
          omega
        have hCnt1 : (wCnt + 1#64).toNat = wCnt.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have ⟨hE0, hE1, hE2⟩ := hEff 0#64 a0 (wCnt + 1#64) (by simp [auctionExpected, hCntOk])
        have hE2' := hE2 (by decide)
        let b0' := if a0 == 0#64 then a1 else wb0
        let b1' := if a0 == 1#64 then a1 else wb1
        let b2' := if a0 == 2#64 then a1 else wb2
        let b3' := if a0 == 3#64 then a1 else wb3
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [1#64, wWin, wPr, wCnt + 1#64, b0', b1', b2', b3'] := by
          simpa [auctionExpected, hCntOk, b0', b1', b2', b3'] using hOut
        refine ⟨(auctionObsTrace 1 1#64 wCnt).length, s', [("bid_recorded", [.u64 a0.toNat, .u64 (wCnt + 1#64).toNat])],
          hStepN, hPc, hCost, by rw [hx12]; simp [auctionExpected, hCntOk]; decide, ?_, ?_, ?_⟩
        · have hx12N : (s'.getReg .x12).toNat = 1 := by rw [hx12]; simp [auctionExpected, hCntOk]
          simp [hx12N, readEffectsAt, readEffectAt, standardFrame, rv64EffectsToCanon?, rv64EffectToCanon?,
                hE0, hE1, hE2', wordToCanonVal]
        · dsimp only [List.length]; rw [hPost]
          simp only [wordsToStateEnv, wordToCanonVal, List.zip]
          refine inv_make 1 wWin.toNat wPr.toNat (wCnt + 1#64).toNat b0'.toNat b1'.toNat b2'.toNat b3'.toNat
            (by decide) hWinLt4 (by omega) (fun _ => hPreZero (by decide)) ?_ ?_ ?_ ?_
          · dsimp only [b0']; split <;> assumption
          · dsimp only [b1']; split <;> assumption
          · dsimp only [b2']; split <;> assumption
          · dsimp only [b3']; split <;> assumption
        · have hx10Z : s'.getReg .x10 = 0#64 := by simpa [auctionExpected, hCntOk] using hx10
          have hx11V : s'.getReg .x11 = wCnt + 1#64 := by simpa [auctionExpected, hCntOk] using hx11
          dsimp only [List.length]; simp only [hx10Z, beq_self_eq_true, ↓reduceIte, hx11V, hPost]
          refine ⟨_, by simp, rfl, [("bidder", wordToCanonVal a0), ("secret_bid", wordToCanonVal a1)], rfl,
            ?_, ?_, rfl, ?_, fun _ hc => by cases hc⟩
          · intro sf hsf hnot
            simp at hsf hnot
            rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rfl
            · rfl
            · rfl
            · exact absurd rfl hnot.1
            · exact absurd rfl hnot.2.1
            · exact absurd rfl hnot.2.2.1
            · exact absurd rfl hnot.2.2.2.1
            · exact absurd rfl hnot.2.2.2.2
          · have hLt : decide (wCnt.toNat < 1000000) = true := decide_eq_true hCntLt
            unfold evalProp
            simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange, hLt]
          · have ha0Cases : a0 = 0#64 ∨ a0 = 1#64 ∨ a0 = 2#64 ∨ a0 = 3#64 := by
              have : a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 := by omega
              rcases this with h | h | h | h
              · exact Or.inl (BitVec.eq_of_toNat_eq h)
              · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
              · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
              · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
            have hC1 : wCnt.toNat + 1 < 18446744073709551616 := by omega
            unfold evalProp
            rcases ha0Cases with rfl | rfl | rfl | rfl <;>
              simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, envBind,
                    evalBinOp, evalValEq, u64InRange, b0', b1', b2', b3', hCnt1, hC1]
      · have hCondF : (wSt == 1#64 && BitVec.ult wCnt 1000000#64) = false := by
          by_cases hs : wSt = 1#64
          · subst hs
            have hc : BitVec.ult wCnt 1000000#64 = false := by
              cases h : BitVec.ult wCnt 1000000#64
              · rfl
              · exact absurd ⟨rfl, h⟩ hAccCond
            simp [hc]
          · simp [beq_false_of_ne hs]
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := by
          simpa [auctionExpected, hCondF] using hOut
        refine ⟨(auctionObsTrace 1 wSt wCnt).length, s', [], hStepN, hPc, hCost,
          by rw [hx12]; simp [auctionExpected, hCondF], ?_, ?_, ?_⟩
        · have hx12Z : s'.getReg .x12 = 0#64 := by simpa [auctionExpected, hCondF] using hx12
          simp [hx12Z, readEffectsAt, rv64EffectsToCanon?]
        · dsimp only [List.length]; rw [hPost]; exact hInv
        · have hx10F : (s'.getReg .x10 == 0#64) = false := by rw [hx10]; simp [auctionExpected, hCondF]
          dsimp only [List.length]; simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
          refine ⟨_, by simp, rfl, [("bidder", wordToCanonVal a0), ("secret_bid", wordToCanonVal a1)], rfl,
            (fun _ _ _ => rfl), ?_, rfl, rfl⟩
          intro hAcc
          unfold evalProp at hAcc
          simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
          rcases hAcc with ⟨hSt1, hCntLt⟩
          apply hAccCond
          exact ⟨BitVec.eq_of_toNat_eq hSt1, by change decide (wCnt.toNat < 1000000) = true; exact decide_eq_true hCntLt⟩
    · -- Handler 2: close()
      by_cases hOpen : wSt = 1#64
      · subst hOpen
        let wp := computeWinner wb0 wb1 wb2 wb3
        have ⟨hE0, hE1, hE2⟩ := hEff 0#64 wp.1 wp.2 rfl
        have hE2' := hE2 (by decide)
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [2#64, wp.1, wp.2, wCnt, wb0, wb1, wb2, wb3] := hOut
        refine ⟨(auctionObsTrace 2 1#64 wCnt).length, s', [("auction_closed", [.u64 wp.1.toNat, .u64 wp.2.toNat])],
          hStepN, hPc, hCost, by rw [hx12]; simp [auctionExpected]; decide, ?_, ?_, ?_⟩
        · have hx12N : (s'.getReg .x12).toNat = 1 := by rw [hx12]; rfl
          simp [hx12N, readEffectsAt, readEffectAt, standardFrame, rv64EffectsToCanon?, rv64EffectToCanon?,
                hE0, hE1, hE2', wordToCanonVal]
        · dsimp only [List.length]; rw [hPost]
          simp only [wordsToStateEnv, wordToCanonVal, List.zip]
          exact inv_make 2 wp.1.toNat wp.2.toNat wCnt.toNat wb0.toNat wb1.toNat wb2.toNat wb3.toNat
            (by decide) (computeWinner_id_lt_4 wb0 wb1 wb2 wb3) hCntLeM (fun h => by omega)
            hb0Le hb1Le hb2Le hb3Le
        · dsimp only [List.length]
          simp only [hx10, hx11, hPost]
          refine ⟨_, by simp, rfl, [], rfl, ?_, rfl, rfl, ?_, fun _ hc => by cases hc⟩
          · intro sf hsf hnot
            simp at hsf hnot
            rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hnot.1
            · exact absurd rfl hnot.2.1
            · exact absurd rfl hnot.2.2
            all_goals rfl
          · exact eval_close_ensure 1#64 wWin wPr wCnt wb0 wb1 wb2 wb3
      · have hne : (wSt == 1#64) = false := beq_false_of_ne hOpen
        have hStNe1 : wSt.toNat ≠ 1 := fun h => hOpen (BitVec.eq_of_toNat_eq h)
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := by
          simpa [auctionExpected, hne] using hOut
        refine ⟨(auctionObsTrace 2 wSt wCnt).length, s', [], hStepN, hPc, hCost,
          by rw [hx12]; simp [auctionExpected, hne], ?_, ?_, ?_⟩
        · have hx12Z : s'.getReg .x12 = 0#64 := by simpa [auctionExpected, hne] using hx12
          simp [hx12Z, readEffectsAt, rv64EffectsToCanon?]
        · dsimp only [List.length]; rw [hPost]; exact hInv
        · have hx10F : (s'.getReg .x10 == 0#64) = false := by rw [hx10]; simp [auctionExpected, hne]
          dsimp only [List.length]; simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
          refine ⟨_, by simp, rfl, [], rfl, (fun _ _ _ => rfl), ?_, rfl, rfl⟩
          intro hAcc
          unfold evalProp at hAcc
          simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
          exact hStNe1 hAcc
    · -- Handler 3: reveal_winner()
      by_cases hClosed : wSt = 2#64
      · subst hClosed
        have ⟨hE0, hE1, hE2⟩ := hEff 0#64 wWin wPr rfl
        have hE2' := hE2 (by decide)
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [2#64, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := hOut
        refine ⟨(auctionObsTrace 3 2#64 wCnt).length, s', [("winner_revealed", [.u64 wWin.toNat, .u64 wPr.toNat])],
          hStepN, hPc, hCost, by rw [hx12]; simp [auctionExpected]; decide, ?_, ?_, ?_⟩
        · have hx12N : (s'.getReg .x12).toNat = 1 := by rw [hx12]; rfl
          simp [hx12N, readEffectsAt, readEffectAt, standardFrame, rv64EffectsToCanon?, rv64EffectToCanon?,
                hE0, hE1, hE2', wordToCanonVal]
        · dsimp only [List.length]; rw [hPost]; exact hInv
        · have hx10Z : s'.getReg .x10 = 0#64 := hx10
          have hx11V : s'.getReg .x11 = wWin := hx11
          dsimp only [List.length]
          simp only [hx10Z, beq_self_eq_true, ↓reduceIte, hx11V, hPost]
          refine ⟨_, by simp, rfl, [], rfl, (fun _ _ _ => rfl), rfl, rfl, ?_, fun _ hc => by cases hc⟩
          unfold evalProp
          simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, envBind, evalBinOp, evalValEq]
      · have hne : (wSt == 2#64) = false := beq_false_of_ne hClosed
        have hStNe2 : wSt.toNat ≠ 2 := fun h => hClosed (BitVec.eq_of_toNat_eq h)
        have hPost : readOutWordsAt standardFrame.outBase s'.mem 8 = [wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3] := by
          simpa [auctionExpected, hne] using hOut
        refine ⟨(auctionObsTrace 3 wSt wCnt).length, s', [], hStepN, hPc, hCost,
          by rw [hx12]; simp [auctionExpected, hne], ?_, ?_, ?_⟩
        · have hx12Z : s'.getReg .x12 = 0#64 := by simpa [auctionExpected, hne] using hx12
          simp [hx12Z, readEffectsAt, rv64EffectsToCanon?]
        · dsimp only [List.length]; rw [hPost]; exact hInv
        · have hx10F : (s'.getReg .x10 == 0#64) = false := by rw [hx10]; simp [auctionExpected, hne]
          dsimp only [List.length]; simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
          refine ⟨_, by simp, rfl, [], rfl, (fun _ _ _ => rfl), ?_, rfl, rfl⟩
          intro hAcc
          unfold evalProp at hAcc
          simp [wordsToStateEnv, wordToCanonVal, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange] at hAcc
          exact hStNe2 hAcc

private def store8Instrs (statusImm effImm replyImm : BitVec 12) (replySrc : Reg) : List Instr :=
  [ .SD .x16 .x5 0#12, .SD .x16 .x6 8#12, .SD .x16 .x7 16#12, .SD .x16 .x8 24#12,
    .SD .x16 .x18 32#12, .SD .x16 .x19 40#12, .SD .x16 .x20 48#12, .SD .x16 .x21 56#12,
    .ADDI .x10 .x0 statusImm, .ADDI .x11 replySrc replyImm, .ADDI .x12 .x0 effImm, .JALR .x0 .x1 0#12 ]

private def bidCmovInstrs (k : BitVec 12) (rSlot : Reg) : List Instr :=
  [ .XORI .x31 .x13 k, .SLTIU .x31 .x31 1#12, .SUB .x31 .x0 .x31,
    .XOR .x30 rSlot .x14, .AND .x30 .x30 .x31, .XOR rSlot rSlot .x30 ]

private def argmaxStepInstrs (k : BitVec 12) (rBid : Reg) : List Instr :=
  [ .SLTU .x31 .x7 rBid, .SUB .x31 .x0 .x31, .XOR .x30 .x7 rBid, .AND .x30 .x30 .x31,
    .XOR .x7 .x7 .x30, .ADDI .x29 .x0 k, .XOR .x30 .x6 .x29, .AND .x30 .x30 .x31, .XOR .x6 .x6 .x30 ]

private def candidateInstrs : List Instr :=
  -- load8 (0..7) + dispatch (8..13) + reveal_winner (14..29)
  [ .LD .x5 .x10 0#12, .LD .x6 .x10 8#12, .LD .x7 .x10 16#12, .LD .x8 .x10 24#12,
    .LD .x18 .x10 32#12, .LD .x19 .x10 40#12, .LD .x20 .x10 48#12, .LD .x21 .x10 56#12,
    .BEQ .x12 .x0 88#13, .ADDI .x28 .x0 1#12, .BEQ .x12 .x28 144#13,
    .ADDI .x28 .x0 2#12, .BEQ .x12 .x28 316#13, .ADDI .x28 .x0 2#12,
    .BNE .x5 .x28 496#13, .SD .x17 .x0 0#12, .SD .x17 .x6 8#12, .SD .x17 .x7 16#12 ] ++
  store8Instrs 0#12 1#12 0#12 .x6 ++
  -- open (30..45)
  [ .BNE .x5 .x0 432#13, .ADDI .x5 .x0 1#12, .SD .x17 .x0 0#12, .SD .x17 .x5 8#12 ] ++
  store8Instrs 0#12 1#12 0#12 .x5 ++
  -- submit_bid (46..90)
  [ .ADDI .x28 .x0 1#12, .BNE .x5 .x28 364#13, .LUI .x29 0x000F4#20, .ADDI .x29 .x29 0x240#12,
    .BGEU .x8 .x29 352#13, .ADDI .x8 .x8 1#12 ] ++
  bidCmovInstrs 0#12 .x18 ++ bidCmovInstrs 1#12 .x19 ++
  bidCmovInstrs 2#12 .x20 ++ bidCmovInstrs 3#12 .x21 ++
  [ .SD .x17 .x0 0#12, .SD .x17 .x13 8#12, .SD .x17 .x8 16#12 ] ++
  store8Instrs 0#12 1#12 0#12 .x8 ++
  -- close (91..137)
  [ .ADDI .x28 .x0 1#12, .BNE .x5 .x28 184#13, .ADDI .x5 .x0 2#12, .ADDI .x6 .x0 0#12, .ADDI .x7 .x18 0#12 ] ++
  argmaxStepInstrs 1#12 .x19 ++ argmaxStepInstrs 2#12 .x20 ++ argmaxStepInstrs 3#12 .x21 ++
  [ .SD .x17 .x0 0#12, .SD .x17 .x6 8#12, .SD .x17 .x7 16#12 ] ++
  store8Instrs 0#12 1#12 0#12 .x6 ++
  -- reject (138..149)
  store8Instrs 1#12 0#12 1#12 .x0

private def instrValidBool : Instr → Bool
  | .BEQ _ _ imm | .BNE _ _ imm | .BLT _ _ imm | .BGE _ _ imm | .BLTU _ _ imm | .BGEU _ _ imm =>
    imm.toNat % 2 == 0
  | .JAL _ imm => imm.toNat % 2 == 0
  | _ => true

private theorem instrValidBool_sound (i : Instr) (h : instrValidBool i = true) :
    i.validEncoding := by
  cases i <;> simp [instrValidBool, Instr.validEncoding] at h ⊢ <;> exact h

private theorem candidateWords_eq_map : candidateWords = candidateInstrs.map encode := rfl

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 8 8 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl <;> decide
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    simp [canonicalDeploy] at hkv
    subst hkv
    have hall : candidateInstrs.all instrValidBool = true := by decide
    intro w hw
    rw [candidateWords_eq_map] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hv := instrValidBool_sound i (List.all_eq_true.mp hall i hi)
    unfold isSeedWord
    rw [decode_encode i hv]

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 : CanonEnv :=
    [("status", .u64 0), ("winner_id", .u64 0), ("clearing_price", .u64 0), ("bid_count", .u64 0),
     ("bid0", .u64 0), ("bid1", .u64 0), ("bid2", .u64 0), ("bid3", .u64 0)]
  let s1 : CanonEnv :=
    [("status", .u64 1), ("winner_id", .u64 0), ("clearing_price", .u64 0), ("bid_count", .u64 0),
     ("bid0", .u64 0), ("bid1", .u64 0), ("bid2", .u64 0), ("bid3", .u64 0)]
  have hInit : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, ?_⟩
    intro sf hsf
    simp at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨.u64 0, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  let openH : CanonHandler :=
    match canonicalBehavior with
    | .transition t =>
      match t.handlers with
      | h0 :: _ => h0
      | _ => { name := "", params := [], okTy := .unit, errTy := .unit, dom := .boolLit false,
               accept := .boolLit false, changes := [], emits := [], ensure := .boolLit false }
    | _ => { name := "", params := [], okTy := .unit, errTy := .unit, dom := .boolLit false,
             accept := .boolLit false, changes := [], emits := [], ensure := .boolLit false }
  have hDom0 : (toTransitionContract canonicalBehavior).dom s0 ("open", []) :=
    ⟨openH, by simp [openH, canonicalBehavior], rfl, [], rfl, rfl⟩
  have hAcc0 : (toTransitionContract canonicalBehavior).accept s0 ("open", []) :=
    ⟨openH, by simp [openH, canonicalBehavior], rfl, [], rfl, rfl⟩
  have hStep01 : (toTransitionContract canonicalBehavior).step s0 ("open", []) s1
      (.ok (.u64 1)) [("auction_opened", [.u64 1])] := by
    refine ⟨openH, by simp [openH, canonicalBehavior], rfl, [], rfl, ?_, rfl, rfl, rfl, fun _ hc => by cases hc⟩
    intro sf hsf hnot
    simp [openH, canonicalBehavior] at hsf hnot
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnot
    all_goals rfl
  have hReach1 : Reachable (toTransitionContract canonicalBehavior) s1 :=
    ⟨s0, hInit, ReachableFrom.step (ReachableFrom.refl s0) hDom0 hStep01⟩
  refine ⟨⟨s0, hInit⟩, ⟨s0, ("open", []), s1, .u64 1, [("auction_opened", [.u64 1])], hReach0, hDom0, hAcc0, hStep01⟩, ?_⟩
  intro _
  -- At s1 (status = 1), calling `open()` again is a valid domain input that is rejected!
  have hDom1 : (toTransitionContract canonicalBehavior).dom s1 ("open", []) :=
    ⟨openH, by simp [openH, canonicalBehavior], rfl, [], rfl, rfl⟩
  have hNotAcc1 : ¬ (toTransitionContract canonicalBehavior).accept s1 ("open", []) := by
    rintro ⟨h', hh', hNm, pEnv, hpEnv, hAccE⟩
    simp at hh' hNm
    rcases hh' with rfl | rfl | rfl | rfl
    · have : pEnv = [] := by simp [bindParams] at hpEnv; exact hpEnv
      subst this; cases hAccE
    · simp at hNm
    · simp at hNm
    · simp at hNm
  refine ⟨s1, ("open", []), s1, .u64 1, [], hReach1, hDom1, hNotAcc1, ?_⟩
  refine ⟨openH, by simp [openH, canonicalBehavior], rfl, [], rfl, (fun _ _ _ => rfl), (fun h => by cases h), rfl, rfl⟩

end SecretAuctionRv64Proof

/-! ============================================================================
    Paired-Run `DeclassifyingNI` (RelationalContract + HyperProbReflect)
    & Mandatory Negative Refutations
    ============================================================================ -/

namespace SecretAuctionCorpus

/-- Structured 8-word concrete auction state (4 public durable fields + 4 secret bid slots). -/
structure AuctionState where
  status        : Word
  winnerId      : Word
  clearingPrice : Word
  bidCount      : Word
  bid0          : Word
  bid1          : Word
  bid2          : Word
  bid3          : Word
  deriving DecidableEq, BEq, Repr

/-- Structured auction command input (`submitBid` carries secret `secretBid`). -/
inductive AuctionCall where
  | openAuction
  | submitBid (bidder : Word) (secretBid : Word)
  | closeAuction
  | revealWinner
  deriving DecidableEq, BEq, Repr

def AuctionState.toWords (s : AuctionState) : List Word :=
  [s.status, s.winnerId, s.clearingPrice, s.bidCount, s.bid0, s.bid1, s.bid2, s.bid3]

def AuctionCall.hIdx : AuctionCall → Nat
  | .openAuction    => 0
  | .submitBid _ _  => 1
  | .closeAuction   => 2
  | .revealWinner   => 3

def AuctionCall.a0 : AuctionCall → Word
  | .submitBid bidder _ => bidder
  | _                   => 0#64

def AuctionCall.a1 : AuctionCall → Word
  | .submitBid _ bid => bid
  | _                => 0#64

/-- Public projection of auction state: strictly EXCLUDES `(bid0, bid1, bid2, bid3)`! -/
def pubStateOf (s : AuctionState) : Word × Word × Word × Word :=
  (s.status, s.winnerId, s.clearingPrice, s.bidCount)

/-- Public projection of auction call: strictly EXCLUDES `secretBid`! -/
def pubCallOf : AuctionCall → Nat × Word
  | .openAuction        => (0, 0#64)
  | .submitBid bidder _ => (1, bidder)
  | .closeAuction       => (2, 0#64)
  | .revealWinner       => (3, 0#64)

/-- Auction `PublicView` for `WrelaCore.Core.RelationalContract.DeclassifyingNI`. -/
def auctionPublicView :
    PublicView AuctionState AuctionCall Word Word (Word × Word × Word)
      (Word × Word × Word × Word) (Nat × Word) (Outcome Word Word) (Word × Word × Word) where
  pubState := pubStateOf
  pubIn    := pubCallOf
  pubOut   := id
  pubEff   := id

/-- Explicit declassifying `ReleasePolicy`:
    - `authorized` holds STRICTLY on `closeAuction` when `status == 1` and outcome is `.ok _`.
    - Releases ONLY `some (winner_id, clearing_price)` (NEVER losing bids!).
    - On `openAuction`, `submitBid`, `revealWinner`, or ANY rejection: releases `none`. -/
def auctionReleasePolicy : ReleasePolicy AuctionState AuctionCall Word Word (Word × Word) where
  name := "winner_and_price_on_close"
  authorized := fun s c out =>
    c = .closeAuction ∧ s.status = 1#64 ∧ out.isOk = true
  release := fun s c out =>
    if c == .closeAuction && s.status == 1#64 && out.isOk then
      some (computeWinner s.bid0 s.bid1 s.bid2 s.bid3)
    else
      none
  auth_requires_ok := fun _ _ _ h => h.2.2

/-- Exact transition contract over `(AuctionState, AuctionCall)` mirroring `secret_auction.wrela`. -/
def auctionContract : TransitionContract AuctionState AuctionCall Word Word (Word × Word × Word) where
  init := fun s => s = ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  inv  := fun s =>
    s.status.toNat ≤ 2 ∧ s.winnerId.toNat < 4 ∧ s.bidCount.toNat ≤ 1000000 ∧
    (s.status.toNat < 2 → s.winnerId = 0#64 ∧ s.clearingPrice = 0#64) ∧
    s.bid0.toNat ≤ 1000000000 ∧ s.bid1.toNat ≤ 1000000000 ∧
    s.bid2.toNat ≤ 1000000000 ∧ s.bid3.toNat ≤ 1000000000
  dom := fun _ c =>
    match c with
    | .submitBid bidder bid => bidder.toNat < 4 ∧ bid.toNat ≤ 1000000000
    | _ => True
  accept := fun s c =>
    match c with
    | .openAuction   => s.status = 0#64
    | .submitBid _ _ => s.status = 1#64 ∧ s.bidCount.toNat < 1000000
    | .closeAuction  => s.status = 1#64
    | .revealWinner  => s.status = 2#64
  step := fun s c s' out effs =>
    let exp := auctionExpected c.hIdx s.status s.winnerId s.clearingPrice s.bidCount
      s.bid0 s.bid1 s.bid2 s.bid3 c.a0 c.a1
    s'.toWords = exp.1 ∧
    out = (if exp.2.1 == 0#64 then .ok exp.2.2.1 else .reject exp.2.2.1) ∧
    effs = (match exp.2.2.2.2 with | some e => [e] | none => [])

/-- Concrete RV64IM observed runner executing `candidateWords` via `stepNWithObs` and returning
    `(postState, outcome, effects, obsTrace : List ObsEvent)`. -/
def rv64AuctionRun : ObservedRun AuctionState AuctionCall Word Word (Word × Word × Word) (List ObsEvent) :=
  fun s c =>
    let tr := auctionObsTrace c.hIdx s.status s.bidCount
    let s0 := initMachineStateAtFrame standardFrame candidateWords s.toWords
      (BitVec.ofNat 64 c.hIdx) c.a0 c.a1 0#64 (fun _ => 0#64) (fun _ => .es16)
    match stepNWithObs tr.length s0 with
    | none => none
    | some (s', obs) =>
      let w0 := readDword s'.mem (OUT_BASE + 0#64)
      let w1 := readDword s'.mem (OUT_BASE + 8#64)
      let w2 := readDword s'.mem (OUT_BASE + 16#64)
      let w3 := readDword s'.mem (OUT_BASE + 24#64)
      let w4 := readDword s'.mem (OUT_BASE + 32#64)
      let w5 := readDword s'.mem (OUT_BASE + 40#64)
      let w6 := readDword s'.mem (OUT_BASE + 48#64)
      let w7 := readDword s'.mem (OUT_BASE + 56#64)
      let sPost : AuctionState := ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
      let out : Outcome Word Word :=
        if s'.getReg .x10 == 0#64 then .ok (s'.getReg .x11) else .reject (s'.getReg .x11)
      let effs : List (Word × Word × Word) :=
        if s'.getReg .x12 == 0#64 then []
        else
          let e2 := if c.hIdx == 0 then 0#64 else readDword s'.mem (EFFECT_BASE + 16#64)
          [(readDword s'.mem EFFECT_BASE, readDword s'.mem (EFFECT_BASE + 8#64), e2)]
      some (sPost, out, effs, obs)

/-- Exact characterization of `rv64AuctionRun s c` directly from `secretAuction_rv64_exec_obs`. -/
theorem rv64AuctionRun_exact (s : AuctionState) (c : AuctionCall) :
    let exp := auctionExpected c.hIdx s.status s.winnerId s.clearingPrice s.bidCount
      s.bid0 s.bid1 s.bid2 s.bid3 c.a0 c.a1
    let tr := auctionObsTrace c.hIdx s.status s.bidCount
    ∃ sPost,
      sPost.toWords = exp.1 ∧
      rv64AuctionRun s c = some
        (sPost,
         (if exp.2.1 == 0#64 then .ok exp.2.2.1 else .reject exp.2.2.1),
         (match exp.2.2.2.2 with | some e => [e] | none => []),
         tr) := by
  rcases s with ⟨wSt, wWin, wPr, wCnt, wb0, wb1, wb2, wb3⟩
  intro exp tr
  have hh4 : c.hIdx < 4 := by cases c <;> simp [AuctionCall.hIdx]
  obtain ⟨s', hObs, _, _, hx10, hx11, hx12, hOut, hEff⟩ :=
    secretAuction_rv64_exec_obs wSt wWin wPr wCnt wb0 wb1 wb2 wb3
      c.hIdx hh4 c.a0 c.a1 0#64 (fun _ => 0#64) (fun _ => .es16)
  unfold rv64AuctionRun
  dsimp only [AuctionState.toWords]
  rw [hObs]
  dsimp only
  let sPost : AuctionState :=
    ⟨readDword s'.mem (OUT_BASE + 0#64), readDword s'.mem (OUT_BASE + 8#64),
     readDword s'.mem (OUT_BASE + 16#64), readDword s'.mem (OUT_BASE + 24#64),
     readDword s'.mem (OUT_BASE + 32#64), readDword s'.mem (OUT_BASE + 40#64),
     readDword s'.mem (OUT_BASE + 48#64), readDword s'.mem (OUT_BASE + 56#64)⟩
  refine ⟨sPost, ?_, ?_⟩
  · simpa [sPost, AuctionState.toWords, readOutWordsAt, List.range, List.range.loop, standardFrame] using hOut
  · rw [hx10, hx11, hx12]
    congr 1; congr 1; congr 1; congr 1
    dsimp only [exp] at hEff ⊢
    cases c with
    | openAuction =>
      by_cases h0 : wSt = 0#64
      · subst h0
        have ⟨e0, e1, _⟩ := hEff 0#64 1#64 0#64 rfl
        simp [auctionExpected, AuctionCall.hIdx, e0, e1]
      · simp [auctionExpected, AuctionCall.hIdx, beq_false_of_ne h0]
    | submitBid bidder bid =>
      by_cases hok : wSt = 1#64 ∧ BitVec.ult wCnt 1000000#64 = true
      · rcases hok with ⟨h1, hc⟩
        subst h1
        have ⟨e0, e1, e2⟩ := hEff 0#64 bidder (wCnt + 1#64) (by simp [auctionExpected, hc, AuctionCall.hIdx, AuctionCall.a0, AuctionCall.a1])
        have e2' := e2 (by simp [AuctionCall.hIdx])
        simp [auctionExpected, AuctionCall.hIdx, AuctionCall.a0, AuctionCall.a1, hc, e0, e1, e2']
      · have hf : (wSt == 1#64 && BitVec.ult wCnt 1000000#64) = false := by
          by_cases h1 : wSt = 1#64
          · subst h1
            cases hc : BitVec.ult wCnt 1000000#64
            · rfl
            · exact absurd ⟨rfl, hc⟩ hok
          · simp [beq_false_of_ne h1]
        simp [auctionExpected, AuctionCall.hIdx, hf]
    | closeAuction =>
      by_cases h1 : wSt = 1#64
      · subst h1
        let wp := computeWinner wb0 wb1 wb2 wb3
        have ⟨e0, e1, e2⟩ := hEff 0#64 wp.1 wp.2 rfl
        have e2' := e2 (by decide)
        simp [auctionExpected, AuctionCall.hIdx, e0, e1, e2', wp]
      · simp [auctionExpected, AuctionCall.hIdx, beq_false_of_ne h1]
    | revealWinner =>
      by_cases h2 : wSt = 2#64
      · subst h2
        have ⟨e0, e1, e2⟩ := hEff 0#64 wWin wPr rfl
        have e2' := e2 (by decide)
        simp [auctionExpected, AuctionCall.hIdx, e0, e1, e2']
      · simp [auctionExpected, AuctionCall.hIdx, beq_false_of_ne h2]

theorem secretAuction_declassifyingNI :
    WrelaCore.Core.RelationalContract.DeclassifyingNI
      auctionContract rv64AuctionRun auctionPublicView auctionReleasePolicy := by
  intro s1 s2 i1 i2 _ _ _ _ hPubS hPubI
  rcases s1 with ⟨wSt, wWin, wPr, wCnt, b10, b11, b12, b13⟩
  rcases s2 with ⟨wSt2, wWin2, wPr2, wCnt2, b20, b21, b22, b23⟩
  have hPubEq : wSt = wSt2 ∧ wWin = wWin2 ∧ wPr = wPr2 ∧ wCnt = wCnt2 := by
    unfold auctionPublicView pubStateOf at hPubS
    simp only [Prod.mk.injEq] at hPubS
    exact ⟨hPubS.1, hPubS.2.1, hPubS.2.2.1, hPubS.2.2.2⟩
  rcases hPubEq with ⟨rfl, rfl, rfl, rfl⟩
  let s1 : AuctionState := ⟨wSt, wWin, wPr, wCnt, b10, b11, b12, b13⟩
  let s2 : AuctionState := ⟨wSt, wWin, wPr, wCnt, b20, b21, b22, b23⟩
  obtain ⟨sp1, hsp1, hrun1⟩ := rv64AuctionRun_exact s1 i1
  obtain ⟨sp2, hsp2, hrun2⟩ := rv64AuctionRun_exact s2 i2
  refine ⟨by rw [hrun1, hrun2]; rfl, ?_⟩
  intro s1' o1 eff1 obs1 s2' o2 eff2 obs2 hr1 hr2
  rw [hrun1] at hr1; rw [hrun2] at hr2
  injection hr1 with hp1; injection hr2 with hp2
  rcases Prod.mk.inj hp1 with ⟨rfl, hp1'⟩
  rcases Prod.mk.inj hp1' with ⟨rfl, hp1''⟩
  rcases Prod.mk.inj hp1'' with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hp2 with ⟨rfl, hp2'⟩
  rcases Prod.mk.inj hp2' with ⟨rfl, hp2''⟩
  rcases Prod.mk.inj hp2'' with ⟨rfl, rfl⟩
  cases i1 <;> cases i2 <;> simp [auctionPublicView, pubCallOf] at hPubI
  case openAuction.openAuction =>
    by_cases h0 : wSt = 0#64
    · subst h0
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, beq_self_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx],
              by simp [auctionReleasePolicy],
              fun _ => ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx],
                        by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx], rfl⟩⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]
    · have hne : (wSt == 0#64) = false := beq_false_of_ne h0
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, hne, Bool.false_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx, hne],
              by simp [auctionReleasePolicy],
              fun _ => ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hne],
                        by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hne], rfl⟩⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]
  case submitBid.submitBid b1 _ b2 _ =>
    subst hPubI
    by_cases hok : (wSt == 1#64 && BitVec.ult wCnt 1000000#64) = true
    · simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionCall.a0, AuctionState.toWords, hok, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx, hok],
              by simp [auctionReleasePolicy],
              fun _ => ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hok],
                        by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, AuctionCall.a0, hok], rfl⟩⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]
    · have hf : (wSt == 1#64 && BitVec.ult wCnt 1000000#64) = false := Bool.eq_false_iff.mpr hok
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, hf, Bool.false_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx, hf],
              by simp [auctionReleasePolicy],
              fun _ => ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hf],
                        by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hf], rfl⟩⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]
  case closeAuction.closeAuction =>
    by_cases h1 : wSt = 1#64
    · subst h1
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx],
              by simp [s1, s2, auctionReleasePolicy, auctionExpected, AuctionCall.hIdx], ?_⟩
      intro hEffRel
      rcases hEffRel with ⟨r, hr1, hr2⟩
      have ha1 : auctionReleasePolicy.authorized s1 .closeAuction (.ok (computeWinner b10 b11 b12 b13).1) :=
        ⟨rfl, rfl, rfl⟩
      have ha2 : auctionReleasePolicy.authorized s2 .closeAuction (.ok (computeWinner b20 b21 b22 b23).1) :=
        ⟨rfl, rfl, rfl⟩
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, beq_self_eq_true, ↓reduceIte] at hr1 hr2
      have hRel1 : r = some (computeWinner b10 b11 b12 b13) := by
        rcases hr1 with ⟨_, h⟩ | ⟨hna, _⟩
        · exact h
        · exact absurd ha1 hna
      have hRel2 : r = some (computeWinner b20 b21 b22 b23) := by
        rcases hr2 with ⟨_, h⟩ | ⟨hna, _⟩
        · exact h
        · exact absurd ha2 hna
      have hWpEq : computeWinner b10 b11 b12 b13 = computeWinner b20 b21 b22 b23 := by
        rw [hRel1] at hRel2; exact Option.some.inj hRel2
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, beq_self_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨?_, ?_, ?_, rfl⟩
      · dsimp only [auctionPublicView, pubStateOf]
        rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
            hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1, hWpEq]
      · simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hWpEq]
      · simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hWpEq]
    · have hne : (wSt == 1#64) = false := beq_false_of_ne h1
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx, hne],
              by simp [s1, s2, auctionReleasePolicy, h1], fun _ => ?_⟩
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, hne, Bool.false_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hne],
              by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hne], rfl⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]
  case revealWinner.revealWinner =>
    by_cases h2 : wSt = 2#64
    · subst h2
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, beq_self_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx],
              by simp [auctionReleasePolicy],
              fun _ => ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx],
                        by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx], rfl⟩⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]
    · have hne : (wSt == 2#64) = false := beq_false_of_ne h2
      simp only [s1, s2, auctionExpected, AuctionCall.hIdx, AuctionState.toWords, hne, Bool.false_eq_true, ↓reduceIte,
                 List.cons.injEq] at hsp1 hsp2
      refine ⟨by simp [s1, s2, auctionExpected, AuctionCall.hIdx, hne],
              by simp [auctionReleasePolicy],
              fun _ => ⟨?_, by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hne],
                        by simp [s1, s2, auctionPublicView, auctionExpected, AuctionCall.hIdx, hne], rfl⟩⟩
      dsimp only [auctionPublicView, pubStateOf]
      rw [hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1,
          hsp2.1, hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1]

/-- Corollary: Before `close` (`submitBid`), two runs with completely different secret bids
    `(b0..b3, secretBid)` produce bit-for-bit identical public state, public replies, public
    effects, AND identical RV64IM `ObsEvent` traces! -/
theorem secretAuction_before_close_zero_leak
    (s1 s2 : AuctionState) (bidder secBid1 secBid2 : Word)
    (hi1 : auctionContract.inv s1) (hi2 : auctionContract.inv s2)
    (hb : bidder.toNat < 4) (h1 : secBid1.toNat ≤ 1000000000) (h2 : secBid2.toNat ≤ 1000000000)
    (hPub : pubStateOf s1 = pubStateOf s2)
    {s1' s2' : AuctionState} {o1 o2 : Outcome Word Word} {e1 e2 : List (Word × Word × Word)}
    {obs1 obs2 : List ObsEvent}
    (hr1 : rv64AuctionRun s1 (.submitBid bidder secBid1) = some (s1', o1, e1, obs1))
    (hr2 : rv64AuctionRun s2 (.submitBid bidder secBid2) = some (s2', o2, e2, obs2)) :
    pubStateOf s1' = pubStateOf s2' ∧ o1 = o2 ∧ e1 = e2 ∧ obs1 = obs2 := by
  have hPair := (secretAuction_declassifyingNI s1 s2 (.submitBid bidder secBid1) (.submitBid bidder secBid2)
    hi1 hi2 ⟨hb, h1⟩ ⟨hb, h2⟩ hPub rfl).2 s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  have hUnauth : auctionReleasePolicy.EffectiveEq s1 (.submitBid bidder secBid1) o1
      s2 (.submitBid bidder secBid2) o2 :=
    ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy
      (fun h => by cases h.1) (fun h => by cases h.1)
  have ⟨hs, ho, he, hobs⟩ := hPair.2.2 hUnauth
  exact ⟨hs, ho, by simpa [auctionPublicView] using he, hobs⟩

/-- Corollary: After `close`, losing bids NEVER leak! Two auctions with identical winning
    `(winner_id, clearing_price)` and different losing bids yield identical public state,
    public replies, public effects, and identical RV64IM `ObsEvent` traces. -/
theorem secretAuction_after_close_losing_bids_hidden
    (s1 s2 : AuctionState)
    (hi1 : auctionContract.inv s1) (hi2 : auctionContract.inv s2)
    (hPub : pubStateOf s1 = pubStateOf s2)
    (hSameWinner : computeWinner s1.bid0 s1.bid1 s1.bid2 s1.bid3 =
                   computeWinner s2.bid0 s2.bid1 s2.bid2 s2.bid3)
    {s1' s2' : AuctionState} {o1 o2 : Outcome Word Word} {e1 e2 : List (Word × Word × Word)}
    {obs1 obs2 : List ObsEvent}
    (hr1 : rv64AuctionRun s1 .closeAuction = some (s1', o1, e1, obs1))
    (hr2 : rv64AuctionRun s2 .closeAuction = some (s2', o2, e2, obs2)) :
    pubStateOf s1' = pubStateOf s2' ∧ o1 = o2 ∧ e1 = e2 ∧ obs1 = obs2 := by
  have hPair := (secretAuction_declassifyingNI s1 s2 .closeAuction .closeAuction
    hi1 hi2 trivial trivial hPub rfl).2 s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  have hRel : auctionReleasePolicy.EffectiveEq s1 .closeAuction o1 s2 .closeAuction o2 := by
    by_cases hAuth1 : auctionReleasePolicy.authorized s1 .closeAuction o1
    · have hAuth2 : auctionReleasePolicy.authorized s2 .closeAuction o2 := hPair.2.1.mp hAuth1
      apply ReleasePolicy.effectiveEq_of_auth auctionReleasePolicy hAuth1 hAuth2
      have h1 : s1.status = 1#64 := hAuth1.2.1
      have h2 : s2.status = 1#64 := hAuth2.2.1
      have ho1 : o1.isOk = true := hAuth1.2.2
      have ho2 : o2.isOk = true := hAuth2.2.2
      simp [auctionReleasePolicy, h1, h2, ho1, ho2, hSameWinner]
    · have hAuth2 : ¬ auctionReleasePolicy.authorized s2 .closeAuction o2 := fun h => hAuth1 (hPair.2.1.mpr h)
      exact ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy hAuth1 hAuth2
  have ⟨hs, ho, he, hobs⟩ := hPair.2.2 hRel
  exact ⟨hs, ho, by simpa [auctionPublicView] using he, hobs⟩

/-! ### Mandatory Negative Refutation #1: Disclosure Before `close` Rejected -/

/-- Buggy auction runner that prematurely leaks the current highest secret bid in the
    public reply of `submitBid` while the auction is still open (`status = 1`)! -/
def leakyBeforeCloseRun :
    ObservedRun AuctionState AuctionCall Word Word (Word × Word × Word) (List ObsEvent) :=
  fun s c =>
    match rv64AuctionRun s c with
    | none => none
    | some (s', out, effs, obs) =>
      match c with
      | .submitBid _ _ =>
        -- BUG: returns current highest secret bid instead of public bid_count!
        let leakedMax := (computeWinner s'.bid0 s'.bid1 s'.bid2 s'.bid3).2
        some (s', .ok leakedMax, effs, obs)
      | _ => some (s', out, effs, obs)

/-- Formal refutation: premature disclosure of secret bids before `close` strictly violates
    `WrelaCore.Core.RelationalContract.DeclassifyingNI`! -/
theorem neg_disclosure_before_close_rejected :
    ¬ WrelaCore.Core.RelationalContract.DeclassifyingNI
      auctionContract leakyBeforeCloseRun auctionPublicView auctionReleasePolicy := by
  intro hNI
  let sOpen : AuctionState := ⟨1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hInv : auctionContract.inv sOpen := by
    refine ⟨by decide, by decide, by decide, fun _ => ⟨rfl, rfl⟩,
            by decide, by decide, by decide, by decide⟩
  obtain ⟨sp1, hsp1, hr1⟩ := rv64AuctionRun_exact sOpen (.submitBid 0#64 100#64)
  obtain ⟨sp2, hsp2, hr2⟩ := rv64AuctionRun_exact sOpen (.submitBid 0#64 500#64)
  have hL1 : leakyBeforeCloseRun sOpen (.submitBid 0#64 100#64) =
      some (sp1, .ok (computeWinner sp1.bid0 sp1.bid1 sp1.bid2 sp1.bid3).2,
            [(0#64, 0#64, 1#64)], auctionObsTrace 1 1#64 0#64) := by
    unfold leakyBeforeCloseRun; rw [hr1]; rfl
  have hL2 : leakyBeforeCloseRun sOpen (.submitBid 0#64 500#64) =
      some (sp2, .ok (computeWinner sp2.bid0 sp2.bid1 sp2.bid2 sp2.bid3).2,
            [(0#64, 0#64, 1#64)], auctionObsTrace 1 1#64 0#64) := by
    unfold leakyBeforeCloseRun; rw [hr2]; rfl
  have hPair := (hNI sOpen sOpen (.submitBid 0#64 100#64) (.submitBid 0#64 500#64)
    hInv hInv ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl rfl).2
    sp1 (.ok (computeWinner sp1.bid0 sp1.bid1 sp1.bid2 sp1.bid3).2) [(0#64, 0#64, 1#64)] (auctionObsTrace 1 1#64 0#64)
    sp2 (.ok (computeWinner sp2.bid0 sp2.bid1 sp2.bid2 sp2.bid3).2) [(0#64, 0#64, 1#64)] (auctionObsTrace 1 1#64 0#64)
    hL1 hL2
  have hUnauth : auctionReleasePolicy.EffectiveEq sOpen (.submitBid 0#64 100#64)
      (.ok (computeWinner sp1.bid0 sp1.bid1 sp1.bid2 sp1.bid3).2)
      sOpen (.submitBid 0#64 500#64)
      (.ok (computeWinner sp2.bid0 sp2.bid1 sp2.bid2 sp2.bid3).2) :=
    ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy
      (fun h => by cases h.1) (fun h => by cases h.1)
  have hOutEq := (hPair.2.2 hUnauth).2.1
  simp only [auctionPublicView, id, Outcome.ok.injEq] at hOutEq
  have hOkB : (1#64 == 1#64 && BitVec.ult 0#64 1000000#64) = true := by decide
  simp only [auctionExpected, AuctionCall.hIdx, AuctionCall.a0, AuctionCall.a1, AuctionState.toWords,
             sOpen, hOkB, ↓reduceIte, List.cons.injEq] at hsp1 hsp2
  have h1 : (computeWinner sp1.bid0 sp1.bid1 sp1.bid2 sp1.bid3).2 = 100#64 := by
    rw [hsp1.2.2.2.2.1, hsp1.2.2.2.2.2.1, hsp1.2.2.2.2.2.2.1, hsp1.2.2.2.2.2.2.2.1]; decide
  have h2 : (computeWinner sp2.bid0 sp2.bid1 sp2.bid2 sp2.bid3).2 = 500#64 := by
    rw [hsp2.2.2.2.2.1, hsp2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2.2.1]; decide
  rw [h1, h2] at hOutEq
  exact absurd hOutEq (by decide)

/-! ### Mandatory Negative Refutation #2: Secret-Dependent RV64 Branch Observation Rejected -/

/-- Buggy 4-instruction RV64IM binary that branches (`BLTU`) directly on `secret_bid` (`x14`):
    - `ADDI x5, x0, 100`
    - `BLTU x14, x5, 8`   (branches over inst 2 iff `secret_bid < 100`!)
    - `ADDI x6, x0, 1`    (executed ONLY when `secret_bid >= 100`!)
    - `JALR x0, x1, 0`    (ret; public output `x10` is identical on both paths!)
    Even though the public output is IDENTICAL, the RV64IM observation trace (`ObsEvent`)
    DIVERGES on `secret_bid = 50` vs `secret_bid = 200`! -/
def leakySecretBranchWords : List InstWord :=
  [ encode (.ADDI .x5 .x0 100#12)
  , encode (.BLTU .x14 .x5 8#13)
  , encode (.ADDI .x6 .x0 1#12)
  , encode (.JALR .x0 .x1 0#12) ]

def initLeakyState (secBid : Word) : MachineState :=
  initMachineStateAtFrame standardFrame leakySecretBranchWords [] 1#64 0#64 secBid 0#64
    (fun _ => 0#64) (fun _ => .es16)

private theorem leaky_fetch (k : Nat) (i : Instr)
    (hk : leakySecretBranchWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE leakySecretBranchWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE leakySecretBranchWords k hb, hk]

private theorem leaky_run_50 :
    ∃ s50 tr50, stepNWithObs 3 (initLeakyState 50#64) = some (s50, tr50) ∧ s50.pc = HALT_ADDR := by
  let s0 := initLeakyState 50#64
  have hc0 : s0.code = loadWords CODE_BASE leakySecretBranchWords := rfl
  have hp0 : s0.pc = CODE_BASE := rfl
  have f0 : s0.code s0.pc = some (encode (.ADDI .x5 .x0 100#12)) := by
    rw [hc0, hp0]; simpa using leaky_fetch 0 (.ADDI .x5 .x0 100#12) rfl (by decide)
  have hs1 := obs_alu_step f0 trivial rfl rfl (step_ADDI s0 .x5 .x0 100#12 f0)
  let s1 := ((s0.setReg .x5 (0#64 + BitVec.signExtend 64 100#12)).setPC (CODE_BASE + 4#64)).addCost { alu := 1 }
  have hs1' : stepWithObs s0 = some (s1, { pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }) := by
    simpa [s1, hp0] using hs1
  have f1 : s1.code s1.pc = some (encode (.BLTU .x14 .x5 8#13)) := by
    simpa [s1, hc0] using leaky_fetch 1 (.BLTU .x14 .x5 8#13) rfl (by decide)
  have hs2 := obs_br_step f1 rfl rfl rfl (step_BLTU s1 .x14 .x5 8#13 f1 rfl (fun _ => by decide))
  have hx14 : s1.getReg .x14 = 50#64 := rfl
  have hx5 : s1.getReg .x5 = 100#64 := by decide
  let s2 := (s1.setPC (CODE_BASE + 12#64)).addCost { branch := 1 }
  have hs2' : stepWithObs s1 = some (s2, { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }) := by
    rw [hx14, hx5] at hs2
    simpa [s2, show s1.pc = CODE_BASE + 4#64 from rfl,
           show BitVec.ult 50#64 100#64 = true by decide,
           show (CODE_BASE + 4#64) + 8#64 = CODE_BASE + 12#64 by decide] using hs2
  have f2 : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s2, s1, hc0] using leaky_fetch 3 (.JALR .x0 .x1 0#12) rfl (by decide)
  have hs3 := obs_br_step f2 trivial rfl rfl (step_JALR s2 .x0 .x1 0#12 f2 (by decide))
  let s3 := ((s2.setReg .x0 (s2.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }
  have hs3' : stepWithObs s2 = some (s3, { pc := CODE_BASE + 12#64, memAddr := none, cost := { branch := 1 } }) := by
    simpa [s3, show s2.pc = CODE_BASE + 12#64 from rfl,
           show s2.getReg .x1 = HALT_ADDR from rfl,
           show HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hs3
  exact ⟨s3, _, stepNWithObs_cons hs1' (stepNWithObs_cons hs2' (stepNWithObs_cons hs3' rfl)), rfl⟩

private theorem leaky_run_200 :
    ∃ s200 tr200, stepNWithObs 4 (initLeakyState 200#64) = some (s200, tr200) ∧ s200.pc = HALT_ADDR := by
  let s0 := initLeakyState 200#64
  have hc0 : s0.code = loadWords CODE_BASE leakySecretBranchWords := rfl
  have hp0 : s0.pc = CODE_BASE := rfl
  have f0 : s0.code s0.pc = some (encode (.ADDI .x5 .x0 100#12)) := by
    rw [hc0, hp0]; simpa using leaky_fetch 0 (.ADDI .x5 .x0 100#12) rfl (by decide)
  have hs1 := obs_alu_step f0 trivial rfl rfl (step_ADDI s0 .x5 .x0 100#12 f0)
  let s1 := ((s0.setReg .x5 (0#64 + BitVec.signExtend 64 100#12)).setPC (CODE_BASE + 4#64)).addCost { alu := 1 }
  have hs1' : stepWithObs s0 = some (s1, { pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }) := by
    simpa [s1, hp0] using hs1
  have f1 : s1.code s1.pc = some (encode (.BLTU .x14 .x5 8#13)) := by
    simpa [s1, hc0] using leaky_fetch 1 (.BLTU .x14 .x5 8#13) rfl (by decide)
  have hs2 := obs_br_step f1 rfl rfl rfl (step_BLTU s1 .x14 .x5 8#13 f1 rfl (fun _ => by decide))
  have hx14 : s1.getReg .x14 = 200#64 := rfl
  have hx5 : s1.getReg .x5 = 100#64 := by decide
  let s2 := (s1.setPC (CODE_BASE + 8#64)).addCost { branch := 1 }
  have hs2' : stepWithObs s1 = some (s2, { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }) := by
    rw [hx14, hx5] at hs2
    simpa [s2, show s1.pc = CODE_BASE + 4#64 from rfl,
           show BitVec.ult 200#64 100#64 = false by decide,
           show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hs2
  have f2 : s2.code s2.pc = some (encode (.ADDI .x6 .x0 1#12)) := by
    simpa [s2, s1, hc0] using leaky_fetch 2 (.ADDI .x6 .x0 1#12) rfl (by decide)
  have hs3 := obs_alu_step f2 trivial rfl rfl (step_ADDI s2 .x6 .x0 1#12 f2)
  let s3 := ((s2.setReg .x6 (0#64 + BitVec.signExtend 64 1#12)).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }
  have hs3' : stepWithObs s2 = some (s3, { pc := CODE_BASE + 8#64, memAddr := none, cost := { alu := 1 } }) := by
    simpa [s3, show s2.pc = CODE_BASE + 8#64 from rfl,
           show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hs3
  have f3 : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s3, s2, s1, hc0] using leaky_fetch 3 (.JALR .x0 .x1 0#12) rfl (by decide)
  have hs4 := obs_br_step f3 trivial rfl rfl (step_JALR s3 .x0 .x1 0#12 f3 (by decide))
  let s4 := ((s3.setReg .x0 (s3.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }
  have hs4' : stepWithObs s3 = some (s4, { pc := CODE_BASE + 12#64, memAddr := none, cost := { branch := 1 } }) := by
    simpa [s4, show s3.pc = CODE_BASE + 12#64 from rfl,
           show s3.getReg .x1 = HALT_ADDR from rfl,
           show HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hs4
  exact ⟨s4, _, stepNWithObs_cons hs1' (stepNWithObs_cons hs2' (stepNWithObs_cons hs3' (stepNWithObs_cons hs4' rfl))), rfl⟩

/-- Formal refutation: the secret-branching RV64IM binary strictly FAILS paired-run RV64
    observation equivalence (`WrelaCore.Core.HyperProbReflect.ConstantTimeNI`) on identical
    public inputs with `secret_bid = 50` vs `secret_bid = 200`! -/
theorem neg_secret_dependent_observation_rejected :
    ¬ ConstantTimeNI (fun (_ _ : Word) => True)
      (Rv64RunOutcome initLeakyState HALT_ADDR (fun _ => ())) := by
  intro hCT
  obtain ⟨s50, tr50, h50, hpc50⟩ := leaky_run_50
  obtain ⟨s200, tr200, h200, hpc200⟩ := leaky_run_200
  have hRun50 : Rv64RunOutcome initLeakyState HALT_ADDR (fun _ => ()) 50#64
      { pubOut := (), trace := tr50, cost := s50.cost } :=
    ⟨3, s50, h50, hpc50, rfl, rfl⟩
  have hRun200 : Rv64RunOutcome initLeakyState HALT_ADDR (fun _ => ()) 200#64
      { pubOut := (), trace := tr200, cost := s200.cost } :=
    ⟨4, s200, h200, hpc200, rfl, rfl⟩
  have hEq := (hCT.2 50#64 200#64 _ _ trivial hRun50 hRun200).2.1
  have hLenEq : tr50.length = tr200.length := congrArg List.length hEq
  have hLen50 : tr50.length = 3 := stepNWithObs_length h50
  have hLen200 : tr200.length = 4 := stepNWithObs_length h200
  omega

end SecretAuctionCorpus
