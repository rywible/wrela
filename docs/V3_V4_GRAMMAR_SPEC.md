# Wrela Frozen Surface Grammar, Typing, Lowering, and Wire-Tag Specification (v3 + v4 + v5)

This document is the authoritative, frozen specification extending Wrela v2's [wrela/GRAMMAR.md](../wrela/GRAMMAR.md) to cover all **v3**, **v4**, and **v5** surface syntax, static typing, Core IR lowering, canonical `U64` wire tags (`encode_behavior_wire` vs. `encode_deploy_wire`), Zoomable Controlled-English audit badges, and strict `BehaviorId` / `DeployId` separation defined in [docs/V3_PLUS_ROADMAP.md](V3_PLUS_ROADMAP.md).

**Backward compatibility invariant:** Every valid v2 `.wrela` file remains a valid v3/v4/v5 `.wrela` file with identical semantics, identical v2 wire tags (`0..2`), and conservative receipt lifting (`TotalCorrect_v2 -> TotalCorrect_v3`).

---

## 1. Design Principles

1. **Eight orthogonal Core primitives:** All surface constructs desugar cleanly into the 8 irreducible Core primitives in `lean/core/WrelaCore/Semantics.lean` and `lean/core/WrelaCore/Core/`. No category-theory or PL-theory jargon appears in `.wrela` syntax or `wrela check-spec` audit output.
2. **Zero IEEE-754 floats, forever:** Floating-point literals (e.g., `3.14`), `NaN`, `-0.0`, and rounding-mode pragmas are lexically rejected. Exact math uses `U8`, `U64`, `I64`, `Fixed<scale>`, `Rat`, and error-bounded `Real +- eps`.
3. **Strict `BehaviorId` vs. `DeployId` separation:** Wire encoding is split structurally into `encode_behavior_wire` (hashed for `BehaviorId` and quoted inside `Spec<L>`, containing **strictly zero** numeric `budget`, `within B steps`, `expected_steps`, or `deploy` fields) and `encode_deploy_wire` (hashed only into `DeployId`). Every `deploy` clause (`budget`, `within B steps`, `expected_steps`, `queries`, `len(delta)`, `erased_bits`, `within T unit`, `jitter`, `optimize`, `critic`, `topology`, `telemetry`, `target(...)`) affects **ONLY `DeployId`**, **NEVER `BehaviorId`**.
4. **Zoomable Controlled-English auditability:** `vocab` libraries allow large specs to read as concise top-level design contracts while expanding deterministically into the 8 Core primitives. Every guarantee in `wrela check-spec` carries an explicit evidence badge: **`[PROVED]`**, **`[ASSUMED]`**, or **`[CRITIC]`**.

---

## 2. Lexical Grammar

- **Encoding & ASCII rule:** UTF-8 files; all tokens outside `#` / `//` line comments MUST be printable 7-bit ASCII (including string literals). Non-ASCII bytes outside comments are rejected at lexing.
- **Comments & whitespace:** Line comments start with `#` or `//` and extend to `\n`. Comments, whitespace, and `label "..."` prose never affect `BehaviorId` or `DeployId`.
- **Identifiers:** `IDENT ::= [A-Za-z_][A-Za-z0-9_]*`.
- **Integer literals:** Unsigned decimal (`[0-9]+`) or hexadecimal (`0x[0-9A-Fa-f]+`). Negative signed values are formed via unary `-` on `I64`, `Fixed<scale>`, `Rat`, or `Real`. Decimal-point float literals (`1.5`, `1e-3`) are **lex errors** (`FloatLiteralForbidden`).
- **Duration & size literals** (valid only in `deploy` clauses and real-time deadlines):
  - `DURATION_UNIT ::= "ns" | "us" | "ms" | "s" | "min" | "hours" | "days"`
  - `SIZE_UNIT     ::= "B" | "KiB" | "MiB" | "GiB" | "TiB"`
- **String literals:** Double-quoted ASCII (`"..."`) supporting `\"`, `\\`, `\n`, `\t`.

### Reserved Keywords

- **v2 keywords (preserved verbatim):** `spec`, `machine`, `compose`, `deploy`, `defaults`, `input`, `output`, `ensure`, `tie`, `budget`, `steps`, `effects`, `forall`, `exists`, `in`, `param`, `state`, `durable`, `ephemeral`, `invariant`, `effect`, `emit`, `on`, `require`, `pick`, `where`, `next`, `reply`, `reject`, `label`, `any`, `smallest_index`, `largest_index`, `smallest`, `largest`, `true`, `false`, `if`, `then`, `else`, `let`, `old`, `use`, `route`, `expose`, `as`, `max_hops`, `len`, `bit`, `set_bit`, `clear_bit`, `popcount`, `sum`, `count`, `min`, `max`, `log2`, `U64`, `Bool`, `Unit`, `Reject`, `Array`, `Bitset`, `Result`.
- **v3 keywords (Core #1, #3, #4, #6, #7, `vocab`, `deploy`):**
  - Types & data: `U8`, `I64`, `Bytes`, `Fixed`, `Rat`, `Real`, `Map`, `Set`, `Option`, `Dist`, `Entropy`, `struct`, `enum`, `def`, `stream`, `within`, `unbounded`.
  - Secrecy & hyperproperties: `secret`, `public`, `declassify`, `hyper`, `hyperproperty`, `constant_time`, `diff_private`.
  - External ports & libraries: `vocab`, `import`, `extern`, `port`, `event`, `assume`.
  - Probability & causality: `entropy`, `prob`, `expected`, `do`, `over`.
  - Deploy blocks: `optimize`, `critic`, `telemetry`.
- **v4 keywords (Core #1, #2, #3, #4, #5, #8, distributed `deploy`):**
  - `inductive`, `case`, `relate`, `roundtrip`, `linear`, `owns`, `region`, `emp`, `disjoint`, `recover`, `via`, `protocol`, `role`, `from`, `to`, `when`, `async`, `Chan`, `spawn`, `new`, `principal`, `fault_model`, `network_model`, `at_most`, `of`, `faulty`, `among`, `happens_before`, `always`, `eventually`, `until`, `fair`, `utility`, `refines`, `knows`, `common_knowledge`, `Spec`, `Cert`, `persist_barrier`, `stratified`, `topology`.
- **v5 keywords (reversibility, CRN swarms, hybrid ODEs):**
  - `Bag`, `crn`, `population`, `rule`, `rate`, `ode`.
- **Contextual keywords** (recognized ONLY in their dedicated syntactic slots and usable as ordinary `IDENT` everywhere else — preserving 100% v2 backward compatibility):
  - `ok` (inside `reply ok(...)`; preserved from v2, e.g. `output ok : U64` remains valid)
  - `target` (inside `deploy` and `placement` clauses: `target(...)`; preserves v2 `input target : U64`)
  - `chunk` (inside `stream`: `on chunk { ... }`)
  - `step` (inside `protocol`: `step name from ...`; allows `let step = ...` in handlers)
  - `channel` (inside `compose`: `channel name : ...`; allows `channel : U64` parameters)
  - `level` (inside `stratified level N`)
  - `d`, `dt` (inside `ode d(x) / dt == expr`)
  - `queries`, `expected_steps`, `erased_bits` (inside `budget ...`)
  - `minimize`, `maximize`, `pareto` (inside `optimize ...`)
  - `dataset`, `min_samples`, `confidence`, `metric`, `with`, `under`, `jitter` (inside `critic` / `deploy`)
  - `nodes`, `replicas`, `failure_domains`, `placement`, `transport`, `coord`, `neighborhood`, `max_wire_length` (inside `topology`)
  - `retention`, `max_size`, `replays`, `sink`, `on_divergence_or_reject`, `on_reject`, `all`, `none`, `local_ring`, `otlp`, `wrela_collector` (inside `telemetry`)
  - `incentive_compatible`, `nash_equilibrium`, `accountable` (inside `compose` `ensure` clauses)

### Operators and Delimiters

- **v2 operators (preserved):** `..`, `<=`, `>=`, `==`, `!=`, `<->`, `->`, `&&`, `||`, `<<`, `>>`, `!`, `<`, `>`, `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `=`, `:`, `,`, `.`, `{`, `}`, `(`, `)`, `[`, `]`.
- **v3/v4/v5 operators:**
  - `~`  : Unary bitwise NOT (`BitVec` complement on `U8`/`U64`/`Bitset`).
  - `+-` : ASCII surface token for mathematical `+/-` in error-bounded reals (`Real +- eps`).
  - `::` : Enum variant path separator (`PgCommitOutcome::Committed`).
  - `;`  : Optional statement/clause separator inside single-line blocks.

---

## 3. Unified Surface Grammar (EBNF)

Every production below is **strictly LL(2)-unambiguous** and strictly extends v2's EBNF. There is **exactly ONE canonical syntax** per language construct.

```ebnf
file              ::= top_item+

top_item          ::= import_decl
                    | use_vocab_clause
                    | stratified_decl
                    | param_decl
                    | principal_decl
                    | vocab_block
                    | extern_decl
                    | struct_decl
                    | enum_decl
                    | def_decl
                    | inductive_decl
                    | pure_spec
                    | relate_spec
                    | stream_spec
                    | machine_spec
                    | protocol_block
                    | compose_spec
                    | crn_spec
                    | hyperproperty_blk
                    | deploy_block

(* --- Imports, Stratification, Principals, Vocabularies --- *)

import_decl       ::= "import" IDENT ("as" IDENT)?
use_vocab_clause  ::= "use" "vocab" IDENT ("as" IDENT)?
stratified_decl   ::= "stratified" "level" INT
principal_decl    ::= "principal" IDENT ("[" dim_expr "]")?

vocab_block       ::= "vocab" IDENT "{" vocab_item* "}"
vocab_item        ::= use_vocab_clause
                    | param_decl
                    | struct_decl
                    | enum_decl
                    | def_decl
                    | inductive_decl
                    | extern_decl
                    | assume_clause
                    | invariant_cl
                    | label_clause

(* --- Core #1: Constants, ADTs, Reusable Defs, Inductive Predicates --- *)

param_decl        ::= "param" IDENT ":" param_type "=" expr
param_type        ::= "U64"
                    | "I64"
                    | "Fixed" "<" INT ">"
                    | "Rat"
                    | "Spec" ("<" INT ">")?
                    | "Bytes" "[" dim_expr "]"

struct_decl       ::= "linear"? "struct" IDENT "{" field_decl (","? field_decl)* "}"
field_decl        ::= IDENT ":" graded_type

enum_decl         ::= "enum" IDENT "{" variant_decl (","? variant_decl)* "}"
variant_decl      ::= IDENT ("(" type_list ")")?
type_list         ::= graded_type ("," graded_type)*

def_decl          ::= "def" IDENT "(" param_list? ")" "->" graded_type "=" expr

inductive_decl    ::= "inductive" IDENT "(" param_list? ")" "{" label_clause? inductive_rule+ "}"
inductive_rule    ::= "case" IDENT ":" expr

(* --- Core #1: Pure Spec (v2 + v3/v4/v5 extensions) --- *)

pure_spec         ::= "spec" IDENT "{" pure_item* "}"
pure_item         ::= use_vocab_clause
                    | param_decl
                    | input_decl
                    | output_decl
                    | entropy_decl
                    | require_clause
                    | ensure_clause
                    | hyper_clause
                    | tie_clause
                    | budget_clause
                    | label_clause

input_decl        ::= "input" IDENT ":" graded_type
output_decl       ::= "output" IDENT ":" graded_type
entropy_decl      ::= "entropy" IDENT ":" "Entropy" ("[" dim_expr "]")?
require_clause    ::= "require" expr
ensure_clause     ::= "ensure" expr
tie_clause        ::= "tie" ("any" | "smallest_index" | "largest_index")
label_clause      ::= "label" STRING

(* --- Core #2: Symmetric Bidirectional Relations (v4) --- *)

relate_spec       ::= "relate" IDENT "(" IDENT ":" graded_type "," IDENT ":" graded_type ")" "{" relate_item* "}"
relate_item       ::= use_vocab_clause
                    | param_decl
                    | require_clause
                    | ensure_clause
                    | roundtrip_clause
                    | hyper_clause
                    | label_clause
roundtrip_clause  ::= "roundtrip" IDENT ":" expr

(* --- Core #1: Productive Coinductive Streams (v3 + v4 unified) --- *)

stream_spec       ::= "stream" IDENT "{" stream_item* "}"
stream_item       ::= use_vocab_clause
                    | param_decl
                    | state_decl
                    | input_decl
                    | output_decl
                    | entropy_decl
                    | invariant_cl
                    | require_clause
                    | ensure_clause
                    | stream_chunk
                    | within_steps_cl
                    | hyper_clause
                    | label_clause

stream_chunk      ::= "on" "chunk" "{" chunk_stmt* "}"
chunk_stmt        ::= "require" expr
                    | "let" IDENT "=" expr
                    | "next" lvalue "=" expr
                    | "ensure" expr
                    | "emit" IDENT "(" expr_list? ")"
                    | "reply" expr
                    | label_clause

within_steps_cl   ::= "within" (budget_expr | "unbounded") "steps"

(* --- Core #4: Stateful Reactive Machines, Extern Ports, Self-Stabilization, Hybrid ODEs --- *)

machine_spec      ::= "machine" IDENT "{" machine_item* "}"
machine_item      ::= use_vocab_clause
                    | param_decl
                    | state_decl
                    | entropy_decl
                    | effect_decl
                    | extern_decl
                    | assume_clause
                    | ode_clause
                    | recover_clause
                    | invariant_cl
                    | hyper_clause
                    | on_handler
                    | budget_clause
                    | label_clause

state_decl        ::= "state" ("durable" | "ephemeral") IDENT ":" graded_type ("=" expr)?
effect_decl       ::= "effect" IDENT "(" param_list? ")"
extern_decl       ::= "extern" "port" IDENT "{" extern_item* "}"
extern_item       ::= effect_decl
                    | event_decl
                    | assume_clause
                    | label_clause
event_decl        ::= "event" IDENT "(" param_list? ")"
assume_clause     ::= "assume" (STRING ":")? expr
ode_clause        ::= "ode" "d" "(" IDENT ")" "/" "dt" "==" expr
recover_clause    ::= "recover" "within" INT "steps" ("via" IDENT "(" ")")?
invariant_cl      ::= "invariant" expr

on_handler        ::= "on" IDENT "(" param_list? ")" "->" "Result" "<" graded_type "," "Reject" ">" "{" handler_stmt* "}"
param_list        ::= IDENT ":" graded_type ("," IDENT ":" graded_type)*

handler_stmt      ::= "require" expr
                    | "ensure" expr
                    | "let" IDENT "=" expr
                    | "pick" IDENT "in" expr ".." expr "where" expr ("tie" ("any" | "smallest" | "largest"))?
                    | "declassify" expr ("to" IDENT)? ("when" expr)?
                    | "persist_barrier"
                    | "next" lvalue "=" expr
                    | "emit" IDENT "(" expr_list? ")"
                    | if_stmt
                    | "reply" ("ok" "(" expr? ")" | "reject")
                    | label_clause

if_stmt           ::= "if" cond_expr "{" handler_stmt* "}" ("else" (if_stmt | "{" handler_stmt* "}"))?

lvalue            ::= IDENT ("." IDENT | "[" expr "]")*
expr_list         ::= expr ("," expr)*

(* --- Core #4: Multiparty Protocol Surface Sugar (v4 unified) --- *)

protocol_block    ::= "protocol" IDENT "{" protocol_item* "}"
protocol_item     ::= use_vocab_clause
                    | param_decl
                    | "role" IDENT
                    | state_decl
                    | effect_decl
                    | invariant_cl
                    | hyper_clause
                    | protocol_step
                    | label_clause

protocol_step     ::= "step" IDENT "from" IDENT "to" ident_list "(" param_list? ")"
                      "->" "Result" "<" graded_type "," "Reject" ">" "{" protocol_stmt* "}"
protocol_stmt     ::= "when" expr
                    | handler_stmt

(* --- Core #5: Dynamic Composable Actors & Distributed Traces (v2 + v4) --- *)

compose_spec      ::= "async"? "compose" IDENT "{" compose_item* "}"
compose_item      ::= use_vocab_clause
                    | "use" IDENT ":" IDENT
                    | principal_decl
                    | "channel" IDENT ":" "async"? "Chan" "<" graded_type ">" chan_mode*
                    | "new" IDENT ":" "Chan" "<" graded_type ">"
                    | "spawn" IDENT ":" IDENT "(" expr_list? ")"
                    | "fault_model" ("crash_stop" | "crash_recovery" | "byzantine")
                    | "network_model" ("synchronous" | "partial_synchrony" | "asynchronous")
                    | "at_most" INT "of" INT "faulty" ("among" IDENT)?
                    | "route" IDENT "." IDENT "(" ident_list? ")" "->" IDENT "." IDENT "(" ident_list? ")"
                    | "expose" "on" IDENT "(" param_list? ")" "->" IDENT "." IDENT "(" ident_list? ")"
                    | "expose" "effect" IDENT "." IDENT ("as" IDENT)?
                    | "utility" IDENT ("(" param_list? ")")? "=" expr
                    | "ensure" "incentive_compatible" "(" IDENT ")"
                    | "ensure" "nash_equilibrium"
                    | "ensure" "accountable" "(" IDENT "," expr ")"
                    | "refines" IDENT
                    | invariant_cl
                    | hyper_clause
                    | "max_hops" INT
                    | budget_clause
                    | label_clause

chan_mode         ::= "lossy" | "duplicating" | "reordering" | "reliable"
ident_list        ::= IDENT ("," IDENT)*

(* --- Core #6: Multi-Run Hyperproperties (inline & top-level blocks) --- *)

hyper_clause      ::= "hyper" STRING? hyper_body
hyperproperty_blk ::= "hyperproperty" IDENT "on" IDENT "{" label_clause? hyper_body "}"
hyper_body        ::= "forall" IDENT "," IDENT ":" expr
                    | "constant_time"
                    | "diff_private" "(" rat_expr ")"

(* --- Core #7: Anonymous Multiset / CRN Swarm Compute (v5 unified) --- *)

crn_spec          ::= "crn" IDENT "{" crn_item* "}"
crn_item          ::= use_vocab_clause
                    | param_decl
                    | enum_decl
                    | "population" IDENT ":" "Bag" "<" IDENT ">" ("[" dim_expr "]")?
                    | state_decl
                    | "rule" IDENT ":" multiset_pat "->" multiset_pat "rate" rat_expr
                    | invariant_cl
                    | ensure_clause
                    | on_handler
                    | label_clause
multiset_pat      ::= IDENT ("+" IDENT)*

(* --- Strictly Deploy-Only Block (Zero Effect on BehaviorId) --- *)

deploy_block      ::= "deploy" IDENT "{" deploy_item* "}"
deploy_item       ::= budget_clause
                    | deadline_clause
                    | target_clause
                    | optimize_clause
                    | critic_block
                    | deploy_req_cl
                    | topology_block
                    | telemetry_block
                    | label_clause

budget_clause     ::= "budget" (IDENT ".")? "steps" "<=" budget_expr
                    | "budget" "expected_steps" "<=" budget_expr
                    | "budget" "len" "(" IDENT ")" "<=" INT
                    | "budget" "effects" "<=" INT
                    | "budget" "queries" "<=" INT
                    | "budget" "erased_bits" "<=" INT

deadline_clause   ::= "within" INT DURATION_UNIT
                    | "jitter" "<=" INT DURATION_UNIT

target_clause     ::= "target" "(" target_name ("," target_opt)* ")"
target_name       ::= "rv64im"
                    | "rv64im_zbb"
                    | "rv64imv"
                    | "rv64ima_zkr"
                    | "simt"
                    | "dataflow"
                    | "ising_pbit"
                    | "cheri_rv64"
                    | "rv64_priv"
                    | "hybrid_ode"
                    | "spiking"
                    | "quantum"
target_opt        ::= IDENT "=" (STRING | "true" | "false" | IDENT | duration_lit | size_lit | signed_int)

optimize_clause   ::= "optimize" opt_goal
                    | "optimize" "pareto" "(" opt_goal ("," opt_goal)* ")"
opt_goal          ::= ("minimize" | "maximize") IDENT

critic_block      ::= "critic" IDENT "{" critic_item* "}"
critic_item       ::= "dataset" "=" STRING
                    | "min_samples" "=" INT
                    | "confidence" ">=" rat_expr
                    | "metric" IDENT "=" expr
                    | label_clause

deploy_req_cl     ::= "require" deploy_metric_expr ("with" "confidence" ">=" rat_expr)? ("under" IDENT)?
deploy_metric_expr ::= IDENT ("<=" | ">=" | "<" | ">" | "==") (duration_lit | size_lit | rat_expr)

topology_block    ::= "topology" "{" topology_item* "}"
topology_item     ::= "nodes" "=" INT
                    | "replicas" "=" "{" replica_entry ("," replica_entry)* "}"
                    | "failure_domains" "=" IDENT ("(" target_opt ("," target_opt)* ")")?
                    | "placement" "{" placement_entry* "}"
                    | "transport" "{" transport_entry* "}"
                    | "coord" "=" "(" INT "," INT ")"
                    | "neighborhood" "(" INT ")"
                    | "max_wire_length" "=" INT
replica_entry     ::= IDENT ":" INT
placement_entry   ::= IDENT "->" target_clause
transport_entry   ::= IDENT "->" IDENT ("(" target_opt ("," target_opt)* ")")?

telemetry_block   ::= "telemetry" "{" telemetry_item* "}"
telemetry_item    ::= "retention" "=" duration_lit
                    | "max_size" "=" size_lit
                    | "replays" "=" ("on_divergence_or_reject" | "on_reject" | "all" | "none")
                    | "sink" "=" ("local_ring" | "otlp" | "wrela_collector") ("(" STRING ")")?

duration_lit      ::= INT DURATION_UNIT
size_lit          ::= INT SIZE_UNIT
signed_int        ::= "-"? INT
rat_expr          ::= signed_int ("/" INT)?

(* --- Graded Types & Expressions --- *)

graded_type       ::= "linear"? type_expr ("secret" | "public")?

type_expr         ::= "U8"
                    | "U64"
                    | "I64"
                    | "Bool"
                    | "Unit"
                    | "Rat"
                    | "Real" ("+-" rat_expr)?
                    | "Fixed" "<" INT ">"
                    | "Entropy"
                    | "Bytes" ("[" dim_expr (".." dim_expr)? "]")?
                    | "Array" "<" graded_type ">" "[" dim_expr (".." dim_expr)? "]"
                    | "Bitset" "<" dim_expr ">"
                    | "Map" "<" graded_type "," graded_type ">" ("[" dim_expr "]")?
                    | "Set" "<" graded_type ">" ("[" dim_expr "]")?
                    | "Option" "<" graded_type ">"
                    | "Result" "<" graded_type "," ("Reject" | graded_type) ">"
                    | "Dist" "<" graded_type ">"
                    | "Bag" "<" IDENT ">" ("[" dim_expr "]")?
                    | "Chan" "<" graded_type ">"
                    | "Spec" ("<" INT ">")?
                    | "Cert"
                    | IDENT

dim_expr          ::= INT | IDENT

budget_expr       ::= budget_term ("+" budget_term)*
budget_dim        ::= "len" "(" IDENT ")" | IDENT
budget_term       ::= INT ("/" INT)? "*" budget_dim ("*" (budget_dim | "log2" "(" budget_dim ")"))?
                    | INT "*" "log2" "(" budget_dim ")"
                    | INT

(* `cond_expr` is identical to `expr` except bare struct literals `IDENT "{" ... "}"`
   are disallowed at top level (parenthesize as `(S { ... })` if needed), matching Rust's
   `ExpressionWithoutStruct` so `if cond { ... }` has zero LL(2) ambiguity. *)
expr              ::= iff_expr
iff_expr          ::= imp_expr ("<->" imp_expr)*
imp_expr          ::= or_expr ("->" or_expr)*
or_expr           ::= and_expr ("||" and_expr)*
and_expr          ::= cmp_expr ("&&" cmp_expr)*
cmp_expr          ::= bitor_expr (("==" | "!=" | "<=" | ">=" | "<" | ">") bitor_expr)?
bitor_expr        ::= bitxor_expr ("|" bitxor_expr)*
bitxor_expr       ::= bitand_expr ("^" bitand_expr)*
bitand_expr       ::= shift_expr ("&" shift_expr)*
shift_expr        ::= add_expr (("<<" | ">>") add_expr)*
add_expr          ::= mul_expr (("+" | "-") mul_expr)*
mul_expr          ::= unary_expr (("*" | "/" | "%") unary_expr)*
unary_expr        ::= "!" unary_expr
                    | "-" unary_expr
                    | "~" unary_expr
                    | ("forall" | "exists") quant_binders ":" expr
                    | "if" expr "then" expr "else" expr
                    | "let" IDENT "=" expr "in" expr
                    | postfix_expr

quant_binders     ::= IDENT "in" expr ".." expr
                    | IDENT ":" type_expr ("," IDENT ":" type_expr)*

postfix_expr      ::= atom_expr ("." IDENT | "[" expr "]")*

atom_expr         ::= INT
                    | "true" | "false"
                    | "(" ")"
                    | "(" expr ")"
                    | "[" expr_list? "]"
                    | "new" "Chan" "<" graded_type ">"
                    | "len" "(" expr ")"
                    | "old" "(" lvalue ")"
                    | "bit" "(" expr "," expr ")"
                    | "set_bit" "(" expr "," expr ")"
                    | "clear_bit" "(" expr "," expr ")"
                    | "popcount" "(" expr ")"
                    | "min" "(" expr "," expr ")"
                    | "max" "(" expr "," expr ")"
                    | "log2" "(" expr ")"
                    | "sum" "(" (IDENT "in" expr ".." expr ":" expr | lvalue) ")"
                    | "count" "(" IDENT "in" expr ".." expr ":" expr ")"
                    | "prob" "(" expr ")"
                    | "expected" "(" expr ")"
                    | "Dist" "(" expr "over" expr_list ")"
                    | "do" "(" (IDENT "," IDENT "=" expr | IDENT "=" expr) ")"
                    | "happens_before" "(" expr "," expr ")"
                    | "always" "(" expr ")"
                    | "eventually" "(" expr ")"
                    | "until" "(" expr "," expr ")"
                    | "fair" "(" expr ")"
                    | "knows" "(" IDENT "," expr ")"
                    | "common_knowledge" "(" expr ")"
                    | frame_atom
                    | IDENT "::" IDENT ("(" expr_list? ")")?
                    | IDENT "{" struct_init_list? "}"       (* disallowed in `cond_expr` *)
                    | IDENT "(" expr_list? ")"
                    | IDENT

frame_atom        ::= "owns" "(" expr ")"
                    | "region" "(" expr "," expr ")"
                    | "emp"
                    | "disjoint" "(" expr "," expr ")"

struct_init_list  ::= IDENT ":" expr ("," IDENT ":" expr)*
```

### Key LL(2) Disambiguation Rules

1. **Bounded vs. typed quantifiers vs. 2-run hyperproperties:**
   - Inside `expr`, after `forall IDENT` or `exists IDENT`, `"in"` selects bounded integer quantification (`IDENT "in" expr ".." expr`), while `":"` selects typed quantification (`IDENT ":" type_expr ("," IDENT ":" type_expr)*`).
   - Inside `hyper` and `hyperproperty` blocks (`hyper_body`), `forall IDENT "," IDENT ":" expr` selects 2-run hyperproperty quantification.
2. **Separating conjunction `*` vs. arithmetic `*`:** Both parse cleanly through `mul_expr` with zero FIRST/FIRST conflict. Type checking resolves `FramePred * FramePred` (`owns`, `region`, `emp`, `disjoint`) exclusively to Core #3 separating conjunction (`WPred.frameSep`) and numeric operands exclusively to arithmetic multiplication (`ArithOp.mul` / `signedMul` / `fixedMul` / `ratMul`).
3. **Counterfactual vs. interventional `do(...)`:** After `do(IDENT`, `","` unambiguously selects the twin-run counterfactual `do(run1, var = val)` holding `run1.exogenous` fixed; `"="` unambiguously selects surgical structural intervention `do(var = val)`.
4. **Vocab import vs. compose child:** Inside `compose`, `use vocab Name` starts with keyword `"vocab"` at token 2, whereas `use alias : Machine` has `IDENT ":"`.
5. **Statement `if` vs. expression `if` and struct literals:** Statement-level `if cond_expr { ... } else if cond_expr { ... } else { ... }` NEVER uses `then` and uses `cond_expr` (excluding bare `IDENT "{" ... "}"` struct literals, exactly like Rust's `ExpressionWithoutStruct`), eliminating any ambiguity between `if flag { ... }` and struct initialization `S { f: v }`. Expression-level `if e1 then e2 else e3` ALWAYS uses `then` and `else`.
6. **Statement `let` vs. expression `let`:** Inside handler/chunk/protocol bodies, `let x = e` is a statement with **no** trailing `in`. Inside expression position (`def`, `ensure`, `invariant`, etc.), `let x = e1 in e2` is an expression with explicit `in`.
7. **Range `sum(...)` vs. array `sum(lvalue)`:** Inside `sum(`, `IDENT "in"` selects bounded range summation `sum(i in lo..hi: body)`, while any other 2-token lookahead selects `sum(lvalue)`.
8. **Nested generic closing `>>` in `type_expr`:** Because shift operator `>>` never occurs inside a type expression, a `>>` token encountered while closing a generic `type_expr` (e.g. `Array<Fixed<1000>>[1..64]`) deterministically splits into two consecutive `>` delimiters (identical to Rust and C++11).

---

## 4. Typing, Graded Ownership, and Static Validation Rules

### 4.1 Exact Float-Free Arithmetic & Frozen `Fixed<S>` Semantics

| Type | Mathematical Domain | Arithmetic / Overflow Semantics |
|---|---|---|
| `U8` | `BitVec 8` (`0..255`) | Modular `+`, `-`, `*`; bitwise `&`, `|`, `^`, `~`, `<<`, `>>`; total unsigned `/` (`x / 0 = 0`), `%` (`x % 0 = x`) |
| `U64` | `BitVec 64` | Identical to v2, plus unary bitwise `~` (`BitVec.not`) |
| `I64` | Signed two's complement `BitVec 64` (exact `Int` in `Wrela/Constitution/V3Semantics.lean::v3EvalArithBit`) | Signed comparisons; total signed `/` (`x / 0 = 0`, truncation toward zero `Int.tdiv`) and `%` (`x % 0 = 0`, `Int.tmod` in `V3Semantics.lean`) |
| `Fixed<S>` | Scaled `I64` denoting `v / S` (`S >= 1`; `Wrela/Core/DataAndStreams.lean::Fixed`) | **Frozen rule below** (scaled `*` and `/`, explicit `fixed_raw(n)`, unscaled integer scalars `k * f` and `f / k`; `Fixed<0>` rejected statically) |
| `Rat` | Exact mathematical `Q` (`num / den`, `den > 0`) | Exact rational arithmetic; lowered via cross-multiplied integer inequalities |
| `Real +- eps` | Mathematical `R` with rational error bound `eps > 0` | Desugars to exact `Real` value `r` paired with `abs(out - r) <= eps` |

**Frozen `Fixed<S>` Rules (Zero Ambiguity, Zero Double-Scaling):**
1. **Construction (`fixed_raw(n)`):** A `Fixed<S>` literal with raw scaled numerator `n : I64` (representing the exact rational `n / S`) MUST be written `fixed_raw(n)` (e.g., `fixed_raw(100)` at type `Fixed<100>` denotes `1.00`; `fixed_raw(65536)` at type `Fixed<65536>` denotes `1.0`). Bare integer literals are **never** silently coerced to raw `Fixed<S>` values in mixed expressions.
2. **Same-scale binary arithmetic (`Fixed<S>` with `Fixed<S>`):**
   - `a + b`, `a - b`: exact raw addition/subtraction (`raw(a) +/- raw(b)`), requiring identical scale `S`.
   - `a * b`: **scaled fixed-point multiplication** with raw result `(raw(a) * raw(b)) / S` (computed in exact intermediate precision with integer truncation toward zero; callers MUST NOT manually divide by `S` again).
   - `a / b`: **scaled fixed-point division** with raw result `(raw(a) * S) / raw(b)` (total: `a / fixed_raw(0) = fixed_raw(0)`).
   - Comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), `abs(a)`, `min(a, b)`, `max(a, b)`, `clamp(x, lo, hi)`: exact signed comparisons on raw `I64` representations of identical scale `S`.
3. **Integer scalar arithmetic (`Fixed<S>` with integer scalar `k : I64 | U64`):**
   - `k * f` and `f * k`: multiplies the raw value directly (`raw(f) * k`, **no** `/ S` rescaling) and yields `Fixed<S>` (e.g., `10 * base_cost` is exact 10x scaling).
   - `f / k`: divides the raw value directly (`raw(f) / k`, total `/ 0 = fixed_raw(0)`, **no** `* S` rescaling) and yields `Fixed<S>` (e.g., `(reward - weights[arm]) / 10`).
4. **Explicit conversions:**
   - `to_real(f)` lifts `f : Fixed<S>` to exact `Real` value `raw(f) / S`.
   - `to_i64(f)` truncates `f : Fixed<S>` to integer `I64` (`raw(f) / S`, toward zero), e.g., `to_i64(r2 * laplacian)` extracts the integer acoustic acceleration term without manual `/ S`.

**Built-in Pure Functions (Standard Call Syntax `IDENT(args...)`):**
- Numeric & bitwise: `abs(x)`, `clamp(x, lo, hi)`, `fixed_raw(n)`, `to_real(x)`, `to_i64(x)`, `pow_mod(base, exp, mod)`, `mask_index(idx, bound)`.
- Collections & multisets: `argmax(m)`, `argmin(m)`, `has_key(m, k)`, `bag_count(b, s)`, `bag_size(b)`, `bag_from_counts(...)`, `crn_step(b, rng)`.
- Probability & security: `tv_distance(d1, d2)`, `kl_divergence(d1, d2)`, `sample_u64(rng, i)`, `sample_range(rng, i, lo, hi)`, `attest(nonce)`, `mem_range(base, len)`.
- Reflection & accountability: `quote(name)`, `spec_behavior_id(s)`, `spec_level(s)`, `satisfies(s, bin)`, `satisfies_at_level(lvl, s, inp, out)`, `verify_cert(bid, inp, out, cert)`, `digest_u64(buf)`, `honest(p)`, `blame(p, ev)`.

### 4.2 Dynamic Output Buffers (`Bytes` & Variable-Length `Array<T>`)

- `Bytes` is an alias for `Array<U8>[0..MAX_BYTES]` (`MAX_BYTES = 4096` default in v3; parameterized frames allow larger bounds in v4).
- When `output out : Bytes[min..max]` or `output out : Array<T>[min..max]` has `min < max`, the output buffer is **dynamically sized**:
  - ABI contract: output register `x10` (or `OUT_BASE[0]` header word) carries the emitted byte/element length `out_len` (`min <= out_len <= max`), and `OUT_BASE[8..8 + out_len * elem_size]` carries the payload bytes.
  - All bytes past `out_len` are ignored by `BehaviorId` semantics and zero-scrubbed by `wrela serve`.

### 4.3 Graded Semiring: Ownership (`linear`) and Secrecy (`secret` / `public`)

Every binding has a pair `(qty, sec)` where `qty in {0, 1, omega}` and `sec in {public, secret}` (`public < secret`):

1. **Linearity (`linear T` or `linear struct S`, `qty = 1`):**
   - A `linear` value MUST be consumed **exactly once** on every accepting path (passed to `next`, `emit`, `reply`, or destructured).
   - Double-use (`qty > 1`) or silent drop (`qty = 0`) is a static type error (`LinearUseViolation`).
   - On `reject`, atomic rollback restores pre-call linear ownership.
2. **Secrecy (`secret` vs. `public`):**
   - Taint propagation: any expression referencing a `secret` binding has grade `secret`.
   - Assignment to a `public` state field, `public` `reply`, `public` `emit` argument, or branching condition of `if` / `require` without an enclosing `declassify` is rejected statically (`SecretLeakViolation`) **and** semantically by 2-run `ConstantTimeNI`.
   - `declassify e` explicitly lowers the grade of `e` to `public` at that exact program point and records `e` in `run.declassified` so 2-run non-interference permits runs that agree on `public_inputs` and `declassified` terms to agree on `public_outputs`.
   - `wrela serve` and `wrela obs` automatically scrub every `secret`-graded field before writing any telemetry or replay byte.
3. **Disjoint separation (`owns(a) * owns(b)` / `disjoint(r1, r2)`):**
   - Lowers to pairwise non-overlapping address intervals in `RelocatableFrame` (`a.end <= b.base || b.end <= a.base`).

### 4.4 Core #1 Productivity (`stream`) and `within B steps`

- Every `stream` block declares its per-chunk inputs/outputs once (`input`, `entropy`, `output`), a single `on chunk { ... }` transition body, and MUST declare a finite, strictly positive per-chunk productivity bound `within <budget_expr> steps` (evaluating to `> 0` for all valid input chunk lengths).
- `within unbounded steps` or `within 0 steps` (or an omitted productivity bound) is unconditionally rejected (`NonProductiveStream`).
- **Strict `BehaviorId` separation for `within B steps`:** Only the boolean existence flag (`productive = true`) enters `encode_behavior_wire` and `BehaviorId`. The numeric step bound `B` in `within B steps` is routed strictly to `encode_deploy_wire` (`DeployWire` Tag `13`) and `DeployId`.
- A `deploy` block for a `stream` may declare a tighter hardware budget `budget steps <= B'` (validated `B' <= B` across the input domain) and `budget len(delta) <= D` without triggering a dual-budget error.
- Constitutional obligation `ProductiveStream`: for every reachable stream state `s` and every valid input chunk, the implementation produces `(next_s, out)` in `<= B` steps forever.

### 4.5 Core #4 `extern` / `assume`, `init`-Reachable `NonVacuous`, and `SpecImpossible`

1. **`extern` ports and `[ASSUMED]` boundaries:**
   - `assume` clauses may constrain ONLY inbound `event` sequences, external hardware/fault/outcome values (`PgCommitOutcome`, MMIO contracts), and external delivery relations (e.g., at-least-once redelivery).
   - `assume` clauses may NEVER directly assert internal machine `state` invariants or discharge `NonVacuous`.
2. **v3 `init`-reachable `NonVacuous` (blocking Garden-of-Eden cheats):**
   - Strengthens v2's `machineSpecNonVacuous` / `composeSpecNonVacuous`: for EVERY `on` handler `h`, the `NonVacuous` witness MUST exhibit a concrete finite trace `[step_1, ..., step_k]` starting from the machine's declared `init` state (all `state` initializers, default `0`/`false`/`empty`) such that:
     - every intermediate step is a valid accepting transition preserving all `invariant`s, and
     - in the resulting reachable state `s_reach`, handler `h` has an accepting call (`status = 0`), a rejecting call (`status = 1`) whenever `h` is guarded by `require`/`pick`, and a forbidden output.
   - Any handler whose guard is satisfied ONLY by an unreachable state (e.g., `cas_seed/cheats/extended/garden_of_eden.wrela`) fails `InitReachableNonVacuous`.
3. **CAS Refutation Proofs (`SpecImpossible`):**
   - `wrela refute` admits a 6-kernel-verified proof of `SpecImpossible spec := exists inp, domain spec inp /\ forall out, not (valid spec inp out)` (or unreachable-handler refutation for machines).
   - `wrela lint-spec` runs Z3/Bitwuzla ephemerally in `.scratch/` to extract minimal conflicting clause subsets (*unsat cores*) and emit Lean witnesses checked by the trusted core.

### 4.6 Core #8 Stratified Reflection (`Spec<L>`)

- Every file has a static reflection level `L : Nat` (default `0`, overridden via top-level `stratified level L`).
- `Spec<L>` holds canonical **`encode_behavior_wire`** words of a spec at level `<= L` (**strictly zero** deploy/budget fields, so quoted specs are invariant under deployment changes).
- Calling `satisfies(s, bin)` or `satisfies_at_level(L, s, inp, out)` inside a spec at level `M` requires `s : Spec<L>` with `L < M` (strict inequality). Self-referential `L >= M` is statically rejected (`StratificationViolation`), ruling out Godel/Tarski paradoxes by construction.

---

## 5. Lowering to the 8 Core Primitives (`lean/core/WrelaCore/Semantics.lean`)

| Surface Feature | Lowering / Desugaring Target | New Core Primitive? |
|---|---|---|
| `vocab Name` + `use vocab Name` | Deterministic alpha-renamed inlining of `param`, `struct`, `enum`, `def`, `extern`, `assume` into consuming spec before `BehaviorId` hashing | No (macro expansion) |
| `def f(x) = e` | Hygienic non-recursive substitution (bounded call DAG validated acyclic) | No |
| `Fixed<S>` | `I64` scaled arithmetic (`mul` -> `(a * b) / S`, `div` -> `(a * S) / b`, scalar `k * f` / `f / k` unscaled) | No (Core #1) |
| `Real +- eps` | Exact `Real` term + `abs(out - exact) <= eps` predicate | No (Core #1) |
| `struct` / `enum` | Flattened tuple / tagged-union words in Core #1 data layout | Core #1 |
| `Bytes[min..max]` | `Array<U8>[min..max]` with dynamic length word in ABI | Core #1 |
| `Set<K>[cap]` | `Map<K, Bool>[cap]` (or `Bitset<cap>` when `K = U64` and `cap <= 64`) | No (Core #1) |
| `argmax(m)` / `argmin(m)` | Total smallest-key extremum (`0` on empty map) | No (Core #1) |
| `stream` + `on chunk` + `within B steps` | Coinductive `StreamSpecDef` (`productive = true` in `encode_behavior_wire`; numeric `B` in `encode_deploy_wire`) | Core #1 |
| `relate R(a, b)` + `roundtrip` | Symmetric `RelateSpecDef` generating paired forward/inverse obligations + round-trip theorem | Core #2 |
| `linear T`, `linear struct`, `secret`/`public`, `*` | Graded binder annotations `(qty, sec)` + `FramePred` disjointness on `RelocatableFrame` | Core #3 |
| `extern port` / `assume` | Typed `EffectDecl` + inbound `EventDecl` + `EnvAssumption` trace predicate (`[ASSUMED]`) | Core #4 |
| `persist_barrier` | Hardware crash-durability fence ordering volatile writes before durable commit/ACK | Core #4 |
| `ode d(x)/dt == f(x, m)` | Continuous hybrid plant drift coupled with barrier-certificate invariants | Core #4 |
| `recover within K steps` | Self-stabilization obligation `forall s_any, exists trace_len <= K, inv (run trace s_any)` | Core #4 |
| `protocol P` (`role` + `step ... from ... to ...`) | `machine P` with `when` desugared to `require`, role-checked transitions, and liveness invariants | No (sugar for Core #4) |
| `async compose` / `spawn` / `new` / `at_most f` / `principal` / `utility` | `AsyncComposeDef` with causal trace order (`happens_before`), fault/network model, and UC `refines` | Core #5 |
| `hyper` / `hyperproperty` / `constant_time` / `declassify` | `HyperPred` quantified over paired executions `(run1, run2)` modulo `declassified` | Core #6 |
| `entropy` / `prob` / `expected` / `Dist(... over ...)` / `do(...)` / `crn` | Pure deterministic `(input, entropy_tape)` measure + Pearl structural override `do` + `Bag` multiset transition | Core #7 |
| `stratified level` / `Spec<L>` / `satisfies` / `verify_cert` | Stratified quoted **`encode_behavior_wire`** words + certificate verification predicate | Core #8 |

### Conservative Lifting (`lean/core/WrelaCore/Constitution/Lift.lean`)

Every v2 `WrelaSpec` (`pure`, `machine`, `compose`) embeds injectively into v3 `WrelaSpecV3` via `liftSpecV2ToV3 : WrelaSpec -> WrelaSpecV3` with a proved soundness theorem preserving v2 `.cas/` receipts forever without re-proving v2 binaries.

---

## 6. Canonical Wire-Tag Specification (`encode_behavior_wire` vs. `encode_deploy_wire`)

Wrela splits canonical v3/v4/v5 wire serialization (`tooling/wrela-spec/src/lean_emit.rs`) into **two strictly disjoint `U64` word streams** so that `DeployId` fields are **structurally incapable of leaking into `BehaviorId` or `Spec<L>`**, paired with lossless v3+ Lean AST lowering (`tooling/wrela-spec/src/checker/v3_lower.rs` -> `emit_v3_spec_lean` -> `lean/core/WrelaCore/Constitution/ExtendedSpec.lean`), and checked inside Tier 0A via `tcb/wrela-admit/src/lex_roundtrip.rs` (matching the formal specification in `lean/core/WrelaCore/Grammar.lean` and differential corpus harness `lean/ci/WrelaCI/Roundtrip.lean`; PR-5B's `wrela_roundtrip.bin` swap is explicitly deferred on `t3/pr5b-track-a-roundtrip-gen` and will be superseded by the normalized canonical checker in Wave 1 `PX-13`):

1. **`encode_behavior_wire(canonical_behavior, v3_meta)`** — Encodes **ONLY** behavioral semantics: top-level `BehaviorWire` kind tag (`3..9`, with `9 = Vocab`), `stratification_level`, boolean `productive_stream` flag, `recover_steps`, `has_hyperproperty`, `has_persist_barrier`, `has_ode`, hashed `secret_fields`, `linear_types`, `extern_ports`, and the length-prefixed little-endian `U64`-packed canonical behavioral payload bytes. Contains **STRICTLY ZERO** numeric `budget`, `within B steps`, `expected_steps`, `queries`, `len(delta)`, `effects`, `erased_bits`, `deadline`, `target`, `optimize`, `critic`, `topology`, or `telemetry` fields.
   - Hashed directly via **domain-separated SHA-256** (`tooling/wrela-spec/src/sha256.rs`, `"wrela.behavior.v3" || defaults_bytes || encode_behavior_wire(...)`) to compute **`BehaviorId`**.
   - Quoted verbatim inside Core #8 **`Spec<L>`** values.
2. **`encode_deploy_wire(file, lowered, v3_meta)`** — Encodes **ALL** deployment, resource-bound, numeric `within B steps`, hardware target, SLA, critic, topology, and telemetry clauses (`DeployWire` TLV tags `0..14`).
   - Hashed via **domain-separated SHA-256** (`"wrela.deploy.v3" || BehaviorId || canonical_deploy || encode_deploy_wire(...)`) to compute **`DeployId`**.
3. **v2 compatibility (`encode_spec_wire`, tags `0..2`):** Legacy v2 `encode_spec_wire` (`tooling/wrela-spec/src/lean_emit.rs` <-> `WrelaCore.Constitution.decodeSpecWire`, tags `0..2`) remains frozen verbatim for existing v2 `.cas/` proofs; v2 `BehaviorId` already excludes v2 `budget` clauses (`wrela.behavior.v2`, SHA-256). For all v3+ specs (tags `3..9`), `BehaviorId` / `DeployId` separation is enforced directly at the encoder boundary (`encode_behavior_wire` vs. `encode_deploy_wire`), while executable verification lowers directly into `WrelaCore.Constitution.ExtendedSpec.LoweredSpecV3` via `emit_v3_spec_lean` / `emit_v3_challenge_lean` / `emit_v3_refute_challenge_lean`.

### 6.1 Top-Level `BehaviorWire` Tags (`encode_behavior_wire`)

| Tag (`U64`) | Epoch | Constructor | Payload Summary (STRICTLY ZERO `budget` / numeric `within B steps` / `deploy` fields) |
|---|---|---|---|
| `0` | v2 (frozen) | `WrelaSpec.pure` | Legacy v2 `PureSpecDef` (frozen for v2 `decodeSpecWire`) |
| `1` | v2 (frozen) | `WrelaSpec.machine` | Legacy v2 `MachineSpecDef` (frozen for v2 `decodeSpecWire`) |
| `2` | v2 (frozen) | `WrelaSpec.compose` | Legacy v2 `ComposeSpecDef` (frozen for v2 `decodeSpecWire`) |
| `3` | v3 | `BehaviorWire.pureV3` | Graded inputs/outputs, dynamic buffers, `entropy`, `requires`, `ensures`, `hyper`, `tie` (**no budget**) |
| `4` | v3 | `BehaviorWire.machineV3` | Graded fields, `protocol` sugar, `extern`/`assume`, `ode`, `recover`, `invariants`, `hyper`, `declassify`, `persist_barrier`, handlers (**no budget**) |
| `5` | v3 | `BehaviorWire.stream` | Productive coinductive `StreamSpecDef`: state, chunk inputs/outputs, `entropy`, `invariants`, chunk body, boolean `productive = 1` existence flag (**no numeric `within B steps`, no budget**) |
| `6` | v4 | `BehaviorWire.relate` | Bidirectional `RelateSpecDef`: `lhsType`, `rhsType`, `requires`, `ensures`, `roundtrips`, `hyper` (**no budget**) |
| `7` | v4 | `BehaviorWire.asyncCompose` | Dynamic `AsyncComposeDef` / `Compose`: children `BehaviorId`s, principals, channels, fault/network model, `at_most f of N`, routes, exposes, utilities, UC `refines`, invariants, `hyper`, `max_hops` (**no budget**) |
| `8` | v5 | `BehaviorWire.crn` | Multiset `CrnSpecDef`: state enum, `Bag` population cap, state fields, reaction rules + rational rates, invariants, ensures, handlers (**no budget**) |
| `9` | v3 | `BehaviorWire.vocab` | Reusable `vocab` library declarations (`param`, `struct`, `enum`, `def`, `extern`, `assume`) (**no budget**) |

*(Note: Sections 6.2–6.4 below specify the normative structural TLV tag vocabulary for binary AST serialization; current HEAD implements `encode_behavior_wire` using the header + canonical length-prefixed payload schema above in `tooling/wrela-spec/src/lean_emit.rs` and emits full typed ASTs directly to `lean/core/WrelaCore/Constitution/ExtendedSpec.lean` via `emit_v3_spec_lean`.)*

### 6.2 Type Descriptor Wire Tags (`TypeWire`, inside `encode_behavior_wire`)

| Tag (`U64`) | Epoch | Type | Payload Words |
|---|---|---|---|
| `0` | v3 | `U64` | (none) |
| `1` | v3 | `Bool` | (none) |
| `2` | v3 | `Unit` | (none) |
| `3` | v3 | `U8` | (none) |
| `4` | v3 | `I64` | (none) |
| `5` | v3 | `Fixed<S>` | `scale : U64` |
| `6` | v3 | `Rat` | (none) |
| `7` | v4 | `Real +- eps` | `eps_num : U64, eps_den : U64` (`0, 1` for exact `Real`) |
| `8` | v3 | `Array<T>[min..max]` / `Bytes` | `elemType, minLen, maxLen` |
| `9` | v3 | `Bitset<W>` | `width : U64` |
| `10` | v3 | `Map<K, V>[cap]` | `keyType, valType, cap` (`0` = unbounded mathematical map) |
| `11` | v3 | `Struct` | `isLinear : U64, fieldCount, fieldType_0 .. fieldType_{k-1}` |
| `12` | v3 | `Enum` | `variantCount, (arity_i, payloadTypes_i)*` |
| `13` | v3 | `Option<T>` | `innerType` |
| `14` | v3 | `Dist<T>` | `innerType` |
| `15` | v4 | `Chan<T>` | `innerType` |
| `16` | v4 | `Spec<L>` | `level : U64` |
| `17` | v4 | `Cert` | (none) |
| `18` | v5 | `Bag<S>[cap]` | `stateCount, cap` |
| `19` | v3 | `Entropy` | (none) |

Each graded type wraps `TypeWire` with a 1-word grade header: `gradeWord = (qty << 2) | sec`, where `qty in {0=zero, 1=linear, 2=omega}` and `sec in {0=public, 1=secret}`.

### 6.3 `WExpr` Wire Tags (v2 `0..16` frozen, v3/v4/v5 `17..39`)

| Tag (`U64`) | Epoch | Constructor | Payload |
|---|---|---|---|
| `0..16` | v2 (frozen) | `lit`, `scalar`, `arrLen`, `arrElem`, `outWord`, `state`, `oldState`, `bvar`, `binOp`, `bit`, `setBit`, `clearBit`, `popcount`, `ite`, `letIn`, `sumRange`, `countRange` | Identical to v2 `encode_wexpr_wire` |
| `17` | v3 | `litI64` | `bits : U64` (two's complement) |
| `18` | v3 | `litRat` | `numBits : U64, den : U64` |
| `19` | v3 | `outLen` | `outIdx : U64` (dynamic output buffer length) |
| `20` | v3 | `outElem` | `outIdx : U64, idx : WExpr` |
| `21` | v3 | `fieldProj` | `base : WExpr, fieldIdx : U64` |
| `22` | v3 | `mapGet` | `map : WExpr, key : WExpr` |
| `23` | v3 | `mapHasKey` | `map : WExpr, key : WExpr` |
| `24` | v3 | `argmax` / `argmin` | `kind (0=max, 1=min), map : WExpr` |
| `25` | v3 | `absVal` | `inner : WExpr` |
| `26` | v3 | `clampVal` | `x, lo, hi : WExpr` |
| `27` | v3 | `enumCtor` | `variantTag : U64, argCount, args*` |
| `28` | v3 | `structCtor` | `fieldCount, fields*` |
| `29` | v3 | `sampleEntropy` | `kind (0=u64, 1=range), idx, [lo, hi]` |
| `30` | v3 | `probExpr` | `pred : WPred` (yields `Rat` in `[0, 1]`) |
| `31` | v3 | `expectedExpr` | `inner : WExpr` |
| `32` | v3 | `runProj` | `runIdx : U64, projKind : U64, argIdx : U64` |
| `33` | v3 | `doIntervene` | `runIdx : U64, targetVar : U64, val : WExpr` |
| `34` | v4 | `specBehaviorId` | `quotedSpec : WExpr` |
| `35` | v4 | `declassifyExpr` | `inner : WExpr, principalId : U64` |
| `36` | v3 | `fixedRaw` | `scale : U64, rawBits : U64` (`fixed_raw(n)`) |
| `37` | v4 | `bitNot` | `inner : WExpr` (unary `~`) |
| `38` | v4 | `newChan` | `elemType : TypeWire` (`new Chan<T>`) |
| `39` | v5 | `distOver` | `target : WExpr, rngCount : U64, rngs*` (`Dist(e over r1, ...)`) |

`ArithOp` wire tags `0..11` are frozen from v2; v3 adds `12 = signedAdd`, `13 = signedSub`, `14 = signedMul`, `15 = signedDiv`, `16 = signedMod`, `17 = fixedMul(scale)`, `18 = fixedDiv(scale)`, `19 = fixedScalarMul`, `20 = fixedScalarDiv`, `21 = ratAdd`, `22 = ratSub`, `23 = ratMul`, `24 = ratDiv`. `CmpOp` wire tags `0..5` are frozen; v3 adds `6..9` for signed `<`, `<=`, `>`, `>=` (`sLt`, `sLe`, `sGt`, `sGe`).

### 6.4 `WPred` Wire Tags (v2 `0..10` frozen, v3/v4/v5 `11..24`)

| Tag (`U64`) | Epoch | Constructor | Payload |
|---|---|---|---|
| `0..10` | v2 (frozen) | `tt`, `ff`, `cmp`, `not`, `and`, `or`, `imp`, `iff`, `forallR`, `existsR`, `letIn` | Identical to v2 `encode_wpred_wire` |
| `11` | v3 | `forallTwoRuns` | `body : WPred` (binds `run1`, `run2`) |
| `12` | v3 | `probBound` | `cmpOp, pred : WPred, num, den` |
| `13` | v3 | `distBound` | `kind (0=TV, 1=KL), d1, d2 : WExpr, epsNum, epsDen` |
| `14` | v4 | `inductiveCall` | `indId : U64, argCount, args*` |
| `15` | v4 | `frameOwns` | `buf : WExpr` |
| `16` | v4 | `frameRegion` | `base, len : WExpr` |
| `17` | v4 | `frameSep` | `p, q : WPred` (separating `*`) |
| `18` | v4 | `happensBefore` | `e1, e2 : WExpr` |
| `19` | v4 | `temporal` | `kind (0=always, 1=eventually, 2=until, 3=fair), args*` |
| `20` | v4 | `epistemic` | `kind (0=knows, 1=common), principalId, phi : WPred` |
| `21` | v4 | `satisfiesSpec` | `level : U64, specExpr, binExpr : WExpr` |
| `22` | v4 | `verifyCert` | `bidExpr, inpExpr, outExpr, certExpr : WExpr` |
| `23` | v4 | `incentive` | `kind (0=IC, 1=Nash, 2=Accountable), principalId, pred` |
| `24` | v4 | `quantTyped` | `isExists : U64, binderType : TypeWire, body : WPred` |

### 6.5 `DeployWire` Tags (`encode_deploy_wire` — Strictly Outside `BehaviorId`, Hashed Only into `DeployId`)

| Tag (`U64`) | Epoch | Clause | Payload Words |
|---|---|---|---|
| `0` | v2 | `budget steps <= BudgetExpr` | 5 words: `linNum, linDen, logMul, quadMul, constVal` |
| `1` | v2 | `budget effects <= maxEffects` | `maxEffects : U64` |
| `2` | v3 | `budget expected_steps <= BudgetExpr` | 5 words: `BudgetExpr` (plus `nLogNMul` if `n * log2(n)`) |
| `3` | v3 | `budget queries <= maxQueries` | `maxQueries : U64` |
| `4` | v3 | `budget len(delta) <= maxDeltaLen` | `maxDeltaLen : U64` |
| `5` | v3 | `target(targetId, optPairs*)` | `targetId` (`0=rv64im`, `1=rv64im_zbb`, `2=rv64imv`, `3=rv64ima_zkr`, `4=simt`, `5=dataflow`, `6=ising_pbit`, `7=cheri_rv64`, `8=rv64_priv`, `9=hybrid_ode`, `10=spiking`, `11=quantum`), `optCount, (keyHash, valWire)*` |
| `6` | v3 | `optimize` | `kind (0=minimize, 1=maximize, 2=pareto), goalCount, (dir, metricHash)*` |
| `7` | v3 | `critic` | `nameHash, datasetHash, minSamples, confNum, confDen, metricCount, metrics*` |
| `8` | v3 | `deploy_require` | `metricHash, cmpOp, thresholdWire, hasConf, confNum, confDen, hasUnder, underHash` |
| `9` | v3 | `telemetry` | `retention_ns, max_size_bytes, replay_mode, sink_kind, sink_arg_hash` |
| `10` | v4 | `deadline` (`within T unit`, `jitter <= T unit`) | `within_ns : U64, jitter_ns : U64` |
| `11` | v4 | `topology` | `nodes, replicaCount, replicas*, failureDomainWire, placementCount, placements*, transportCount, transports*, spatialWire` |
| `12` | v5 | `budget erased_bits <= maxErasedBits` | `maxErasedBits : U64` |
| `13` | v3 | `stream_within_steps` (`within B steps`) | 5 words: `BudgetExpr` — numeric per-chunk productivity step bound (strictly excluded from `encode_behavior_wire`!) |
| `14` | v4 | `relate_dir_budget` (`budget <dir>.steps <= BudgetExpr`) | `dirId (0=forward/encode, 1=inverse/decode), 5 words BudgetExpr` |

---

## 7. Strict `BehaviorId` vs. `DeployId` Separation Contract

- **Cryptographic hash function:** **SHA-256** (zero-dependency pure-Rust implementation in `tooling/wrela-spec/src/sha256.rs`; zero BLAKE3 anywhere in the repository).
- **Domain tags (`tooling/wrela-spec/src/canonical.rs`):**
  - v2 specs (no v3+ features): `BEHAVIOR_DOMAIN_TAG = "wrela.behavior.v2"`, `DEPLOY_DOMAIN_TAG = "wrela.deploy.v2"` (bit-for-bit preserved).
  - v3+ specs:
    - `BehaviorId = SHA-256("wrela.behavior.v3" || defaults_bytes || canonical_behavior || encode_behavior_wire(spec))`
    - `DeployId   = SHA-256("wrela.deploy.v3"   || BehaviorId     || canonical_deploy   || encode_deploy_wire(deploy))`
- **Canonical inclusion matrix:**

| Construct | Wire Stream | Included in `BehaviorId`? | Included in `DeployId`? |
|---|---|---|---|
| `wrela/defaults.wrela` bytes | `BehaviorId` prefix | **YES** | Indirectly (via `BehaviorId`) |
| Expanded `spec` / `machine` / `stream` / `relate` / `compose` / `crn` core AST | `encode_behavior_wire` | **YES** | Indirectly |
| `param`, `struct`, `enum`, `def`, `inductive`, `vocab` expanded definitions | `encode_behavior_wire` | **YES** | Indirectly |
| `linear`, `secret`/`public`, `declassify`, `persist_barrier`, `ode`, `hyper`, `hyperproperty`, `extern port`, `assume`, `recover`, `entropy`, `do(...)`, `roundtrip` | `encode_behavior_wire` | **YES** | Indirectly |
| `stream` finite-productivity existence flag (`productive = true`) | `encode_behavior_wire` | **YES** | Indirectly |
| Comments, whitespace, `label "..."` prose, `vocab` factoring boundaries | (stripped) | **NO** | **NO** |
| Numeric `within B steps` (`DeployWire` Tag `13`) | `encode_deploy_wire` | **NO** | **YES** |
| Numeric `budget steps` / `<dir>.steps` / `expected_steps` / `len(delta)` / `effects` / `queries` / `erased_bits` | `encode_deploy_wire` | **NO** | **YES** |
| `within T us`, `jitter <= T us` physical deadlines (`DeployWire` Tag `10`) | `encode_deploy_wire` | **NO** | **YES** |
| `optimize`, `critic`, held-out statistical gates, `deploy require` SLAs | `encode_deploy_wire` | **NO** | **YES** |
| `topology { nodes, replicas, failure_domains, placement, transport }` | `encode_deploy_wire` | **NO** | **YES** |
| `telemetry { retention, max_size, replays, sink }` | `encode_deploy_wire` | **NO** | **YES** |
| `target(...)` hardware backend selection (`DeployWire` Tag `5`) | `encode_deploy_wire` | **NO** | **YES** |

**Invariance law:** Editing, adding, or removing any `deploy` block, `budget` clause, or numeric `within B steps` bound (while preserving `productive = true`) MUST produce the **exact same `encode_behavior_wire` output and `BehaviorId`**, and MUST change `encode_deploy_wire` and `DeployId` whenever the normalized deployment constraints change.

---

## 8. Zoomable Controlled-English Audit Badges (`wrela check-spec`)

`wrela check-spec` renders a deterministic two-level Zoomable Controlled-English report:
- **Zoom Level 0 (Executive Contract):** 1-page summary grouped by `vocab` boundaries and evidence badges:
  - **`[PROVED]`** — Mathematically proved by 6-kernel verification (`ensure`, `invariant`, `hyper`, `hyperproperty`, `recover`, `ProductiveStream`, `InitReachableNonVacuous`, `ConstantTimeNI`, `ExactEffectOrder`, `AtomicRollback`, `LinearOwnership`).
  - **`[ASSUMED]`** — External-world assumptions declared on `extern port` boundaries (`assume` clauses). Listed prominently in the "External Trust Boundary" section so reviewers audit every non-proved assumption explicitly.
  - **`[CRITIC]`** — Empirical optimization goals, playtest/perceptual critics, and held-out statistical confidence gates declared in `deploy`. Never conflated with `[PROVED]` theorems.
- **Zoom Level 1 (Full Core Math):** Expands every `vocab`, `def`, and `protocol` inline to show the exact Core #1-#8 predicates, `BehaviorId`, and `DeployId`.
