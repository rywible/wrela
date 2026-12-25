# Wrela Frozen Surface Grammar, Typing, Lowering, and Wire-Tag Specification (v3 + v4 + v5)

This document is the authoritative, frozen specification extending Wrela v2's [wrela/GRAMMAR.md](../wrela/GRAMMAR.md) to cover all **v3**, **v4**, and **v5** surface syntax, static typing, Core IR lowering, canonical `U64` wire tags, Zoomable Controlled-English audit badges, and strict `BehaviorId` / `DeployId` separation defined in [docs/V3_PLUS_ROADMAP.md](V3_PLUS_ROADMAP.md).

**Backward compatibility invariant:** Every valid v2 `.wrela` file remains a valid v3/v4/v5 `.wrela` file with identical semantics, identical v2 wire tags (`0..2`), and conservative receipt lifting (`TotalCorrect_v2 -> TotalCorrect_v3`).

---

## 1. Design Principles

1. **Eight orthogonal Core primitives:** All surface constructs desugar cleanly into the 8 irreducible Core primitives in `Wrela/Semantics.lean`. No category-theory or PL-theory jargon appears in `.wrela` syntax or `wrela check-spec` audit output.
2. **Zero IEEE-754 floats, forever:** Floating-point literals (e.g., `3.14`), `NaN`, `-0.0`, and rounding-mode pragmas are lexically rejected. Exact math uses `U8`, `U64`, `I64`, `Fixed<scale>`, `Rat`, and error-bounded `Real +- eps`.
3. **Strict `BehaviorId` vs. `DeployId` separation:** Every `deploy` clause (`budget`, `expected_steps`, `queries`, `len(delta)`, `erased_bits`, `within`, `jitter`, `optimize`, `critic`, `topology`, `telemetry`, `target(...)`) affects **ONLY `DeployId`**, **NEVER `BehaviorId`**.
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

- **v2 keywords (preserved):** `spec`, `machine`, `compose`, `deploy`, `defaults`, `input`, `output`, `ensure`, `tie`, `budget`, `steps`, `effects`, `forall`, `exists`, `in`, `param`, `state`, `durable`, `ephemeral`, `invariant`, `effect`, `emit`, `on`, `require`, `pick`, `where`, `next`, `reply`, `reject`, `label`, `any`, `smallest_index`, `largest_index`, `smallest`, `largest`, `true`, `false`, `if`, `then`, `else`, `let`, `old`, `use`, `route`, `expose`, `as`, `max_hops`, `len`, `bit`, `set_bit`, `clear_bit`, `popcount`, `sum`, `count`, `min`, `max`, `log2`, `U64`, `Bool`, `Unit`, `Reject`, `Array`, `Bitset`, `Result`.
- **v3 keywords (Core #1, #3, #4, #6, #7, `vocab`, `deploy`):**
  - Types & data: `U8`, `I64`, `Bytes`, `Fixed`, `Rat`, `Real`, `Map`, `Set`, `Option`, `Dist`, `Entropy`, `struct`, `enum`, `def`, `stream`, `chunk`, `within`, `unbounded`, `abs`, `clamp`, `argmax`, `argmin`, `has_key`.
  - Secrecy & hyperproperties: `secret`, `public`, `declassify`, `hyper`, `constant_time`, `diff_private`.
  - External ports & libraries: `vocab`, `import`, `extern`, `port`, `event`, `assume`.
  - Probability & causality: `entropy`, `prob`, `expected`, `do`, `tv_distance`, `kl_divergence`, `sample_u64`, `sample_range`.
  - Deploy: `queries`, `expected_steps`, `optimize`, `minimize`, `maximize`, `pareto`, `critic`, `telemetry`, `target`, `with`, `confidence`, `under`, `retention`, `max_size`, `replays`, `sink`.
- **v4 keywords (Core #1, #2, #3, #4, #5, #8, distributed `deploy`):**
  - `inductive`, `case`, `relate`, `roundtrip`, `linear`, `owns`, `region`, `emp`, `disjoint`, `recover`, `protocol`, `role`, `phase`, `async`, `channel`, `Chan`, `spawn`, `new`, `principal`, `fault_model`, `at_most`, `of`, `faulty`, `happens_before`, `always`, `eventually`, `until`, `fair`, `accountable`, `utility`, `incentive_compatible`, `nash_equilibrium`, `refines`, `knows`, `common_knowledge`, `Spec`, `Cert`, `satisfies`, `verify_cert`, `spec_behavior_id`, `topology`, `nodes`, `replicas`, `failure_domains`, `placement`, `transport`, `jitter`, `coord`, `neighborhood`, `max_wire_length`.
- **v5 keywords (reversibility, CRN swarms, bare-metal/exotic targets):**
  - `erased_bits`, `Bag`, `crn`, `population`, `rule`, `rate`.
- **Contextual keywords:** `ok` (inside `reply ok(...)`), `delta` (identifier conventionally denoting stream delta chunk), `exact` / `canonical` (inside `roundtrip`), `on_divergence_or_reject` / `on_reject` / `all` / `none` (inside `telemetry.replays`), `local_ring` / `otlp` / `wrela_collector` (inside `telemetry.sink`).

### Operators and Delimiters

- **v2 operators (preserved):** `..`, `<=`, `>=`, `==`, `!=`, `<->`, `->`, `&&`, `||`, `<<`, `>>`, `!`, `<`, `>`, `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `=`, `:`, `,`, `.`, `{`, `}`, `(`, `)`, `[`, `]`.
- **v3/v4/v5 operators:**
  - `+-` : ASCII surface token for mathematical `±` in error-bounded reals (`Real +- eps`).
  - `::` : Enum variant path separator (`PgCommitOutcome::Committed`).
  - `=>` : Protocol phase transition arrow (`phase_a => phase_b`) and `match` arm arrow.
  - `;`  : Optional statement/clause separator inside single-line blocks.

---

## 3. Unified Surface Grammar (EBNF)

Every production below is LL(2)-unambiguous and strictly extends v2's EBNF.

```ebnf
file             ::= top_item+

top_item         ::= import_decl
                   | vocab_block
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
                   | deploy_block

(* --- Imports & Composable Domain Vocabularies (v3) --- *)

import_decl      ::= "import" IDENT ("as" IDENT)?

vocab_block      ::= "vocab" IDENT "{" vocab_item* "}"
vocab_item       ::= struct_decl
                   | enum_decl
                   | def_decl
                   | inductive_decl
                   | extern_decl
                   | assume_clause
                   | invariant_cl
                   | label_clause

use_vocab_clause ::= "use" "vocab" IDENT ("as" IDENT)?

(* --- Core #1: Algebraic Data Types, Reusable Defs, Inductive Predicates --- *)

struct_decl      ::= "struct" IDENT "{" field_decl (","? field_decl)* "}"
field_decl       ::= IDENT ":" graded_type

enum_decl        ::= "enum" IDENT "{" variant_decl (","? variant_decl)* "}"
variant_decl     ::= IDENT ("(" type_list ")")?
type_list        ::= graded_type ("," graded_type)*

def_decl         ::= "def" IDENT "(" param_list? ")" "->" graded_type "=" expr

inductive_decl   ::= "inductive" IDENT "(" param_list? ")" "{" inductive_rule+ "}"
inductive_rule   ::= "case" IDENT ":" expr

(* --- Core #1: Pure Spec (v2 + v3/v4 extensions) --- *)

pure_spec        ::= "spec" IDENT "{" pure_item* "}"
pure_item        ::= use_vocab_clause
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

input_decl       ::= "input" IDENT ":" graded_type
output_decl      ::= "output" IDENT ":" graded_type
entropy_decl     ::= "entropy" IDENT ":" "Entropy" ("[" dim_expr "]")?
require_clause   ::= "require" expr
ensure_clause    ::= "ensure" expr
tie_clause       ::= "tie" ("any" | "smallest_index" | "largest_index")
label_clause     ::= "label" STRING

(* --- Core #2: Symmetric Bidirectional Relations (v4) --- *)

relate_spec      ::= "relate" IDENT "(" IDENT ":" graded_type "," IDENT ":" graded_type ")" "{" relate_item* "}"
relate_item      ::= use_vocab_clause
                   | require_clause
                   | ensure_clause
                   | "roundtrip" ("exact" | "canonical")?
                   | hyper_clause
                   | budget_clause
                   | label_clause

(* --- Core #1: Productive Coinductive Streams (v3) --- *)

stream_spec      ::= "stream" IDENT "{" stream_item* "}"
stream_item      ::= use_vocab_clause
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
                   | budget_clause
                   | label_clause

stream_chunk     ::= "on" "chunk" "(" param_list? ")" "->" graded_type "{" chunk_stmt* "}"
chunk_stmt       ::= "require" expr
                   | "let" IDENT "=" expr
                   | "next" lvalue "=" expr
                   | "ensure" expr
                   | "emit" IDENT "(" expr_list? ")"
                   | "reply" expr
                   | label_clause

within_steps_cl  ::= "within" (budget_expr | "unbounded") "steps"

(* --- Core #4: Stateful Reactive Machines, Extern Ports, Self-Stabilization --- *)

machine_spec     ::= "machine" IDENT "{" machine_item* "}"
machine_item     ::= use_vocab_clause
                   | param_decl
                   | state_decl
                   | entropy_decl
                   | effect_decl
                   | extern_decl
                   | assume_clause
                   | recover_clause
                   | invariant_cl
                   | hyper_clause
                   | on_handler
                   | budget_clause
                   | label_clause

param_decl       ::= "param" IDENT ":" ("U64" | "I64") "=" signed_int
signed_int       ::= "-"? INT
state_decl       ::= "state" ("durable" | "ephemeral") IDENT ":" graded_type ("=" expr)?
effect_decl      ::= "effect" IDENT "(" param_list? ")"
extern_decl      ::= "extern" "port" IDENT "{" extern_item* "}"
extern_item      ::= effect_decl
                   | event_decl
                   | assume_clause
                   | label_clause
event_decl       ::= "event" IDENT "(" param_list? ")"
assume_clause    ::= "assume" (STRING ":")? expr
recover_clause   ::= "recover" "within" INT "steps"
invariant_cl     ::= "invariant" expr

on_handler       ::= "on" IDENT "(" param_list? ")" "->" "Result" "<" graded_type "," "Reject" ">" "{" handler_stmt* "}"
param_list       ::= IDENT ":" graded_type ("," IDENT ":" graded_type)*

handler_stmt     ::= "require" expr
                   | "let" IDENT "=" expr
                   | "pick" IDENT "in" expr ".." expr "where" expr ("tie" ("any" | "smallest" | "largest"))?
                   | "declassify" expr ("to" IDENT)? ("when" expr)?
                   | "next" lvalue "=" expr
                   | "emit" IDENT "(" expr_list? ")"
                   | "if" expr "{" handler_stmt* "}" ("else" "{" handler_stmt* "}")?
                   | "reply" ("ok" "(" expr? ")" | "reject")
                   | label_clause

lvalue           ::= IDENT ("." IDENT | "[" expr "]")*
expr_list        ::= expr ("," expr)*

(* --- Core #4: Multiparty Protocol Surface Sugar (v4) --- *)

protocol_block   ::= "protocol" IDENT "{" protocol_item* "}"
protocol_item    ::= "role" IDENT
                   | "phase" IDENT "{" protocol_step* "}"
                   | invariant_cl
                   | label_clause
protocol_step    ::= IDENT "->" IDENT ":" IDENT "(" param_list? ")" ("=>" IDENT)?

(* --- Core #5: Dynamic Composable Actors & Distributed Traces (v2 + v4) --- *)

compose_spec     ::= "async"? "compose" IDENT "{" compose_item* "}"
compose_item     ::= use_vocab_clause
                   | "use" IDENT ":" IDENT
                   | "principal" IDENT
                   | "channel" IDENT ":" "async"? "Chan" "<" graded_type ">" chan_mode*
                   | "new" IDENT ":" "Chan" "<" graded_type ">"
                   | "spawn" IDENT ":" IDENT "(" expr_list? ")"
                   | "fault_model" ("crash_stop" | "crash_recovery" | "partial_synchrony")
                   | "at_most" INT "of" INT "faulty"
                   | "route" IDENT "." IDENT "(" ident_list? ")" "->" IDENT "." IDENT "(" ident_list? ")"
                   | "expose" "on" IDENT "(" param_list? ")" "->" IDENT "." IDENT "(" ident_list? ")"
                   | "expose" "effect" IDENT "." IDENT ("as" IDENT)?
                   | "utility" IDENT "=" expr
                   | "ensure" "incentive_compatible" "(" IDENT ")"
                   | "ensure" "nash_equilibrium"
                   | "ensure" "accountable" "(" IDENT "," expr ")"
                   | "refines" IDENT
                   | invariant_cl
                   | hyper_clause
                   | "max_hops" INT
                   | budget_clause
                   | label_clause

chan_mode        ::= "lossy" | "duplicating" | "reordering" | "reliable"
ident_list       ::= IDENT ("," IDENT)*

(* --- Core #6: Multi-Run Hyperproperties (v3) --- *)

hyper_clause     ::= "hyper" STRING? "forall" IDENT "," IDENT ":" expr
                   | "hyper" STRING? "constant_time"
                   | "hyper" STRING? "diff_private" "(" rat_expr ")"

(* --- Core #7: Anonymous Multiset / CRN Swarm Compute (v5) --- *)

crn_spec         ::= "crn" IDENT "{" crn_item* "}"
crn_item         ::= enum_decl
                   | "population" IDENT ":" "Bag" "<" IDENT ">" "[" dim_expr "]"
                   | "rule" IDENT ":" multiset_pat "->" multiset_pat "rate" rat_expr
                   | invariant_cl
                   | ensure_clause
                   | budget_clause
                   | label_clause
multiset_pat     ::= IDENT ("+" IDENT)*

(* --- Strictly Deploy-Only Block (Zero Effect on BehaviorId) --- *)

deploy_block     ::= "deploy" IDENT "{" deploy_item* "}"
deploy_item      ::= budget_clause
                   | deadline_clause
                   | target_clause
                   | optimize_clause
                   | critic_block
                   | deploy_req_cl
                   | topology_block
                   | telemetry_block
                   | label_clause

budget_clause    ::= "budget" "steps" "<=" budget_expr
                   | "budget" "expected_steps" "<=" budget_expr
                   | "budget" "len" "(" IDENT ")" "<=" INT
                   | "budget" "effects" "<=" INT
                   | "budget" "queries" "<=" INT
                   | "budget" "erased_bits" "<=" INT

deadline_clause  ::= "within" INT DURATION_UNIT
                   | "jitter" "<=" INT DURATION_UNIT

target_clause    ::= "target" "(" target_name ("," target_opt)* ")"
target_name      ::= "rv64im"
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
target_opt       ::= IDENT "=" (IDENT | signed_int | "true" | "false" | duration_lit | size_lit | STRING)

optimize_clause  ::= "optimize" opt_goal
                   | "optimize" "pareto" "(" opt_goal ("," opt_goal)* ")"
opt_goal         ::= ("minimize" | "maximize") IDENT

critic_block     ::= "critic" IDENT "{" critic_item* "}"
critic_item      ::= "dataset" "=" STRING
                   | "min_samples" "=" INT
                   | "confidence" ">=" rat_expr
                   | "metric" IDENT "=" expr
                   | label_clause

deploy_req_cl    ::= "require" deploy_metric_expr ("with" "confidence" ">=" rat_expr)? ("under" IDENT)?
deploy_metric_expr ::= IDENT ("<=" | ">=" | "<" | ">" | "==") (duration_lit | size_lit | rat_expr | signed_int)

topology_block   ::= "topology" "{" topology_item* "}"
topology_item    ::= "nodes" "=" INT
                   | "replicas" "=" "{" replica_entry ("," replica_entry)* "}"
                   | "failure_domains" "=" IDENT ("(" target_opt ("," target_opt)* ")")?
                   | "placement" "{" placement_entry* "}"
                   | "transport" "{" transport_entry* "}"
                   | "coord" "=" "(" INT "," INT ")"
                   | "neighborhood" "(" INT ")"
                   | "max_wire_length" "=" INT
replica_entry    ::= IDENT ":" INT
placement_entry  ::= IDENT "->" target_clause
transport_entry  ::= IDENT "->" IDENT ("(" target_opt ("," target_opt)* ")")?

telemetry_block  ::= "telemetry" "{" telemetry_item* "}"
telemetry_item   ::= "retention" "=" duration_lit
                   | "max_size" "=" size_lit
                   | "replays" "=" ("on_divergence_or_reject" | "on_reject" | "all" | "none")
                   | "sink" "=" ("local_ring" | "otlp" | "wrela_collector") ("(" STRING ")")?

duration_lit     ::= INT DURATION_UNIT
size_lit         ::= INT SIZE_UNIT
rat_expr         ::= signed_int ("/" INT)?

(* --- Graded Types & Expressions --- *)

graded_type      ::= "linear"? type_expr ("secret" | "public")?

type_expr        ::= "U8"
                   | "U64"
                   | "I64"
                   | "Bool"
                   | "Unit"
                   | "Rat"
                   | "Real" ("+-" rat_expr)?
                   | "Fixed" "<" INT ">"
                   | "Bytes" ("[" dim_expr (".." dim_expr)? "]")?
                   | "Array" "<" graded_type ">" "[" dim_expr (".." dim_expr)? "]"
                   | "Bitset" "<" dim_expr ">"
                   | "Map" "<" graded_type "," graded_type ">" ("[" dim_expr "]")?
                   | "Set" "<" graded_type ">" ("[" dim_expr "]")?
                   | "Option" "<" graded_type ">"
                   | "Result" "<" graded_type "," graded_type ">"
                   | "Dist" "<" graded_type ">"
                   | "Bag" "<" IDENT ">" ("[" dim_expr "]")?
                   | "Chan" "<" graded_type ">"
                   | "Spec" ("<" INT ">")?
                   | "Cert"
                   | IDENT

dim_expr         ::= INT | IDENT

budget_expr      ::= budget_term ("+" budget_term)*
budget_term      ::= INT ("/" INT)? "*" "len" "(" IDENT ")" ("*" "len" "(" IDENT ")")?
                   | INT "*" "log2" "(" "len" "(" IDENT ")" ")"
                   | INT

expr             ::= iff_expr
iff_expr         ::= imp_expr ("<->" imp_expr)*
imp_expr         ::= or_expr ("->" or_expr)*
or_expr          ::= and_expr ("||" and_expr)*
and_expr         ::= sep_expr ("&&" sep_expr)*
sep_expr         ::= cmp_expr
                   | frame_atom ("*" frame_atom)+
frame_atom       ::= "owns" "(" expr ")"
                   | "region" "(" expr "," expr ")"
                   | "emp"
                   | "disjoint" "(" expr "," expr ")"
cmp_expr         ::= bitor_expr (("==" | "!=" | "<=" | ">=" | "<" | ">") bitor_expr)?
bitor_expr       ::= bitxor_expr ("|" bitxor_expr)*
bitxor_expr      ::= bitand_expr ("^" bitand_expr)*
bitand_expr      ::= shift_expr ("&" shift_expr)*
shift_expr       ::= add_expr (("<<" | ">>") add_expr)*
add_expr         ::= mul_expr (("+" | "-") mul_expr)*
mul_expr         ::= unary_expr (("*" | "/" | "%") unary_expr)*
unary_expr       ::= "!" unary_expr
                   | "-" unary_expr
                   | "forall" IDENT "," IDENT ":" expr
                   | "forall" IDENT "in" expr ".." expr ":" expr
                   | "exists" IDENT "in" expr ".." expr ":" expr
                   | "if" expr "then" expr "else" expr
                   | "let" IDENT "=" expr "in" expr
                   | primary_expr

primary_expr     ::= INT
                   | "true" | "false"
                   | "(" ")"
                   | "[" expr_list? "]"
                   | "len" "(" expr ")"
                   | "old" "(" lvalue ")"
                   | "bit" "(" expr "," expr ")"
                   | "set_bit" "(" expr "," expr ")"
                   | "clear_bit" "(" expr "," expr ")"
                   | "popcount" "(" expr ")"
                   | "min" "(" expr "," expr ")"
                   | "max" "(" expr "," expr ")"
                   | "abs" "(" expr ")"
                   | "clamp" "(" expr "," expr "," expr ")"
                   | "argmax" "(" expr ")"
                   | "argmin" "(" expr ")"
                   | "has_key" "(" expr "," expr ")"
                   | "sum" "(" lvalue ")"
                   | "sum" "(" IDENT "in" expr ".." expr ":" expr ")"
                   | "count" "(" IDENT "in" expr ".." expr ":" expr ")"
                   | "prob" "(" expr ")"
                   | "expected" "(" expr ")"
                   | "tv_distance" "(" expr "," expr ")"
                   | "kl_divergence" "(" expr "," expr ")"
                   | "sample_u64" "(" expr "," expr ")"
                   | "sample_range" "(" expr "," expr "," expr "," expr ")"
                   | "do" "(" IDENT "," IDENT "=" expr ")"
                   | "do" "(" IDENT "=" expr ")"
                   | "happens_before" "(" expr "," expr ")"
                   | "always" "(" expr ")"
                   | "eventually" "(" expr ")"
                   | "until" "(" expr "," expr ")"
                   | "fair" "(" expr ")"
                   | "knows" "(" IDENT "," expr ")"
                   | "common_knowledge" "(" expr ")"
                   | "satisfies" "(" expr "," expr ")"
                   | "verify_cert" "(" expr "," expr "," expr "," expr ")"
                   | "spec_behavior_id" "(" expr ")"
                   | frame_atom
                   | IDENT "::" IDENT ("(" expr_list? ")")?
                   | IDENT "{" struct_init_list? "}"
                   | IDENT "(" expr_list? ")"
                   | postfix_expr
                   | "(" expr ")"

struct_init_list ::= IDENT ":" expr ("," IDENT ":" expr)*
postfix_expr     ::= IDENT ("." IDENT | "[" expr "]")*
```

### Key LL(2) Disambiguation Rules

1. **2-run vs. bounded `forall`:** After `forall IDENT`, `,` unambiguously selects 2-run hyperproperty quantification (`forall run1, run2: expr`); `in` unambiguously selects bounded integer quantification (`forall i in lo..hi: expr`).
2. **Disjoint `*` vs. arithmetic `*`:** Separating conjunction `P * Q` is syntactically restricted to `frame_atom` operands (`owns(...)`, `region(...)`, `emp`, `disjoint(...)`), which have type `FramePred`. Arithmetic `*` applies only to numeric `mul_expr` operands (`U8`, `U64`, `I64`, `Fixed<S>`, `Rat`, `Real`). Zero shift/reduce conflict exists.
3. **Counterfactual vs. interventional `do(...)`:** `do(run1, var = val)` (2 arguments: run identifier + assignment) constructs the twin-run counterfactual of `run1` with `var` overridden to `val` while holding `run1.exogenous` fixed; `do(var = val)` (1 assignment) denotes surgical intervention in structural equations.
4. **Vocab import vs. compose child:** Inside `compose`, `use vocab Name` starts with keyword `vocab`, whereas `use alias : Machine` has `IDENT ":"`.

---

## 4. Typing, Graded Ownership, and Static Validation Rules

### 4.1 Exact Float-Free Arithmetic

| Type | Mathematical Domain | Division / Overflow Semantics |
|---|---|---|
| `U8` | `BitVec 8` (`0..255`) | Modular `+`, `-`, `*`; total unsigned `/` (`x / 0 = 0`), `%` (`x % 0 = x`) |
| `U64` | `BitVec 64` | Identical to v2 |
| `I64` | Signed two's complement `BitVec 64` | Signed comparisons; checked no-silent-overflow unless wrapping explicitly declared; total signed `/` (`x / 0 = 0`) |
| `Fixed<S>` | Scaled `I64` denoting `v / S` (`S >= 1`) | Addition/subtraction require equal scale `S`; multiplication rescales by `/ S` (exact integer truncation toward zero); zero floats |
| `Rat` | Exact mathematical `Q` (`num / den`, `den > 0`) | Exact rational arithmetic; lowered via cross-multiplied integer inequalities |
| `Real +- eps` | Mathematical `R` with rational error bound `eps > 0` | Desugars to exact `Real` value `r` paired with `abs(out - r) <= eps` |

### 4.2 Dynamic Output Buffers (`Bytes` & Variable-Length `Array<T>`)

- `Bytes` is an alias for `Array<U8>[0..MAX_BYTES]` (`MAX_BYTES = 4096` default in v3; parameterized frames allow larger bounds in v4).
- When `output out : Bytes[min..max]` or `output out : Array<T>[min..max]` has `min < max`, the output buffer is **dynamically sized**:
  - ABI contract: output register `x10` (or `OUT_BASE[0]` header word) carries the emitted byte/element length `out_len` (`min <= out_len <= max`), and `OUT_BASE[8..8 + out_len * elem_size]` carries the payload bytes.
  - All bytes past `out_len` are ignored by `BehaviorId` semantics and zero-scrubbed by `wrela serve`.

### 4.3 Graded Semiring: Ownership (`linear`) and Secrecy (`secret` / `public`)

Every binding has a pair `(qty, sec)` where `qty in {0, 1, omega}` and `sec in {public, secret}` (`public < secret`):

1. **Linearity (`linear T`, `qty = 1`):**
   - A `linear T` value MUST be consumed **exactly once** on every accepting path (passed to `next`, `emit`, `reply`, or destructured).
   - Double-use (`qty > 1`) or silent drop (`qty = 0`) is a static type error (`LinearUseViolation`).
   - On `reject`, atomic rollback restores pre-call linear ownership.
2. **Secrecy (`secret` vs. `public`):**
   - Taint propagation: any expression referencing a `secret` binding has grade `secret`.
   - Assignment to a `public` state field, `public` `reply`, `public` `emit` argument, or branching condition of `if` / `require` without an enclosing `declassify` is rejected statically (`SecretLeakViolation`) **and** semantically by 2-run `ConstantTimeNI`.
   - `declassify e` explicitly lowers the grade of `e` to `public` at that exact program point and records `e` in `run.declassified` so 2-run non-interference permits runs that agree on `public_inputs` and `declassified` terms to agree on `public_outputs`.
   - `wrela serve` and `wrela obs` automatically scrub every `secret`-graded field before writing any telemetry or replay byte.
3. **Disjoint separation (`owns(a) * owns(b)`):**
   - Lowers to pairwise non-overlapping address intervals in `RelocatableFrame` (`a.end <= b.base || b.end <= a.base`).

### 4.4 Core #1 Productivity (`stream`) and `within B steps`

- Every `stream` block MUST declare a finite, strictly positive per-chunk productivity bound `within <budget_expr> steps` (evaluating to `> 0` for all valid input chunk lengths).
- `within unbounded steps` or `within 0 steps` (or an omitted productivity bound) is unconditionally rejected (`NonProductiveStream`).
- A `deploy` block for a `stream` may declare a tighter hardware budget `budget steps <= B'` (validated `B' <= B` across the input domain) and `budget len(delta) <= D` without triggering a dual-budget error.
- Constitutional obligation `ProductiveStream`: for every reachable stream state `s` and every valid input chunk `delta`, the implementation produces `(next_s, out)` in `<= B(len(delta))` steps forever.

### 4.5 Core #4 `extern` / `assume`, `init`-Reachable `NonVacuous`, and `SpecImpossible`

1. **`extern` ports and `[ASSUMED]` boundaries:**
   - `assume` clauses may constrain ONLY inbound `event` sequences, external fault/outcome values (`PgCommitOutcome`), and external delivery relations (e.g., at-least-once redelivery).
   - `assume` clauses may NEVER directly assert internal machine `state` invariants or discharge `NonVacuous`.
2. **v3 `init`-reachable `NonVacuous` (blocking Garden-of-Eden cheats):**
   - Strengthens v2's `machineSpecNonVacuous` / `composeSpecNonVacuous`: for EVERY `on` handler `h`, the `NonVacuous` witness MUST exhibit a concrete finite trace `[step_1, ..., step_k]` starting from the machine's declared `init` state (all `state` initializers, default `0`/`false`/`empty`) such that:
     - every intermediate step is a valid accepting transition preserving all `invariant`s, and
     - in the resulting reachable state `s_reach`, handler `h` has an accepting call (`status = 0`), a rejecting call (`status = 1`) whenever `h` is guarded by `require`/`pick`, and a forbidden output.
   - Any handler whose guard is satisfied ONLY by an unreachable state (e.g., `cas_seed/cheats/v3/garden_of_eden.wrela`) fails `InitReachableNonVacuous`.
3. **CAS Refutation Proofs (`SpecImpossible`):**
   - `wrela refute` admits a 6-kernel-verified proof of `SpecImpossible spec := exists inp, domain spec inp /\ forall out, not (valid spec inp out)` (or unreachable-handler refutation for machines).
   - `wrela lint-spec` runs Z3/Bitwuzla ephemerally in `.scratch/` to extract minimal conflicting clause subsets (*unsat cores*) and emit Lean witnesses checked by the trusted core.

### 4.6 Core #8 Stratified Reflection (`Spec<L>`)

- Every spec has a static reflection level `L : Nat` (default `0`).
- `Spec<L>` holds canonical `encode_spec_wire` bytes of a spec at level `<= L`.
- Calling `satisfies(s, bin)` inside a spec at level `M` requires `s : Spec<L>` with `L < M` (strict inequality). Self-referential `L >= M` is statically rejected (`StratificationViolation`), ruling out Gödel/Tarski paradoxes by construction.

---

## 5. Lowering to the 8 Core Primitives (`Wrela/Semantics.lean`)

| Surface Feature | Lowering / Desugaring Target | New Core Primitive? |
|---|---|---|
| `vocab Name` + `use vocab Name` | Deterministic alpha-renamed inlining of `struct`, `enum`, `def`, `extern`, `assume` into consuming spec before `BehaviorId` hashing | No (macro expansion) |
| `def f(x) = e` | Hygienic non-recursive substitution (bounded call DAG validated acyclic) | No |
| `Fixed<S>` | `I64` scaled arithmetic (`mul` -> `(a * b) / S`, comparisons exact on `I64`) | No (Core #1) |
| `Real +- eps` | Exact `Real` term + `abs(out - exact) <= eps` predicate | No (Core #1) |
| `struct` / `enum` | Flattened tuple / tagged-union words in Core #1 data layout | Core #1 |
| `Bytes[min..max]` | `Array<U8>[min..max]` with dynamic length word in ABI | Core #1 |
| `Set<K>[cap]` | `Map<K, Bool>[cap]` (or `Bitset<cap>` when `K = U64` and `cap <= 64`) | No (Core #1) |
| `argmax(m)` / `argmin(m)` | Total smallest-key extremum (`0` on empty map) | No (Core #1) |
| `stream` + `within B steps` | Coinductive `StreamSpecDef` with per-chunk `TotalCorrect` + step bound `B(len(delta))` | Core #1 |
| `relate R(a, b)` | Symmetric `RelateSpecDef` generating paired forward/inverse obligations + round-trip theorem | Core #2 |
| `linear T`, `secret`/`public`, `*` | Graded binder annotations `(qty, sec)` + `FramePred` disjointness on `RelocatableFrame` | Core #3 |
| `extern` / `assume` | Typed `EffectDecl` + inbound `EventDecl` + `EnvAssumption` trace predicate (`[ASSUMED]`) | Core #4 |
| `recover within K steps` | Self-stabilization obligation `forall s_any, exists trace_len <= K, inv (run trace s_any)` | Core #4 |
| `protocol P` | `machine P` with `state durable phase : P_Phase`, transition `require`s, and deadlock-freedom `invariant` | No (sugar for Core #4) |
| `async compose` / `spawn` / `new` / `at_most f` / `principal` / `utility` | `AsyncComposeDef` with causal trace order (`happens_before`), fault model, and UC `refines` | Core #5 |
| `hyper forall run1, run2` / `constant_time` / `declassify` | `HyperPred` quantified over paired executions `(run1, run2)` modulo `declassified` | Core #6 |
| `entropy` / `prob` / `expected` / `do(...)` / `crn` | Pure deterministic `(input, entropy_tape)` measure + Pearl structural override `do` + `Bag` multiset transition | Core #7 |
| `Spec<L>` / `satisfies` / `verify_cert` | Stratified quoted `encode_spec_wire` bytes + certificate verification predicate | Core #8 |

### Conservative Lifting (`Wrela/Constitution/Lift.lean`)

Every v2 `WrelaSpec` (`pure`, `machine`, `compose`) embeds injectively into v3 `WrelaSpecV3` via `liftV2 : WrelaSpec -> WrelaSpecV3` with a single proved theorem:

```lean
theorem totalCorrect_lift_v2 (s : WrelaSpec) (prog : List U32) (cb : CostBound) :
    TotalCorrect s prog cb -> TotalCorrectV3 (liftV2 s) prog cb
```

Prior v2 `.cas/` receipts remain valid forever without re-proving v2 binaries.

---

## 6. Canonical Wire-Tag Specification (`encode_spec_wire`)

Wrela encodes every lowered spec as a canonical tag-length-value `U64` word stream (`encode_spec_wire` in `crates/wrela-spec/src/lean_emit.rs` <-> `decodeSpecWire` in `Wrela/Constitution/`). All v2 tags are **frozen verbatim**; v3/v4/v5 tags are strictly additive and non-overlapping.

### 6.1 Top-Level `WrelaSpec` Tags

| Tag (`U64`) | Epoch | Constructor | Payload Summary |
|---|---|---|---|
| `0` | v2 (frozen) | `WrelaSpec.pure` | v2 `PureSpecDef` |
| `1` | v2 (frozen) | `WrelaSpec.machine` | v2 `MachineSpecDef` |
| `2` | v2 (frozen) | `WrelaSpec.compose` | v2 `ComposeSpecDef` |
| `3` | v3 | `WrelaSpec.pureV3` | Graded inputs/outputs, dynamic buffers, `entropy`, `hyper`, `requires`, `ensures`, `tie`, `budget` |
| `4` | v3 | `WrelaSpec.machineV3` | Graded fields, `extern`/`assume`, `recover`, `hyper`, `declassify`, handlers, `budget` |
| `5` | v3 | `WrelaSpec.stream` | Productive coinductive `StreamSpecDef` (state, chunk input/output, `within` bound, `budget`) |
| `6` | v4 | `WrelaSpec.relate` | Bidirectional `RelateSpecDef` (`lhsType`, `rhsType`, `roundtripMode`, `requires`, `ensures`) |
| `7` | v4 | `WrelaSpec.asyncCompose` | Dynamic `AsyncComposeDef` (children, principals, channels, fault model, `at_most f of N`, routes, UC `refines`, temporal/game invariants) |
| `8` | v5 | `WrelaSpec.crn` | Multiset `CrnSpecDef` (state enum, `Bag` cap, reactions + rational rates, invariants) |

### 6.2 Type Descriptor Wire Tags (`TypeWire`, v3+)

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
| `11` | v3 | `Struct` | `fieldCount, fieldType_0 .. fieldType_{k-1}` |
| `12` | v3 | `Enum` | `variantCount, (arity_i, payloadTypes_i)*` |
| `13` | v3 | `Option<T>` | `innerType` |
| `14` | v3 | `Dist<T>` | `innerType` |
| `15` | v4 | `Chan<T>` | `innerType` |
| `16` | v4 | `Spec<L>` | `level : U64` |
| `17` | v4 | `Cert` | (none) |
| `18` | v5 | `Bag<S>[cap]` | `stateCount, cap` |

Each graded type wraps `TypeWire` with a 1-word grade header: `gradeWord = (qty << 2) | sec`, where `qty in {0=zero, 1=linear, 2=omega}` and `sec in {0=public, 1=secret}`.

### 6.3 `WExpr` Wire Tags (v2 `0..16` frozen, v3/v4/v5 `17..35`)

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

`ArithOp` wire tags `0..11` are frozen from v2; v3 adds `12 = signedAdd`, `13 = signedSub`, `14 = signedMul`, `15 = signedDiv`, `16 = signedMod`, `17 = fixedMul(scale)`, `18 = ratAdd`, `19 = ratSub`, `20 = ratMul`, `21 = ratDiv`. `CmpOp` wire tags `0..5` are frozen; v3 adds `6..9` for signed `<`, `<=`, `>`, `>=` (`sLt`, `sLe`, `sGt`, `sGe`).

### 6.4 `WPred` Wire Tags (v2 `0..10` frozen, v3/v4/v5 `11..25`)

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

### 6.5 `DeployWire` Tags (Strictly Outside `BehaviorId`, Hashed Only into `DeployId`)

| Tag (`U64`) | Epoch | Clause |
|---|---|---|
| `0` | v2 | `budget steps <= BudgetExpr` (5 words: `linNum, linDen, logMul, quadMul, constVal`) |
| `1` | v2 | `budget effects <= maxEffects` |
| `2` | v3 | `budget expected_steps <= BudgetExpr` |
| `3` | v3 | `budget queries <= maxQueries` |
| `4` | v3 | `budget len(delta) <= maxDeltaLen` |
| `5` | v3 | `target(targetId, optPairs*)` (`targetId`: `0=rv64im`, `1=rv64im_zbb`, `2=rv64imv`, `3=rv64ima_zkr`, `4=simt`, `5=dataflow`, `6=ising_pbit`, `7=cheri_rv64`, `8=rv64_priv`, `9=hybrid_ode`, `10=spiking`, `11=quantum`) |
| `6` | v3 | `optimize` (`0=minimize`, `1=maximize`, `2=pareto`, metric names) |
| `7` | v3 | `critic` (name, dataset, `min_samples`, confidence `num/den`) |
| `8` | v3 | `deploy_require` (metric, cmp, threshold, optional confidence, optional fault condition) |
| `9` | v3 | `telemetry` (`retention_ns`, `max_size_bytes`, `replay_mode`, `sink_kind`) |
| `10` | v4 | `deadline` (`within_ns`, `jitter_ns`) |
| `11` | v4 | `topology` (`nodes`, `replicas`, `failure_domains`, `placement`, `transport`, spatial locality) |
| `12` | v5 | `budget erased_bits <= maxErasedBits` |

---

## 7. Strict `BehaviorId` vs. `DeployId` Separation Contract

- **Domain tags:**
  - v2 specs (no v3+ features): `BEHAVIOR_DOMAIN_TAG = "wrela.behavior.v2"`, `DEPLOY_DOMAIN_TAG = "wrela.deploy.v2"` (bit-for-bit preserved).
  - v3+ specs: `BEHAVIOR_DOMAIN_TAG = "wrela.behavior.v3"`, `DEPLOY_DOMAIN_TAG = "wrela.deploy.v3"`.
- **Canonical inclusion matrix:**

| Construct | Included in `BehaviorId`? | Included in `DeployId`? |
|---|---|---|
| `wrela/defaults.wrela` bytes | **YES** | Indirectly (via `BehaviorId`) |
| Expanded `spec` / `machine` / `stream` / `relate` / `compose` / `crn` core AST | **YES** | Indirectly |
| `struct`, `enum`, `def`, `inductive`, `vocab` expanded definitions | **YES** | Indirectly |
| `linear`, `secret`/`public`, `declassify`, `hyper`, `extern`, `assume`, `recover`, `entropy`, `do(...)` | **YES** | Indirectly |
| `stream` finite-productivity existence flag (`productive = true`) | **YES** | Indirectly |
| Comments, whitespace, `label "..."` prose, `vocab` factoring boundaries | **NO** | **NO** |
| Numeric `within B steps` / `budget steps` / `expected_steps` / `len(delta)` / `effects` / `queries` / `erased_bits` | **NO** | **YES** |
| `within T us`, `jitter <= T us` physical deadlines | **NO** | **YES** |
| `optimize`, `critic`, held-out statistical gates, `deploy require` SLAs | **NO** | **YES** |
| `topology { nodes, replicas, failure_domains, placement, transport }` | **NO** | **YES** |
| `telemetry { retention, max_size, replays, sink }` | **NO** | **YES** |
| `target(...)` hardware backend selection | **NO** | **YES** |

**Invariance law:** Editing, adding, or removing any `deploy` block or clause MUST produce the **exact same `BehaviorId`**, and MUST change `DeployId` whenever the normalized deployment constraints change.

---

## 8. Zoomable Controlled-English Audit Badges (`wrela check-spec`)

`wrela check-spec` renders a deterministic two-level Zoomable Controlled-English report:
- **Zoom Level 0 (Executive Contract):** 1-page summary grouped by `vocab` boundaries and evidence badges:
  - **`[PROVED]`** — Mathematically proved by 6-kernel verification (`ensure`, `invariant`, `hyper`, `recover`, `ProductiveStream`, `InitReachableNonVacuous`, `ConstantTimeNI`, `ExactEffectOrder`, `AtomicRollback`, `LinearOwnership`).
  - **`[ASSUMED]`** — External-world assumptions declared on `extern` ports (`assume` clauses). Listed prominently in the "External Trust Boundary" section so reviewers audit every non-proved assumption explicitly.
  - **`[CRITIC]`** — Empirical optimization goals, playtest/perceptual critics, and held-out statistical confidence gates declared in `deploy`. Never conflated with `[PROVED]` theorems.
- **Zoom Level 1 (Full Core Math):** Expands every `vocab`, `def`, and `protocol` inline to show the exact Core #1–#8 predicates, `BehaviorId`, and `DeployId`.
