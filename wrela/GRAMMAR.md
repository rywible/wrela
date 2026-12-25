# Wrela language grammar and ABI contract (v2 greenfield)

This document is the authoritative specification for the Wrela v2 surface language, canonical open-world AST, flat-memory RV64IM ABI (`EFFECT_BASE` and `RelocatableFrame`), unified `CostBound`, and Lean `Challenge.lean` interface.

## Lexical grammar

- Encoding is UTF-8. Identifiers must be ASCII (`[A-Za-z_][A-Za-z0-9_]*`). Non-ASCII bytes outside `#` / `//` comments are rejected (including inside string literals).
- Line comments start with `#` or `//` and run to the end of the line. Comments and whitespace do not affect `BehaviorId` or `DeployId`.
- Integer literals are unsigned 64-bit decimal (`0`, `1024`) or hexadecimal (`0x40000000`).
- String literals are double-quoted ASCII with `\"`, `\\`, `\n`, `\t` escapes. String labels on clauses are human prose and do not affect `BehaviorId`.
- Keywords: `spec`, `machine`, `compose`, `deploy`, `defaults`, `input`, `output`, `ensure`, `tie`, `budget`, `steps`, `effects`, `forall`, `exists`, `in`, `param`, `state`, `durable`, `ephemeral`, `invariant`, `effect`, `emit`, `on`, `require`, `pick`, `where`, `next`, `reply`, `reject`, `label`, `any`, `smallest_index`, `largest_index`, `smallest`, `largest`, `true`, `false`, `if`, `then`, `else`, `let`, `old`, `use`, `route`, `expose`, `as`, `max_hops`, `len`, `bit`, `set_bit`, `clear_bit`, `popcount`, `sum`, `count`, `min`, `max`, `log2`, `U64`, `Bool`, `Unit`, `Reject`, `Array`, `Bitset`, `Result`.
- Contextual keywords: `ok` is contextual (recognized inside `reply ok(...)`, usable as an ordinary identifier elsewhere).
- Operators and delimiters: `..`, `<=`, `>=`, `==`, `!=`, `<->`, `->`, `&&`, `||`, `<<`, `>>`, `!`, `<`, `>`, `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `=`, `:`, `,`, `.`, `{`, `}`, `(`, `)`, `[`, `]`.

## Surface syntax (EBNF)

```ebnf
file         ::= (pure_spec | machine_spec | compose_spec | deploy_block)+

pure_spec    ::= "spec" IDENT "{" pure_item* "}"
pure_item    ::= input_decl
               | output_decl
               | require_clause
               | ensure_clause
               | tie_clause
               | budget_clause
               | label_clause

input_decl   ::= "input" IDENT ":" type_expr
output_decl  ::= "output" IDENT ":" type_expr
require_clause ::= "require" expr
ensure_clause::= "ensure" expr
tie_clause   ::= "tie" ("any" | "smallest_index" | "largest_index")
budget_clause::= "budget" "steps" "<=" budget_expr
               | "budget" "effects" "<=" INT
label_clause ::= "label" STRING

machine_spec ::= "machine" IDENT "{" machine_item* "}"
machine_item ::= param_decl
               | state_decl
               | effect_decl
               | invariant_cl
               | on_handler
               | budget_clause
               | label_clause

param_decl   ::= "param" IDENT ":" "U64" "=" INT
state_decl   ::= "state" ("durable" | "ephemeral") IDENT ":" type_expr ("=" expr)?
effect_decl  ::= "effect" IDENT "(" param_list? ")"
invariant_cl ::= "invariant" expr
on_handler   ::= "on" IDENT "(" param_list? ")" "->" "Result" "<" type_expr "," "Reject" ">" "{" handler_stmt* "}"
param_list   ::= IDENT ":" type_expr ("," IDENT ":" type_expr)*
handler_stmt ::= "require" expr
               | "pick" IDENT "in" expr ".." expr "where" expr ("tie" ("any" | "smallest" | "largest"))?
               | "next" lvalue "=" expr
               | "emit" IDENT "(" expr_list? ")"
               | "reply" ("ok" "(" expr? ")" | "reject")
               | label_clause

lvalue       ::= IDENT ("[" expr "]")?
expr_list    ::= expr ("," expr)*

compose_spec ::= "compose" IDENT "{" compose_item* "}"
compose_item ::= "use" IDENT ":" IDENT
               | "route" IDENT "." IDENT "(" ident_list? ")" "->" IDENT "." IDENT "(" ident_list? ")"
               | "expose" "on" IDENT "(" param_list? ")" "->" IDENT "." IDENT "(" ident_list? ")"
               | "expose" "effect" IDENT "." IDENT ("as" IDENT)?
               | "invariant" expr
               | "max_hops" INT
               | budget_clause
               | label_clause
ident_list   ::= IDENT ("," IDENT)*

deploy_block ::= "deploy" IDENT "{" budget_clause* "}"

type_expr    ::= "U64"
               | "Bool"
               | "Unit"
               | "Array" "<" "U64" ">" "[" dim_expr (".." dim_expr)? "]"
               | "Bitset" "<" dim_expr ">"
dim_expr     ::= INT | IDENT

budget_expr  ::= budget_term ("+" budget_term)*
budget_term  ::= INT ("/" INT)? "*" "len" "(" IDENT ")" ("*" "len" "(" IDENT ")")?
               | INT "*" "log2" "(" "len" "(" IDENT ")" ")"
               | INT

expr         ::= iff_expr
iff_expr     ::= imp_expr ("<->" imp_expr)*
imp_expr     ::= or_expr ("->" or_expr)*
or_expr      ::= and_expr ("||" and_expr)*
and_expr     ::= cmp_expr ("&&" cmp_expr)*
cmp_expr     ::= bitor_expr (("==" | "!=" | "<=" | ">=" | "<" | ">") bitor_expr)?
bitor_expr   ::= bitxor_expr ("|" bitxor_expr)*
bitxor_expr  ::= bitand_expr ("^" bitand_expr)*
bitand_expr  ::= shift_expr ("&" shift_expr)*
shift_expr   ::= add_expr (("<<" | ">>") add_expr)*
add_expr     ::= mul_expr (("+" | "-") mul_expr)*
mul_expr     ::= unary_expr (("*" | "/" | "%") unary_expr)*
unary_expr   ::= "!" unary_expr
               | "forall" IDENT "in" expr ".." expr ":" expr
               | "exists" IDENT "in" expr ".." expr ":" expr
               | "if" expr "then" expr "else" expr
               | "let" IDENT "=" expr "in" expr
               | primary_expr
primary_expr ::= INT
               | "true" | "false"
               | "len" "(" IDENT ")"
               | "old" "(" IDENT ("[" expr "]")? ")"
               | "bit" "(" expr "," expr ")"
               | "set_bit" "(" expr "," expr ")"
               | "clear_bit" "(" expr "," expr ")"
               | "popcount" "(" expr ")"
               | "min" "(" expr "," expr ")"
               | "max" "(" expr "," expr ")"
               | "sum" "(" IDENT ("." IDENT)? ")"
               | "sum" "(" IDENT "in" expr ".." expr ":" expr ")"
               | "count" "(" IDENT "in" expr ".." expr ":" expr ")"
               | IDENT ("." IDENT)? ("[" expr "]")?
               | "(" expr ")"
```

## Automatic constitutional checks (inherent in `Challenge.lean`)

Every spec is checked automatically with zero `expect` boilerplate:

1. **Pointwise non-vacuity (pure specs):** `(∃ inp, pureDomain def inp) ∧ (∀ inp, pureDomain def inp → ∃ out, out.length = def.outWords ∧ ¬ denotePureValid def inp out)`. Blocks empty domains, unsatisfiable `require` preconditions, always-true specs, and partial "accept-everything on `n > 1`" loopholes.
2. **Per-handler non-vacuity (machines and compositions):** every individual `on` handler (or `expose on` handler) must have at least one valid state where it accepts (`status = 0`), when guarded by `require`/`pick` at least one valid state where it rejects (`status = 1`), and at least one forbidden output. Blocks dead handlers.
3. **Exact effect order and zero effects on rejection (`exact_effect_order`, `atomic_snapshot`):** on any `machine` or `compose` handler, accepted calls emit the exact evaluated effect sequence in declared order; rejected calls (including routed child rejections or hop overflow) leave all state unchanged and emit `[]`.
4. **Dead guards and budgets:** literal `false`, contradictory constants, zero step budgets (`steps <= 0`), empty constant ranges, unrouted/unexposed child effects in `compose`, and dual inline+`deploy` budgets are rejected at `check-spec`.

## Separate `BehaviorId` and `DeployId`

- `BehaviorId` hashes `wrela/defaults.wrela` plus the canonical AST of the target `spec`, `machine`, or `compose` block (for `compose`, incorporating each referenced child machine's `BehaviorId`, never child binary hashes), strictly excluding comments, whitespace, `label` prose, `budget` clauses, and `deploy` blocks.
- `DeployId` hashes `BehaviorId` plus the normalized effective `budget` (`steps` and `effects`) and `deploy` constraints.

## Unified Canonical Lean `WrelaSpec`

`Wrela.Semantics` defines pure mathematical spec semantics with zero dependence on RISC-V:

- Positional (de Bruijn) `WExpr` / `WPred` AST with total `evalExpr`, `evalPred`, computable `evalPredBool`, and proved `evalPredBool_eq_true_iff`.
- Arithmetic semantics on `U64 = BitVec 64`: modular `+`, `-`, `*`; total unsigned `/` (`a / 0 = 0`) and `%` (`a % 0 = a`); bitwise `&`, `|`, `^`, `<<` / `>>` (shift amount mod 64); unsigned `min` and `max`.
- Three unified `WrelaSpec` constructors:
  - `WrelaSpec.pure (def : PureSpecDef)`
  - `WrelaSpec.machine (def : MachineSpecDef)`
  - `WrelaSpec.compose (def : ComposeSpecDef)` (deterministic depth-first bounded routing with `maxHops <= 16` and atomic product-state rollback)

## Flat-memory RV64IM ABI

- `CODE_BASE    = 0x80000000` (RX program words, max 1020 instructions = 4080 bytes)
- `START_ADDR   = 0x80000ff0` (RX ELF64 entry shim)
- `HALT_ADDR    = 0x80001000` (RX return and exit trampoline)
- `ELF_RO_BASE  = 0x3ffff000` (`PF_R` read-only ELF header and init register table page)
- `RAM_BASE     = 0x40000000` (`PF_R | PF_W` RW data segment, 64 KiB total: `0x40000000..0x40010000`)
- `IN_BASE      = 0x40000000` (`0x40000000..0x40003fff`, up to 2048 `U64` words; total input words capped at `MAX_ARRAY_LEN = 1024`)
- `OUT_BASE     = 0x40004000` (`0x40004000..0x40005fff`, up to 1024 `U64` words)
- `EFFECT_BASE  = 0x40006000` (`0x40006000..0x40007fff`, up to `MAX_EFFECTS = 64` canonical `EffectRecord`s of 4 `U64` words each: `(tag, arg0, arg1, arg2)`)
- `SCRATCH_BASE = 0x40008000` (`0x40008000..0x4000ffff`, `INIT_SP = 0x4000fff0`)
- `RAM_END      = 0x40010000` (exclusive upper bound of valid RW memory)

### Calling conventions

- **Pure (`WrelaSpec.pure`):**
  - Inputs: `x1=haltAddr`, `x2=spInit`, `x10=inBase` (all input arrays concatenated contiguously), `x11..x15 = arrayLengths ++ scalars` (at most 5 total), `x16=outBase`, others `0`.
  - Outputs: when `outIsArray = false` (`outWords = 1`), scalar result in `x10`; when `outIsArray = true`, `outWords` little-endian `U64` words at `outBase[0..outWords]`.
- **Machine and Compose (`WrelaSpec.machine`, `WrelaSpec.compose`):**
  - Inputs: `x1=haltAddr`, `x2=spInit`, `x10=inBase` (initial flattened state words), `x11=st.length`, `x12=cmd`, `x13=a0`, `x14=a1`, `x15=a2`, `x16=outBase`, `x17=effectBase`, others `0`.
  - Outputs: `x10=status` (`0=ok`, `1=reject`), `x11=reply`, `x12=effect_count` (`<= maxEffects`), `outBase[0..stateLen]`, and `effectBase[0..4*effect_count]` (`(tag, arg0, arg1, arg2)` per record).
- **Relocatable frame (`RelocatableFrame`):**
  - `Wrela.Constitution.Bridge` defines `RelocatableFrame { codeBase, inBase, outBase, effectBase, scratchBase, haltAddr, spInit }`, `standardFrame`, `TotalCorrectAtFrame`, `TotalCorrect := TotalCorrectAtFrame standardFrame`, `RelocatableContract`, and `relocatable_call_lemma` for assume-guarantee modular composition.

## Unified Monotone `CostBound`

Every RV64IM instruction belongs to one of four disjoint hardware classes (`alu`, `mem`, `branch`, `mulDiv`).

- `AxisBound { linNum, linDen, logMul, quadMul, constVal }` (`1 <= linDen`), evaluated at `n` as:
  `ceilDiv (linNum * n) linDen + logMul * natLog2 n + quadMul * n * n + constVal`
  where `natLog2 0 = 0`, `natLog2 n = Nat.log2 n` for `n >= 1`, and `ceilDiv num den = (num + den - 1) / den`.
- `CostBound { alu, mem, branch, mulDiv : AxisBound }` (`CostBound.valid` requires `1 <= linDen` on all four axes).
- CLI `--cost` accepts:
  - 8-field linear shorthand CSV (`a1,a0,m1,m0,b1,b0,md1,md0` -> `linDen=1, logMul=0, quadMul=0`),
  - 20-field full CSV (`alu_num,alu_den,alu_log,alu_quad,alu_const,...`),
  - named syntax (`alu=3/2*n+4,mem=1*n+0,branch=1*n+2,mul_div=0`, also supporting `*log2(n)` and `*n^2`).

## Lean `Challenge.lean` contract

- `definition_names = ["candidateWords", "candidateCostBound"]`
- `theorem_names = ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"]`
- `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`
- `candidateCostBound : Wrela.Constitution.CostBound`
- `candidate_total_correct : Wrela.Constitution.TotalCorrect <spec> candidateWords candidateCostBound`
- `candidate_budget_ok : Wrela.Constitution.WithinBudget <spec> candidateCostBound`
- `spec_non_vacuous : Wrela.Constitution.NonVacuous <spec>`
