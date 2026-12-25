# Wrela language grammar and ABI contract

This document is the authoritative specification for the Wrela surface language, canonical AST, flat-memory RV64IM ABI, and Lean `Challenge.lean` interface.

## Lexical grammar

- Encoding is UTF-8. Identifiers must be ASCII (`[A-Za-z_][A-Za-z0-9_]*`). Non-ASCII bytes outside comments or string literals are rejected.
- Line comments start with `#` or `//` and run to the end of the line. Comments and whitespace do not affect `BehaviorId` or `DeployId`.
- Integer literals are unsigned 64-bit decimal (`0`, `1024`) or hexadecimal (`0x40000000`).
- String literals are double-quoted ASCII with `\"`, `\\`, `\n`, `\t` escapes. String labels on clauses are human prose and do not affect `BehaviorId`.
- Keywords: `spec`, `machine`, `deploy`, `defaults`, `input`, `output`, `ensure`, `tie`, `budget`, `steps`, `forall`, `exists`, `in`, `param`, `state`, `durable`, `ephemeral`, `invariant`, `on`, `require`, `pick`, `where`, `next`, `reply`, `ok`, `reject`, `label`, `any`, `smallest_index`, `largest_index`, `smallest`, `largest`, `true`, `false`, `len`, `bit`, `set_bit`, `clear_bit`, `popcount`, `sum`, `count`, `U64`, `Bool`, `Unit`, `Reject`, `Array`, `Bitset`, `Result`.
- Operators and delimiters: `..`, `<=`, `>=`, `==`, `!=`, `<->`, `->`, `&&`, `||`, `!`, `<`, `>`, `+`, `-`, `*`, `=`, `:`, `,`, `{`, `}`, `(`, `)`, `[`, `]`.

## Surface syntax (EBNF)

```ebnf
file         ::= (pure_spec | machine_spec | deploy_block)+

pure_spec    ::= "spec" IDENT "{" pure_item* "}"
pure_item    ::= input_decl
               | output_decl
               | ensure_clause
               | tie_clause
               | budget_clause
               | label_clause

input_decl   ::= "input" IDENT ":" type_expr
output_decl  ::= "output" IDENT ":" type_expr
ensure_clause::= "ensure" expr
tie_clause   ::= "tie" ("any" | "smallest_index" | "largest_index")
budget_clause::= "budget" "steps" "<=" linear_expr
label_clause ::= "label" STRING

machine_spec ::= "machine" IDENT "{" machine_item* "}"
machine_item ::= param_decl
               | state_decl
               | invariant_cl
               | on_handler
               | label_clause

param_decl   ::= "param" IDENT ":" "U64" "=" INT
state_decl   ::= "state" ("durable" | "ephemeral") IDENT ":" type_expr ("=" expr)?
invariant_cl ::= "invariant" expr
on_handler   ::= "on" IDENT "(" param_list? ")" "->" "Result" "<" type_expr "," "Reject" ">" "{" handler_stmt* "}"
param_list   ::= IDENT ":" type_expr ("," IDENT ":" type_expr)*
handler_stmt ::= "require" expr
               | "pick" IDENT "in" expr ".." expr "where" expr ("tie" ("any" | "smallest" | "largest"))?
               | "next" lvalue "=" expr
               | "reply" ("ok" "(" expr ")" | "reject")
               | label_clause

lvalue       ::= IDENT ("[" expr "]")?

deploy_block ::= "deploy" IDENT "{" budget_clause* "}"

type_expr    ::= "U64"
               | "Bool"
               | "Unit"
               | "Array" "<" "U64" ">" "[" INT (".." INT)? "]"
               | "Bitset" "<" INT ">"

linear_expr  ::= INT "*" "len" "(" IDENT ")" ("+" INT)?
               | INT

expr         ::= iff_expr
iff_expr     ::= or_expr ("<->" or_expr)*
or_expr      ::= and_expr ("||" and_expr)*
and_expr     ::= cmp_expr ("&&" cmp_expr)*
cmp_expr     ::= add_expr (("==" | "!=" | "<=" | ">=" | "<" | ">") add_expr)?
add_expr     ::= mul_expr (("+" | "-") mul_expr)*
mul_expr     ::= unary_expr ("*" unary_expr)*
unary_expr   ::= "!" unary_expr
               | "forall" IDENT "in" expr ".." expr ":" expr
               | "exists" IDENT "in" expr ".." expr ":" expr
               | primary_expr
primary_expr ::= INT
               | "true" | "false"
               | "len" "(" IDENT ")"
               | "bit" "(" expr "," expr ")"
               | "set_bit" "(" expr "," expr ")"
               | "clear_bit" "(" expr "," expr ")"
               | "popcount" "(" expr ")"
               | "sum" "(" IDENT ")"
               | "count" "(" IDENT "in" expr ".." expr ":" expr ")"
               | IDENT ("[" expr "]")?
               | "(" expr ")"
```

## Automatic constitutional checks (no `expect` boilerplate)

Every spec is checked automatically for:

1. Non-vacuity. Pure specs must have non-empty input domains (`1 <= min_len <= max_len <= 1024`) and must admit both a valid input-output witness and an invalid output witness. Machines must have positive capacity (`1 <= cap <= 64` for bitset seats, `2 <= accounts <= 64` for ledger) and at least one reachable accepting transition and one rejecting transition.
2. Dead guards. Literally `false` conditions on `ensure`, `require`, or `invariant`, contradictory constant comparisons (`x < 0` for `U64`, `min > max`), and empty quantifier ranges (`a..b` where constant `a >= b`) are rejected at `check-spec`.
3. Atomic rollback. On a `machine` handler, if any `require` guard fails, the state must remain identical to the pre-state.
4. No silent overflow. `U64` addition in guarded machine updates must guard against wraparound unless explicitly modeled as wrapping `sum_mod64`.

## Separate `BehaviorId` and `DeployId`

- `BehaviorId` hashes `wrela/defaults.wrela` plus the canonical AST of the `spec` or `machine` block, excluding comments, whitespace, optional `label` strings, and `deploy` blocks (for `pure_spec`, `budget` is part of `DeployId`, not `BehaviorId`).
- `DeployId` hashes `BehaviorId` plus the canonical `budget` and `deploy` constraints.

## Canonical Lean `WrelaSpec` lowering

`Wrela.Semantics` defines the pure mathematical spec representation with zero dependence on RISC-V:

```lean
inductive CmpOp where
  | eq | ne | lt | le | gt | ge

inductive TiePolicy where
  | any | smallest | largest

inductive PureTask where
  | argmin      (tie : TiePolicy)
  | argmax      (tie : TiePolicy)
  | contains    (op : CmpOp)
  | firstIndex  (op : CmpOp)
  | countPred   (op : CmpOp)
  | sumMod64

inductive MachineTask where
  | seats  (cap : Nat)
  | ledger (accounts : Nat)

structure BudgetSpec where
  maxStepsPerN  : Nat
  maxStepsConst : Nat

inductive WrelaSpec where
  | pureSpec    (minLen maxLen : Nat) (task : PureTask) (budget : BudgetSpec)
  | machineSpec (task : MachineTask) (budget : BudgetSpec)
```

## Flat-memory RV64IM ABI

- `CODE_BASE    = 0x80000000` (RX program words, max 1020 instructions = 4080 bytes)
- `START_ADDR   = 0x80000ff0` (RX ELF64 entry shim)
- `HALT_ADDR    = 0x80001000` (RX return and exit trampoline)
- `RAM_BASE     = 0x40000000` (RW data segment start, 64 KiB total: `0x40000000..0x40010000`)
- `IN_BASE      = 0x40000000` (input `U64` words, little-endian, up to 1024 words = 8192 bytes)
- `OUT_BASE     = 0x40004000` (output `U64` state buffer for stateful machines, up to 1024 words)
- `SCRATCH_BASE = 0x40008000` (scratch RAM, `sp` initialized to `0x4000fff0`)
- `RAM_END      = 0x40010000` (exclusive upper bound of valid RW memory)
- `MAX_LEN      = 1024`

### Calling convention

For `pureSpec`:
- `x1` (`ra`) = `HALT_ADDR`
- `x2` (`sp`) = `0x4000fff0`
- `x10` (`a0`) = `IN_BASE`
- `x11` (`a1`) = `xs.length`
- `x12` (`a2`) = scalar argument (`target` or `threshold`, `0` when unused)
- All other registers start at `0`.
- Halt when `pc = HALT_ADDR`. Return value is `x10` (`a0`).

For `machineSpec`:
- `x1` (`ra`) = `HALT_ADDR`
- `x2` (`sp`) = `0x4000fff0`
- `x10` (`a0`) = `IN_BASE` (pre-state `U64` words: 1 word bitmask for `seats`, `accounts` words for `ledger`)
- `x11` (`a1`) = `state.length`
- `x12` (`a2`) = command tag (`0` = `reserve`/`transfer`, `1` = `release`)
- `x13` (`a3`) = `arg0`
- `x14` (`a4`) = `arg1`
- `x15` (`a5`) = `arg2`
- `x16` (`a6`) = `OUT_BASE`
- All other registers start at `0`.
- Halt when `pc = HALT_ADDR`.
- Output: `x10` (`a0`) = status (`0` = ok, `1` = reject), `x11` (`a1`) = reply value, and `OUT_BASE + 8*k` = post-state words (`0 <= k < state.length`).

## Monotone resource vector (`CostVec`)

Every RV64IM instruction belongs to one of four disjoint hardware cost classes:
- `alu`: integer register/immediate/word ALU, `LUI`, `AUIPC`
- `mem`: byte, half, word, doubleword loads and stores
- `branch`: conditional branches, `JAL`, `JALR`
- `mulDiv`: RV64M multiply, divide, and remainder instructions

`LinearCostBound` stores eight natural coefficients `(aluPerN, aluConst, memPerN, memConst, branchPerN, branchConst, mulDivPerN, mulDivConst)` evaluated at input size `n`.

## Lean `Challenge.lean` contract

When `wrela admit` checks a candidate binary `prog.bin` and claimed `LinearCostBound` against a `.wrela` spec, it generates `Challenge.lean` with:

- `definition_names = ["candidateWords", "candidateCostBound"]`
- `theorem_names = ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"]`
- `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`

This binds the exact little-endian 32-bit machine words of `prog.bin` and the exact claimed `LinearCostBound` inside all six independent Lean proof kernels with zero untrusted regex extraction or instruction re-encoding.
