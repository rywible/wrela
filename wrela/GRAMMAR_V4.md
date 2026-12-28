# Wrela Canonical v4 Language Grammar and Wire Contract (Frozen Tier 0A)

This document is the authoritative, frozen Tier 0A specification for Wrela's **already-normalized Canonical v4** declarative grammar, binary TLV wire format (`WRL4BEH\0` and `WRL4DEP\0`), structural caps, and versioned identity domains (`wrela.behavior.v4` and `wrela.deploy.v4`).

It is hashed directly into `core_kernel_id` (`tcb/wrela-admit/src/kernel_id.rs`). Legacy v2/v3 grammar contracts (`wrela/GRAMMAR.md` and `wrela/defaults.wrela`) remain untouched and operational until `PX-16` retires imperative specification execution.

## 1. Design Principles (Zero Sugar in Tier 0A)

1. **Already-Normalized Surface Syntax:** Tier 0A accepts strictly normalized Canonical v4 source. All authoring sugar (implicit precedence, parenthesis stripping, generics, views, comprehensions, `x'` shorthand, and sibling vocab expansion) lives outside Tier 0A and must be lowered into Canonical v4 before Tier 0A certification.
2. **Unambiguous, Injective Unprinting:** Every compound expression and contract clause has fixed explicit delimiters so that TLV unprinting produces a unique canonical token stream with zero precedence-disambiguation logic.
3. **Strict Domain & Version Separation:**
   - `wrela.behavior.v4`: pins `wrela/defaults.wrela`, the canonical behavior TLV (`WRL4BEH\0`), and sorted, deduplicated transitive imported `SpecStdlib` semantic digests. Strictly excludes deploy constraints, comments, whitespace, targets, and `prooflib`.
   - `wrela.deploy.v4`: pins `BehaviorId` and the canonical deploy TLV (`WRL4DEP\0`).
   - Unsupported TLV versions (`!= 4`), unsupported checker versions (`!= 1`), legacy v2/v3 TLVs, and trailing bytes are rejected unconditionally.
4. **Differential Parity:** `tcb/wrela-admit/src/canon_v4_roundtrip.rs` (Tier 0A Rust, `#![forbid(unsafe_code)]`, zero third-party crates) is the exact byte-for-byte mirror of `lean/core/WrelaCore/Core/CanonicalV4.lean`, continuously cross-checked by `lean/ci/WrelaCI/Roundtrip.lean --v4`.

## 2. Structural Caps (Frozen)

| Constant | Value | Enforcement |
|---|---:|---|
| `CANON_V4_TLV_VERSION` | `4` | Exact `u64` match in both `WRL4BEH\0` and `WRL4DEP\0` headers |
| `CANON_V4_CHECKER_VERSION` | `1` | Exact `u64` match in both headers and `WithinBudgetV4Rv64` |
| `CANON_V4_MAX_BYTES` | `262_144` (256 KiB) | Maximum byte length for canonical source, behavior TLV, and deploy TLV |
| `CANON_V4_MAX_DEPTH` | `64` | Maximum syntactic nesting depth for types and expressions |
| `CANON_V4_MAX_IDENT_LEN` | `128` | Maximum ASCII identifier byte length |
| `CANON_V4_MAX_STR_LEN` | `4_096` | Maximum unescaped string literal byte length |
| `CANON_V4_MAX_LIST_LEN` | `1_024` | Maximum element count per TLV list |
| `CANON_V4_MAX_EFFECTS_PER_STEP` | `64` | Maximum declared effects per transition step |

## 3. Lexical Grammar (`lexCanonV4`)

- **Encoding:** Strict printable ASCII (`0x20..=0x7E`) plus ASCII whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`) outside comments. Any non-ASCII byte (`>= 0x80`) or control byte outside comments is rejected.
- **Comments (invariant):** Line comments start with `#` or `//` and extend to `\n` (`0x0A`) or EOF. Whitespace and line comments are stripped by the lexer and never alter the token stream, `BehaviorId`, or `DeployId`.
- **Identifiers:** `[A-Za-z_][A-Za-z0-9_]*`, length `1..=128`. The 13 floating-point keywords (`NaN`, `nan`, `NAN`, `inf`, `Inf`, `INF`, `Infinity`, `f32`, `f64`, `F32`, `F64`, `float`, `double`) are unconditionally rejected. Emitted as `WTok::Word(sha256(ident_bytes))`.
- **Integer literals:** Unsigned 64-bit decimal (`[0-9]+`) or hexadecimal (`0x[0-9a-fA-F]+` / `0X[0-9a-fA-F]+`) fitting in `0..=2^64-1`. All floating-point literals (`3.14`, `.5`, `1e5`, `1e-3`, `0x1p2`) and invalid suffixes (`123abc`) are rejected; `0..n` range punctuation (`..`) is permitted. Emitted as `WTok::Num(u64)`.
- **String literals:** Double-quoted printable ASCII (`0x20..=0x7E`) supporting escapes `\"`, `\\`, `\n`, `\t`. Unterminated strings or invalid escapes are rejected. Emitted as `WTok::Str(sha256(unescaped_bytes))`.
- **Operators & Punctuation (aligned with `WrelaCore.Grammar`):**
  - Binary operator codes (`WTok::Op(code)`):
    - `0: <->`, `1: ->`, `2: ||`, `3: &&`, `4: ==`, `5: !=`, `6: <`, `7: <=`, `8: >`, `9: >=`,
    - `10: |`, `11: ^`, `12: &`, `13: <<`, `14: >>`, `15: +`, `16: -`, `17: *`, `18: /`, `19: %`.
  - Multi-char punctuation (`WTok::Pun(code)`): `1: ..`, `2: ::`, `3: +-`.
  - Single-char punctuation (`WTok::Pun(ascii_byte)`): `!`, `~`, `=`, `:`, `,`, `.`, `;`, `{`, `}`, `(`, `)`, `[`, `]`, `'`.

## 4. Normalized Surface Grammar (EBNF)

```ebnf
file        ::= "canonical_v4" behavior_decl deploy_block?

behavior_decl ::= pure_decl | transition_decl | birel_decl | compose_decl

pure_decl   ::= "pure" IDENT "(" param_list? ")" "->" type_expr "{"
                  "dom" expr ";"
                  "accept" "iff" expr ";"
                  "ensure" expr ";"
                  "tie" tie_policy ";"
                "}"

transition_decl ::= "transition" IDENT "{"
                      state_decl*
                      handler_decl*
                      invariant_cl*
                      conserve_cl*
                      release_cl*
                    "}"

state_decl  ::= "state" durability IDENT ":" type_expr "=" expr ";"
durability  ::= "durable" | "ephemeral" | "secret"

handler_decl ::= "on" IDENT "(" param_list? ")" "->" "Result" "<" type_expr "," type_expr ">" "{"
                   "dom" expr ";"
                   "accept" "iff" expr ";"
                   "changes" "only" ident_list? ";"
                   "emit" effect_call_list? ";"
                   "ensure" expr ";"
                 "}"

effect_call ::= IDENT "(" expr_list? ")"
invariant_cl ::= "invariant" expr ";"
conserve_cl ::= "conserve" expr ";"
release_cl  ::= "release" IDENT "on" IDENT "when" expr "reveal" expr ";"

birel_decl  ::= "birel" IDENT "(" IDENT ":" type_expr "<->" IDENT ":" type_expr ")" "{"
                  "dom_fwd" expr ";"
                  "dom_inv" expr ";"
                  "canon_a" expr ";"
                  "canon_b" expr ";"
                  "rel" expr ";"
                "}"

compose_decl ::= "compose" IDENT "{"
                   child_decl*
                   route_decl*
                   invariant_cl*
                 "}"

child_decl  ::= "child" IDENT ":" STRING_64HEX ";"
route_decl  ::= "route" IDENT "." IDENT "->" IDENT "." IDENT ";"

deploy_block ::= "deploy" "{"
                   "checker_version" UINT ";"
                   "target" IDENT ";"
                   "budget" "steps" "<=" UINT "/" UINT "*" "n"
                     "+" UINT "*" "log2" "(" "n" ")"
                     "+" UINT "*" "n" "^" "2"
                     "+" UINT ";"
                   "max_effects" "<=" UINT ";"
                   "max_mem_bytes" "<=" UINT ";"
                   "memory_mode" memory_mode ";"
                   constraint_cl*
                 "}"

memory_mode ::= "private_v1" | "shared_regions_v1"
constraint_cl ::= "constraint" IDENT "=" STRING ";"

tie_policy  ::= "any" | "smallest" | "largest" | "lexicographic" | "unique"
param_list  ::= param ("," param)*
param       ::= IDENT ":" type_expr
ident_list  ::= IDENT ("," IDENT)*
expr_list   ::= expr ("," expr)*
effect_call_list ::= effect_call ("," effect_call)*

type_expr   ::= "Unit" | "Bool" | "U8" | "U64" | "I64" | "Int" | "Rat"
              | "BitVec" "<" UINT ">"
              | "Seq" "<" type_expr ">" "[" UINT ".." UINT "]"
              | "Map" "<" type_expr "," type_expr ">" "[" UINT "]"
              | "Result" "<" type_expr "," type_expr ">"
              | "Option" "<" type_expr ">"
              | "linear" type_expr
              | "secret" type_expr
              | IDENT

expr        ::= "(" ")"
              | "true" | "false"
              | UINT
              | "i64" "(" "-"? UINT ")"
              | "rat" "(" "-"? UINT "/" UINT ")"
              | STRING
              | IDENT
              | "old" "(" IDENT ")"
              | "next" "(" IDENT ")"
              | expr "." IDENT
              | expr "[" expr "]"
              | IDENT "(" expr_list? ")"
              | "(" unop expr ")"
              | "(" expr binop expr ")"
              | "let" "(" IDENT "=" expr ")" "in" "(" expr ")"
              | "if" "(" expr ")" "then" "(" expr ")" "else" "(" expr ")"
              | "match" "(" expr ")" "{" match_arm+ "}"
              | quant_kind "(" IDENT "in" expr ".." expr ":" expr ")"

match_arm   ::= IDENT "(" ident_list? ")" "->" expr ";"
quant_kind  ::= "forall" | "exists" | "sum" | "count"
unop        ::= "!" | "-" | "~"
binop       ::= "<->" | "->" | "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">="
              | "|" | "^" | "&" | "<<" | ">>" | "+" | "-" | "*" | "/" | "%"
```

Note: Authored `x'` post-state references normalize strictly to `next(x)` in Canonical v4. Adjacent closing angle brackets in nested parameterized types (e.g., `Map<U64, BitVec<64> >[256]`) are separated by whitespace so `>>` remains unambiguously the right-shift operator.

## 5. Binary TLV Wire Format (`WRL4BEH\0` and `WRL4DEP\0`)

All fixed-width integers are **little-endian**. Zero trailing bytes are permitted after the root structure.

### Primitive Encodings

- `u8`: 1 byte.
- `bool`: `u8` (`0x00` = `false`, `0x01` = `true`; any value `>= 2` rejected).
- `u32`: 4-byte little-endian unsigned integer.
- `u64`: 8-byte little-endian unsigned integer.
- `i64`: 8-byte little-endian two's-complement signed integer.
- `Ident`: `u32` byte length `1..=128` + ASCII bytes matching `[A-Za-z_][A-Za-z0-9_]*` and not in the 13 forbidden float keywords.
- `Str`: `u32` byte length `0..=4096` + bytes each in `{0x09, 0x0A} ∪ [0x20, 0x7E]`.
- `Hex64`: `u32` length `64` + 64 lowercase hex ASCII bytes `[0-9a-f]`.
- `List<T>`: `u32` count (`<= 1024`) + `count` encoded elements.

### `CanonV4Type` Tag Table (`u8`)

| Tag | Variant | Payload |
|---:|---|---|
| `0` | `Unit` | — |
| `1` | `Bool` | — |
| `2` | `U8` | — |
| `3` | `U64` | — |
| `4` | `I64` | — |
| `5` | `Int` | — |
| `6` | `Rat` | — |
| `7` | `BitVec` | `width: u64` (`1 <= width <= 256`) |
| `8` | `Seq` | `elem: Type`, `min: u64`, `max: u64` (`min <= max`) |
| `9` | `Map` | `key: Type`, `val: Type`, `max_cap: u64` (`1 <= max_cap`) |
| `10` | `Result` | `ok: Type`, `err: Type` |
| `11` | `Option` | `inner: Type` |
| `12` | `Named` | `name: Ident` |
| `13` | `Linear` | `inner: Type` |
| `14` | `Secret` | `inner: Type` |

### `CanonV4Expr` Tag Table (`u8`)

| Tag | Variant | Payload |
|---:|---|---|
| `0` | `UnitLit` | — |
| `1` | `BoolLit` | `b: bool` |
| `2` | `U64Lit` | `v: u64` |
| `3` | `I64Lit` | `v: i64` |
| `4` | `RatLit` | `num: i64`, `den: u64` (`den >= 1`, `gcd(|num|, den) == 1`, `num == 0 -> den == 1`) |
| `5` | `StrLit` | `s: Str` |
| `6` | `Var` | `name: Ident` |
| `7` | `Old` | `name: Ident` |
| `8` | `Next` | `name: Ident` |
| `9` | `Field` | `base: Expr`, `field: Ident` |
| `10` | `Index` | `base: Expr`, `idx: Expr` |
| `11` | `Call` | `func: Ident`, `args: List<Expr>` |
| `12` | `UnOp` | `op: u8` (`0=!, 1=-, 2=~`), `arg: Expr` |
| `13` | `BinOp` | `op: u8` (`0..=19`), `lhs: Expr`, `rhs: Expr` |
| `14` | `Let` | `var: Ident`, `val: Expr`, `body: Expr` |
| `15` | `If` | `cond: Expr`, `then_e: Expr`, `else_e: Expr` |
| `16` | `Match` | `scrut: Expr`, `arms: List<(Ident, List<Ident>, Expr)>` (`arms.len >= 1`) |
| `17` | `Quant` | `kind: u8` (`0=forall, 1=exists, 2=sum, 3=count`), `var: Ident`, `lo: Expr`, `hi: Expr`, `body: Expr` |

### Behavior TLV (`WRL4BEH\0`)

1. `magic`: 8 bytes `b"WRL4BEH\0"`
2. `tlv_version`: `u64 = 4`
3. `checker_version`: `u64 = 1`
4. `kind`: `u8`:
   - `0` (`pure`): `name: Ident`, `params: List<(Ident, Type)>` (distinct parameter names), `ret: Type`, `dom: Expr`, `accept: Expr`, `ensure: Expr`, `tie: u8` (`0=any, 1=smallest, 2=largest, 3=lexicographic, 4=unique`).
   - `1` (`transition`): `name: Ident`, `states: List<(durability: u8, name: Ident, ty: Type, init: Expr)>` (distinct state names), `handlers: List<Handler>` (distinct handler names), `invariants: List<Expr>`, `conserves: List<Expr>`, `releases: List<(name: Ident, handler: Ident, when_e: Expr, reveal_e: Expr)>`, where `Handler` = `(name: Ident, params: List<(Ident, Type)>` [distinct parameter names]`, ok_ty: Type, err_ty: Type, dom: Expr, accept: Expr, changes: List<Ident>, emits: List<(Ident, List<Expr>)>, ensure: Expr)` and `durability` ∈ `{0=durable, 1=ephemeral, 2=secret}`.
   - `2` (`birel`): `name: Ident`, `a_name: Ident`, `a_ty: Type`, `b_name: Ident` (`a_name != b_name`), `b_ty: Type`, `dom_fwd: Expr`, `dom_inv: Expr`, `canon_a: Expr`, `canon_b: Expr`, `rel: Expr`.
   - `3` (`compose`): `name: Ident`, `children: List<(alias: Ident, behavior_id_hex: Hex64)>` (distinct child aliases), `routes: List<(src: Ident, eff: Ident, dst: Ident, cmd: Ident)>`, `invariants: List<Expr>`.

### Deploy TLV (`WRL4DEP\0`)

1. `magic`: 8 bytes `b"WRL4DEP\0"`
2. `tlv_version`: `u64 = 4`
3. `checker_version`: `u64 = 1`
4. `target`: `Ident`
5. `step_budget`: `(lin_num: u64, lin_den: u64, log_mul: u64, quad_mul: u64, const_val: u64)` with `lin_den >= 1`
6. `max_effects`: `u64`
7. `max_mem_bytes`: `u64`
8. `memory_mode`: `u8` (`0 = private_v1`, `1 = shared_regions_v1`)
9. `extra_constraints`: `List<(key: Ident, val: Str)>` (keys strictly ascending by ASCII byte order, no duplicates).

## 6. Versioned Identities (`wrela.behavior.v4` and `wrela.deploy.v4`)

Using the domain-separated SHA-256 framing in `tcb/wrela-admit/src/sha256.rs` (`update_domain(tag)` = `0x00 || u64_be(len) || tag`, `update_len_prefixed(bs)` = `0x01 || u64_be(len) || bs`):

- **`BehaviorId` (`wrela.behavior.v4`):**
  ```text
  SHA-256(
    update_domain("wrela.behavior.v4"),
    update_len_prefixed(defaults_bytes),
    update_len_prefixed(behavior_tlv_bytes),
    for d in sorted_dedup(imported_semantic_digests):
      update_len_prefixed(d.bytes_32)
  )
  ```
  (Imported semantic digests are sorted lexicographically and deduplicated so repeated imports yield the exact same `BehaviorId`.)
- **`DeployId` (`wrela.deploy.v4`):**
  ```text
  SHA-256(
    update_domain("wrela.deploy.v4"),
    update_len_prefixed(behavior_id.bytes_32),
    update_len_prefixed(deploy_tlv_bytes)
  )
  ```
