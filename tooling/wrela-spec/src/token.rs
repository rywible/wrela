use std::fmt;

/// Source span with 1-indexed line/column and 0-indexed byte offset/length.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub line: usize,
    pub col: usize,
    pub offset: usize,
    pub len: usize,
}

impl Span {
    pub const fn new(line: usize, col: usize, offset: usize, len: usize) -> Self {
        Self {
            line,
            col,
            offset,
            len,
        }
    }

    pub const fn merge(self, other: Self) -> Self {
        let end_self = self.offset + self.len;
        let end_other = other.offset + other.len;
        if self.offset <= other.offset {
            let end = if end_self >= end_other {
                end_self
            } else {
                end_other
            };
            Self {
                line: self.line,
                col: self.col,
                offset: self.offset,
                len: end - self.offset,
            }
        } else {
            let end = if end_self >= end_other {
                end_self
            } else {
                end_other
            };
            Self {
                line: other.line,
                col: other.col,
                offset: other.offset,
                len: end - other.offset,
            }
        }
    }
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Structured lexical error categories.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LexErrorKind {
    InvalidUtf8,
    NonAsciiByte,
    IntOverflow,
    InvalidHexLiteral,
    InvalidIntSuffix,
    FloatLiteralForbidden,
    UnterminatedString,
    InvalidEscape,
    UnexpectedChar,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub span: Span,
    pub kind: LexErrorKind,
    pub message: String,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lex error at {}: {}", self.span, self.message)
    }
}

impl std::error::Error for LexError {}

/// All tokens defined in `wrela/GRAMMAR.md` (v2) and `docs/V3_V4_GRAMMAR_SPEC.md` (v3+v4+v5).
///
/// Contextual keywords (`ok`, `target`, `chunk`, `step`, `channel`, `level`, `d`, `dt`,
/// `queries`, `expected_steps`, `erased_bits`, `minimize`, `maximize`, `pareto`, `dataset`,
/// `min_samples`, `confidence`, `metric`, `with`, `under`, `jitter`, `nodes`, `replicas`,
/// `failure_domains`, `placement`, `transport`, `coord`, `neighborhood`, `max_wire_length`,
/// `retention`, `max_size`, `replays`, `sink`, `incentive_compatible`, `nash_equilibrium`,
/// `accountable`) lex as `TokenKind::Ident` and are recognized contextually by the parser,
/// preserving 100% v2 backward compatibility.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // v2 keywords (preserved verbatim)
    KwSpec,
    KwMachine,
    KwCompose,
    KwDeploy,
    KwDefaults,
    KwInput,
    KwOutput,
    KwEnsure,
    KwTie,
    KwBudget,
    KwSteps,
    KwEffects,
    KwForall,
    KwExists,
    KwIn,
    KwParam,
    KwState,
    KwDurable,
    KwEphemeral,
    KwInvariant,
    KwEffect,
    KwEmit,
    KwOn,
    KwRequire,
    KwPick,
    KwWhere,
    KwNext,
    KwReply,
    KwReject,
    KwLabel,
    KwAny,
    KwSmallestIndex,
    KwLargestIndex,
    KwSmallest,
    KwLargest,
    KwTrue,
    KwFalse,
    KwIf,
    KwThen,
    KwElse,
    KwLet,
    KwOld,
    KwUse,
    KwRoute,
    KwExpose,
    KwAs,
    KwMaxHops,
    KwLen,
    KwBit,
    KwSetBit,
    KwClearBit,
    KwPopcount,
    KwSum,
    KwCount,
    KwMin,
    KwMax,
    KwLog2,
    KwU64,
    KwBool,
    KwUnit,
    KwRejectType,
    KwArray,
    KwBitset,
    KwResult,

    // v3 keywords
    KwU8,
    KwI64,
    KwBytes,
    KwFixed,
    KwRat,
    KwReal,
    KwMap,
    KwSet,
    KwOption,
    KwDist,
    KwEntropyType,
    KwStruct,
    KwEnum,
    KwDef,
    KwStream,
    KwWithin,
    KwUnbounded,
    KwSecret,
    KwPublic,
    KwDeclassify,
    KwHyper,
    KwHyperproperty,
    KwConstantTime,
    KwDiffPrivate,
    KwVocab,
    KwImport,
    KwExtern,
    KwPort,
    KwEvent,
    KwAssume,
    KwEntropy,
    KwProb,
    KwExpected,
    KwDo,
    KwOver,
    KwOptimize,
    KwCritic,
    KwTelemetry,

    // v4 keywords
    KwInductive,
    KwCase,
    KwRelate,
    KwRoundtrip,
    KwLinear,
    KwOwns,
    KwRegion,
    KwEmp,
    KwDisjoint,
    KwRecover,
    KwVia,
    KwProtocol,
    KwRole,
    KwFrom,
    KwTo,
    KwWhen,
    KwAsync,
    KwChan,
    KwSpawn,
    KwNew,
    KwPrincipal,
    KwFaultModel,
    KwNetworkModel,
    KwAtMost,
    KwOf,
    KwFaulty,
    KwAmong,
    KwHappensBefore,
    KwAlways,
    KwEventually,
    KwUntil,
    KwFair,
    KwUtility,
    KwRefines,
    KwKnows,
    KwCommonKnowledge,
    KwSpecType,
    KwCert,
    KwPersistBarrier,
    KwStratified,
    KwTopology,

    // v5 keywords
    KwBag,
    KwCrn,
    KwPopulation,
    KwRule,
    KwRate,
    KwOde,

    // Identifiers and literals
    Ident(String),
    Int(u64),
    Str(String),

    // Multi-char operators
    DotDot,
    Le,
    Ge,
    EqEq,
    Ne,
    Iff,
    Arrow,
    AndAnd,
    OrOr,
    Shl,
    Shr,
    PlusMinus,
    ColonColon,

    // Single-char operators and delimiters
    Bang,
    Tilde,
    Lt,
    Gt,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Eq,
    Colon,
    Semicolon,
    Comma,
    Dot,
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,

    Eof,
}

impl TokenKind {
    /// Returns the identifier text if this token is an identifier or a built-in function
    /// keyword that may also appear as a variable identifier when not followed by `(`.
    pub fn as_contextual_ident(&self) -> Option<&str> {
        match self {
            Self::Ident(s) => Some(s.as_str()),
            Self::KwLen => Some("len"),
            Self::KwOld => Some("old"),
            Self::KwBit => Some("bit"),
            Self::KwSetBit => Some("set_bit"),
            Self::KwClearBit => Some("clear_bit"),
            Self::KwPopcount => Some("popcount"),
            Self::KwSum => Some("sum"),
            Self::KwCount => Some("count"),
            Self::KwMin => Some("min"),
            Self::KwMax => Some("max"),
            Self::KwLog2 => Some("log2"),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Validates UTF-8 and tokenizes raw source bytes.
pub fn tokenize_bytes(bytes: &[u8]) -> Result<Vec<Token>, LexError> {
    match std::str::from_utf8(bytes) {
        Ok(source) => tokenize(source),
        Err(err) => {
            let offset = err.valid_up_to();
            let prefix = &bytes[..offset];
            let mut line = 1usize;
            let mut col = 1usize;
            if let Ok(valid_prefix) = std::str::from_utf8(prefix) {
                for ch in valid_prefix.chars() {
                    if ch == '\n' {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                }
            }
            Err(LexError {
                span: Span::new(line, col, offset, err.error_len().unwrap_or(1)),
                kind: LexErrorKind::InvalidUtf8,
                message: format!("invalid UTF-8 sequence at byte offset {offset}"),
            })
        }
    }
}

/// Tokenizes UTF-8 Wrela source according to `wrela/GRAMMAR.md` and `docs/V3_V4_GRAMMAR_SPEC.md`.
/// Rejects any non-ASCII byte outside comments (`#` / `//`) and rejects all IEEE-754 float literals.
pub fn tokenize(source: &str) -> Result<Vec<Token>, LexError> {
    let mut lexer = Lexer::new(source);
    lexer.lex_all()
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
        }
    }

    fn peek_byte(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_byte_at(&self, delta: usize) -> Option<u8> {
        self.bytes.get(self.pos + delta).copied()
    }

    fn advance_ascii(&mut self) -> Option<u8> {
        let b = self.peek_byte()?;
        debug_assert!(b.is_ascii());
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(b)
    }

    fn advance_char(&mut self) -> Option<char> {
        let ch = self.src[self.pos..].chars().next()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn skip_line_comment(&mut self) {
        while let Some(ch) = self.advance_char() {
            if ch == '\n' {
                break;
            }
        }
    }

    fn non_ascii_error(&self) -> LexError {
        let ch = self.src[self.pos..].chars().next().unwrap_or('\u{FFFD}');
        LexError {
            span: Span::new(self.line, self.col, self.pos, ch.len_utf8()),
            kind: LexErrorKind::NonAsciiByte,
            message: format!(
                "non-ASCII character '{}' (U+{:04X}) is not permitted outside comments",
                ch, ch as u32
            ),
        }
    }

    fn lex_all(&mut self) -> Result<Vec<Token>, LexError> {
        let mut tokens = Vec::new();
        loop {
            self.skip_whitespace_and_comments();
            let start_line = self.line;
            let start_col = self.col;
            let start_pos = self.pos;

            let Some(b) = self.peek_byte() else {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: Span::new(start_line, start_col, start_pos, 0),
                });
                return Ok(tokens);
            };

            if !b.is_ascii() {
                return Err(self.non_ascii_error());
            }

            if b.is_ascii_alphabetic() || b == b'_' {
                tokens.push(self.lex_ident_or_keyword()?);
                continue;
            }

            if b.is_ascii_digit() {
                tokens.push(self.lex_int()?);
                continue;
            }

            // Reject leading-dot decimal floats like `.5`
            if b == b'.' && self.peek_byte_at(1).is_some_and(|n| n.is_ascii_digit()) {
                return Err(LexError {
                    span: Span::new(start_line, start_col, start_pos, 2),
                    kind: LexErrorKind::FloatLiteralForbidden,
                    message: "IEEE-754 floating-point literals are forbidden in Wrela; use Fixed<S>, Rat, or Real".to_string(),
                });
            }

            if b == b'"' {
                tokens.push(self.lex_string()?);
                continue;
            }

            // Three-character operator: `<->`
            if b == b'<' && self.peek_byte_at(1) == Some(b'-') && self.peek_byte_at(2) == Some(b'>')
            {
                self.advance_ascii();
                self.advance_ascii();
                self.advance_ascii();
                tokens.push(Token {
                    kind: TokenKind::Iff,
                    span: Span::new(start_line, start_col, start_pos, 3),
                });
                continue;
            }

            // Two-character operators
            let two = (b, self.peek_byte_at(1));
            let two_kind = match two {
                (b'.', Some(b'.')) => Some(TokenKind::DotDot),
                (b'<', Some(b'=')) => Some(TokenKind::Le),
                (b'>', Some(b'=')) => Some(TokenKind::Ge),
                (b'=', Some(b'=')) => Some(TokenKind::EqEq),
                (b'!', Some(b'=')) => Some(TokenKind::Ne),
                (b'-', Some(b'>')) => Some(TokenKind::Arrow),
                (b'&', Some(b'&')) => Some(TokenKind::AndAnd),
                (b'|', Some(b'|')) => Some(TokenKind::OrOr),
                (b'<', Some(b'<')) => Some(TokenKind::Shl),
                (b'>', Some(b'>')) => Some(TokenKind::Shr),
                (b'+', Some(b'-')) => Some(TokenKind::PlusMinus),
                (b':', Some(b':')) => Some(TokenKind::ColonColon),
                _ => None,
            };
            if let Some(kind) = two_kind {
                self.advance_ascii();
                self.advance_ascii();
                tokens.push(Token {
                    kind,
                    span: Span::new(start_line, start_col, start_pos, 2),
                });
                continue;
            }

            // Single-character operators and delimiters
            let one_kind = match b {
                b'!' => Some(TokenKind::Bang),
                b'~' => Some(TokenKind::Tilde),
                b'<' => Some(TokenKind::Lt),
                b'>' => Some(TokenKind::Gt),
                b'+' => Some(TokenKind::Plus),
                b'-' => Some(TokenKind::Minus),
                b'*' => Some(TokenKind::Star),
                b'/' => Some(TokenKind::Slash),
                b'%' => Some(TokenKind::Percent),
                b'&' => Some(TokenKind::Amp),
                b'|' => Some(TokenKind::Pipe),
                b'^' => Some(TokenKind::Caret),
                b'=' => Some(TokenKind::Eq),
                b':' => Some(TokenKind::Colon),
                b';' => Some(TokenKind::Semicolon),
                b',' => Some(TokenKind::Comma),
                b'.' => Some(TokenKind::Dot),
                b'{' => Some(TokenKind::LBrace),
                b'}' => Some(TokenKind::RBrace),
                b'(' => Some(TokenKind::LParen),
                b')' => Some(TokenKind::RParen),
                b'[' => Some(TokenKind::LBracket),
                b']' => Some(TokenKind::RBracket),
                _ => None,
            };
            if let Some(kind) = one_kind {
                self.advance_ascii();
                tokens.push(Token {
                    kind,
                    span: Span::new(start_line, start_col, start_pos, 1),
                });
                continue;
            }

            return Err(LexError {
                span: Span::new(start_line, start_col, start_pos, 1),
                kind: LexErrorKind::UnexpectedChar,
                message: format!("unexpected character {:?} (0x{b:02x})", b as char),
            });
        }
    }

    fn skip_whitespace_and_comments(&mut self) {
        loop {
            while let Some(b) = self.peek_byte() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.advance_ascii();
                } else {
                    break;
                }
            }
            if self.peek_byte() == Some(b'#') {
                self.advance_ascii();
                self.skip_line_comment();
                continue;
            }
            if self.peek_byte() == Some(b'/') && self.peek_byte_at(1) == Some(b'/') {
                self.advance_ascii();
                self.advance_ascii();
                self.skip_line_comment();
                continue;
            }
            break;
        }
    }

    fn lex_ident_or_keyword(&mut self) -> Result<Token, LexError> {
        let start_line = self.line;
        let start_col = self.col;
        let start_pos = self.pos;

        while let Some(b) = self.peek_byte() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.advance_ascii();
            } else if !b.is_ascii() {
                return Err(self.non_ascii_error());
            } else {
                break;
            }
        }

        let text = &self.src[start_pos..self.pos];
        if matches!(
            text,
            "NaN"
                | "nan"
                | "NAN"
                | "inf"
                | "Inf"
                | "INF"
                | "Infinity"
                | "f32"
                | "f64"
                | "F32"
                | "F64"
                | "float"
                | "double"
        ) {
            return Err(LexError {
                span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                kind: LexErrorKind::FloatLiteralForbidden,
                message: format!(
                    "IEEE-754 floating-point token '{text}' is forbidden in Wrela; use exact integer, Fixed<S>, Rat, or Real math"
                ),
            });
        }

        let kind = match text {
            // v2 keywords
            "spec" => TokenKind::KwSpec,
            "machine" => TokenKind::KwMachine,
            "compose" => TokenKind::KwCompose,
            "deploy" => TokenKind::KwDeploy,
            "defaults" => TokenKind::KwDefaults,
            "input" => TokenKind::KwInput,
            "output" => TokenKind::KwOutput,
            "ensure" => TokenKind::KwEnsure,
            "tie" => TokenKind::KwTie,
            "budget" => TokenKind::KwBudget,
            "steps" => TokenKind::KwSteps,
            "effects" => TokenKind::KwEffects,
            "forall" => TokenKind::KwForall,
            "exists" => TokenKind::KwExists,
            "in" => TokenKind::KwIn,
            "param" => TokenKind::KwParam,
            "state" => TokenKind::KwState,
            "durable" => TokenKind::KwDurable,
            "ephemeral" => TokenKind::KwEphemeral,
            "invariant" => TokenKind::KwInvariant,
            "effect" => TokenKind::KwEffect,
            "emit" => TokenKind::KwEmit,
            "on" => TokenKind::KwOn,
            "require" => TokenKind::KwRequire,
            "pick" => TokenKind::KwPick,
            "where" => TokenKind::KwWhere,
            "next" => TokenKind::KwNext,
            "reply" => TokenKind::KwReply,
            "reject" => TokenKind::KwReject,
            "label" => TokenKind::KwLabel,
            "any" => TokenKind::KwAny,
            "smallest_index" => TokenKind::KwSmallestIndex,
            "largest_index" => TokenKind::KwLargestIndex,
            "smallest" => TokenKind::KwSmallest,
            "largest" => TokenKind::KwLargest,
            "true" => TokenKind::KwTrue,
            "false" => TokenKind::KwFalse,
            "if" => TokenKind::KwIf,
            "then" => TokenKind::KwThen,
            "else" => TokenKind::KwElse,
            "let" => TokenKind::KwLet,
            "old" => TokenKind::KwOld,
            "use" => TokenKind::KwUse,
            "route" => TokenKind::KwRoute,
            "expose" => TokenKind::KwExpose,
            "as" => TokenKind::KwAs,
            "max_hops" => TokenKind::KwMaxHops,
            "len" => TokenKind::KwLen,
            "bit" => TokenKind::KwBit,
            "set_bit" => TokenKind::KwSetBit,
            "clear_bit" => TokenKind::KwClearBit,
            "popcount" => TokenKind::KwPopcount,
            "sum" => TokenKind::KwSum,
            "count" => TokenKind::KwCount,
            "min" => TokenKind::KwMin,
            "max" => TokenKind::KwMax,
            "log2" => TokenKind::KwLog2,
            "U64" => TokenKind::KwU64,
            "Bool" => TokenKind::KwBool,
            "Unit" => TokenKind::KwUnit,
            "Reject" => TokenKind::KwRejectType,
            "Array" => TokenKind::KwArray,
            "Bitset" => TokenKind::KwBitset,
            "Result" => TokenKind::KwResult,

            // v3 keywords
            "U8" => TokenKind::KwU8,
            "I64" => TokenKind::KwI64,
            "Bytes" => TokenKind::KwBytes,
            "Fixed" => TokenKind::KwFixed,
            "Rat" => TokenKind::KwRat,
            "Real" => TokenKind::KwReal,
            "Map" => TokenKind::KwMap,
            "Set" => TokenKind::KwSet,
            "Option" => TokenKind::KwOption,
            "Dist" => TokenKind::KwDist,
            "Entropy" => TokenKind::KwEntropyType,
            "struct" => TokenKind::KwStruct,
            "enum" => TokenKind::KwEnum,
            "def" => TokenKind::KwDef,
            "stream" => TokenKind::KwStream,
            "within" => TokenKind::KwWithin,
            "unbounded" => TokenKind::KwUnbounded,
            "secret" => TokenKind::KwSecret,
            "public" => TokenKind::KwPublic,
            "declassify" => TokenKind::KwDeclassify,
            "hyper" => TokenKind::KwHyper,
            "hyperproperty" => TokenKind::KwHyperproperty,
            "constant_time" => TokenKind::KwConstantTime,
            "diff_private" => TokenKind::KwDiffPrivate,
            "vocab" => TokenKind::KwVocab,
            "import" => TokenKind::KwImport,
            "extern" => TokenKind::KwExtern,
            "port" => TokenKind::KwPort,
            "event" => TokenKind::KwEvent,
            "assume" => TokenKind::KwAssume,
            "entropy" => TokenKind::KwEntropy,
            "prob" => TokenKind::KwProb,
            "expected" => TokenKind::KwExpected,
            "do" => TokenKind::KwDo,
            "over" => TokenKind::KwOver,
            "optimize" => TokenKind::KwOptimize,
            "critic" => TokenKind::KwCritic,
            "telemetry" => TokenKind::KwTelemetry,

            // v4 keywords
            "inductive" => TokenKind::KwInductive,
            "case" => TokenKind::KwCase,
            "relate" => TokenKind::KwRelate,
            "roundtrip" => TokenKind::KwRoundtrip,
            "linear" => TokenKind::KwLinear,
            "owns" => TokenKind::KwOwns,
            "region" => TokenKind::KwRegion,
            "emp" => TokenKind::KwEmp,
            "disjoint" => TokenKind::KwDisjoint,
            "recover" => TokenKind::KwRecover,
            "via" => TokenKind::KwVia,
            "protocol" => TokenKind::KwProtocol,
            "role" => TokenKind::KwRole,
            "from" => TokenKind::KwFrom,
            "to" => TokenKind::KwTo,
            "when" => TokenKind::KwWhen,
            "async" => TokenKind::KwAsync,
            "Chan" => TokenKind::KwChan,
            "spawn" => TokenKind::KwSpawn,
            "new" => TokenKind::KwNew,
            "principal" => TokenKind::KwPrincipal,
            "fault_model" => TokenKind::KwFaultModel,
            "network_model" => TokenKind::KwNetworkModel,
            "at_most" => TokenKind::KwAtMost,
            "of" => TokenKind::KwOf,
            "faulty" => TokenKind::KwFaulty,
            "among" => TokenKind::KwAmong,
            "happens_before" => TokenKind::KwHappensBefore,
            "always" => TokenKind::KwAlways,
            "eventually" => TokenKind::KwEventually,
            "until" => TokenKind::KwUntil,
            "fair" => TokenKind::KwFair,
            "utility" => TokenKind::KwUtility,
            "refines" => TokenKind::KwRefines,
            "knows" => TokenKind::KwKnows,
            "common_knowledge" => TokenKind::KwCommonKnowledge,
            "Spec" => TokenKind::KwSpecType,
            "Cert" => TokenKind::KwCert,
            "persist_barrier" => TokenKind::KwPersistBarrier,
            "stratified" => TokenKind::KwStratified,
            "topology" => TokenKind::KwTopology,

            // v5 keywords
            "Bag" => TokenKind::KwBag,
            "crn" => TokenKind::KwCrn,
            "population" => TokenKind::KwPopulation,
            "rule" => TokenKind::KwRule,
            "rate" => TokenKind::KwRate,
            "ode" => TokenKind::KwOde,

            _ => TokenKind::Ident(text.to_string()),
        };

        Ok(Token {
            kind,
            span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
        })
    }

    fn lex_int(&mut self) -> Result<Token, LexError> {
        let start_line = self.line;
        let start_col = self.col;
        let start_pos = self.pos;

        if self.peek_byte() == Some(b'0') && matches!(self.peek_byte_at(1), Some(b'x' | b'X')) {
            self.advance_ascii();
            self.advance_ascii();
            let digits_start = self.pos;
            let mut val: u64 = 0;
            while let Some(b) = self.peek_byte() {
                let digit = match b {
                    b'0'..=b'9' => (b - b'0') as u64,
                    b'a'..=b'f' => (b - b'a' + 10) as u64,
                    b'A'..=b'F' => (b - b'A' + 10) as u64,
                    _ => break,
                };
                self.advance_ascii();
                val = val
                    .checked_mul(16)
                    .and_then(|v| v.checked_add(digit))
                    .ok_or_else(|| LexError {
                        span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                        kind: LexErrorKind::IntOverflow,
                        message: format!(
                            "hex integer literal '{}' overflows U64",
                            &self.src[start_pos..self.pos]
                        ),
                    })?;
            }
            if self.pos == digits_start {
                return Err(LexError {
                    span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                    kind: LexErrorKind::InvalidHexLiteral,
                    message: "expected hexadecimal digits after '0x'".to_string(),
                });
            }
            if self.peek_byte() == Some(b'.') && self.peek_byte_at(1) != Some(b'.') {
                return Err(LexError {
                    span: Span::new(start_line, start_col, start_pos, (self.pos - start_pos) + 1),
                    kind: LexErrorKind::FloatLiteralForbidden,
                    message: format!(
                        "IEEE-754 hexadecimal float literal starting with '{}.' is forbidden in Wrela; use Fixed<S>, Rat, or Real",
                        &self.src[start_pos..self.pos]
                    ),
                });
            }
            if let Some(next) = self.peek_byte() {
                if !next.is_ascii() {
                    return Err(self.non_ascii_error());
                }
                if matches!(next, b'p' | b'P') {
                    return Err(LexError {
                        span: Span::new(
                            start_line,
                            start_col,
                            start_pos,
                            (self.pos - start_pos) + 1,
                        ),
                        kind: LexErrorKind::FloatLiteralForbidden,
                        message: format!(
                            "IEEE-754 hexadecimal float literal starting with '{}{}' is forbidden in Wrela; use Fixed<S>, Rat, or Real",
                            &self.src[start_pos..self.pos],
                            next as char
                        ),
                    });
                }
                if next.is_ascii_alphanumeric() || next == b'_' {
                    return Err(LexError {
                        span: Span::new(self.line, self.col, self.pos, 1),
                        kind: LexErrorKind::InvalidHexLiteral,
                        message: format!(
                            "invalid trailing character '{}' in hexadecimal literal",
                            next as char
                        ),
                    });
                }
            }
            return Ok(Token {
                kind: TokenKind::Int(val),
                span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
            });
        }

        let mut val: u64 = 0;
        while let Some(b) = self.peek_byte() {
            if !b.is_ascii_digit() {
                break;
            }
            self.advance_ascii();
            val = val
                .checked_mul(10)
                .and_then(|v| v.checked_add((b - b'0') as u64))
                .ok_or_else(|| LexError {
                    span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                    kind: LexErrorKind::IntOverflow,
                    message: format!(
                        "decimal integer literal '{}' overflows U64",
                        &self.src[start_pos..self.pos]
                    ),
                })?;
        }

        // Strictly reject IEEE-754 decimal float literals (e.g. `3.14`, `0.0`), while
        // preserving range operator `..` (e.g. `0..10`).
        if self.peek_byte() == Some(b'.') && self.peek_byte_at(1) != Some(b'.') {
            return Err(LexError {
                span: Span::new(start_line, start_col, start_pos, (self.pos - start_pos) + 1),
                kind: LexErrorKind::FloatLiteralForbidden,
                message: format!(
                    "IEEE-754 decimal float literal starting with '{}.' is forbidden in Wrela; use Fixed<S>, Rat, or Real",
                    &self.src[start_pos..self.pos]
                ),
            });
        }

        if let Some(next) = self.peek_byte() {
            if !next.is_ascii() {
                return Err(self.non_ascii_error());
            }
            // Strictly reject IEEE-754 scientific-notation float literals (e.g. `1e-3`, `2E5`, `1e+2`).
            if matches!(next, b'e' | b'E')
                && (self.peek_byte_at(1).is_some_and(|c| c.is_ascii_digit())
                    || (matches!(self.peek_byte_at(1), Some(b'+' | b'-'))
                        && self.peek_byte_at(2).is_some_and(|c| c.is_ascii_digit())))
            {
                return Err(LexError {
                    span: Span::new(start_line, start_col, start_pos, (self.pos - start_pos) + 1),
                    kind: LexErrorKind::FloatLiteralForbidden,
                    message: format!(
                        "IEEE-754 scientific float literal starting with '{}{}' is forbidden in Wrela; use Fixed<S>, Rat, or Real",
                        &self.src[start_pos..self.pos],
                        next as char
                    ),
                });
            }
            if next.is_ascii_alphabetic() || next == b'_' {
                return Err(LexError {
                    span: Span::new(self.line, self.col, self.pos, 1),
                    kind: LexErrorKind::InvalidIntSuffix,
                    message: format!(
                        "unexpected identifier character '{}' immediately following integer literal",
                        next as char
                    ),
                });
            }
        }
        Ok(Token {
            kind: TokenKind::Int(val),
            span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
        })
    }

    fn lex_string(&mut self) -> Result<Token, LexError> {
        let start_line = self.line;
        let start_col = self.col;
        let start_pos = self.pos;
        self.advance_ascii(); // opening `"`

        let mut value = String::new();
        loop {
            let Some(b) = self.peek_byte() else {
                return Err(LexError {
                    span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                    kind: LexErrorKind::UnterminatedString,
                    message: "unterminated string literal".to_string(),
                });
            };
            if !b.is_ascii() {
                return Err(self.non_ascii_error());
            }
            let ch_line = self.line;
            let ch_col = self.col;
            let ch_pos = self.pos;
            self.advance_ascii();
            match b {
                b'"' => {
                    return Ok(Token {
                        kind: TokenKind::Str(value),
                        span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                    });
                }
                b'\n' | b'\r' => {
                    return Err(LexError {
                        span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                        kind: LexErrorKind::UnterminatedString,
                        message: "unescaped newline inside string literal".to_string(),
                    });
                }
                b'\\' => {
                    let esc_line = self.line;
                    let esc_col = self.col;
                    let esc_pos = self.pos;
                    let Some(esc_b) = self.peek_byte() else {
                        return Err(LexError {
                            span: Span::new(start_line, start_col, start_pos, self.pos - start_pos),
                            kind: LexErrorKind::UnterminatedString,
                            message: "unterminated escape sequence in string literal".to_string(),
                        });
                    };
                    if !esc_b.is_ascii() {
                        return Err(self.non_ascii_error());
                    }
                    self.advance_ascii();
                    match esc_b {
                        b'"' => value.push('"'),
                        b'\\' => value.push('\\'),
                        b'n' => value.push('\n'),
                        b't' => value.push('\t'),
                        _ => {
                            return Err(LexError {
                                span: Span::new(esc_line, esc_col, esc_pos, 1),
                                kind: LexErrorKind::InvalidEscape,
                                message: format!(
                                    "unsupported escape sequence '\\{}'",
                                    esc_b as char
                                ),
                            });
                        }
                    }
                }
                other if !(0x20..=0x7e).contains(&other) => {
                    return Err(LexError {
                        span: Span::new(ch_line, ch_col, ch_pos, 1),
                        kind: LexErrorKind::UnexpectedChar,
                        message: format!(
                            "raw ASCII control byte 0x{other:02x} is not permitted inside string literal"
                        ),
                    });
                }
                other => value.push(other as char),
            }
        }
    }
}
