use std::collections::{BTreeMap, HashSet};
use std::fmt;

/// Maximum JSON input byte length accepted by `parse_json` (64 MiB).
pub const MAX_JSON_INPUT_BYTES: usize = 64 * 1024 * 1024;

/// Maximum JSON nesting depth enforced during both parsing AND serialization.
pub const MAX_NESTING_DEPTH: usize = 256;

/// Error returned while parsing or querying JSON data at system boundaries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonError {
    pub message: String,
    pub offset: usize,
}

impl JsonError {
    pub fn new(offset: usize, message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            offset,
        }
    }
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "JSON error at byte {}: {}", self.offset, self.message)
    }
}

impl std::error::Error for JsonError {}

/// Minimal deterministic zero-dependency JSON value representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub fn object(entries: Vec<(impl Into<String>, JsonValue)>) -> Self {
        Self::Object(entries.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        match self {
            Self::Object(entries) => entries.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(v) => Some(*v),
            Self::Uint(v) => i64::try_from(*v).ok(),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Uint(v) => Some(*v),
            Self::Int(v) => u64::try_from(*v).ok(),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, JsonValue)]> {
        match self {
            Self::Object(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }

    pub fn req_str(&self, key: &str) -> Result<&str, String> {
        self.get(key)
            .and_then(Self::as_str)
            .ok_or_else(|| format!("missing or non-string field '{key}'"))
    }

    pub fn req_u64(&self, key: &str) -> Result<u64, String> {
        self.get(key)
            .and_then(Self::as_u64)
            .ok_or_else(|| format!("missing or non-u64 field '{key}'"))
    }

    pub fn req_bool(&self, key: &str) -> Result<bool, String> {
        self.get(key)
            .and_then(Self::as_bool)
            .ok_or_else(|| format!("missing or non-bool field '{key}'"))
    }

    pub fn req_array(&self, key: &str) -> Result<&[JsonValue], String> {
        self.get(key)
            .and_then(Self::as_array)
            .ok_or_else(|| format!("missing or non-array field '{key}'"))
    }

    pub fn req_object(&self, key: &str) -> Result<&JsonValue, String> {
        match self.get(key) {
            Some(v @ Self::Object(_)) => Ok(v),
            _ => Err(format!("missing or non-object field '{key}'")),
        }
    }

    /// Returns a canonically normalized clone with all object keys deduplicated (last-write-wins,
    /// matching `JsonValue::get`) and sorted lexicographically, enforcing `MAX_NESTING_DEPTH`.
    pub fn try_canonicalized(&self) -> Result<Self, JsonError> {
        self.canonicalized_depth(0)
    }

    fn canonicalized_depth(&self, depth: usize) -> Result<Self, JsonError> {
        if depth > MAX_NESTING_DEPTH {
            return Err(JsonError::new(0, "JSON serialization nesting depth exceeded"));
        }
        match self {
            Self::Null | Self::Bool(_) | Self::Int(_) | Self::Uint(_) | Self::Str(_) => {
                Ok(self.clone())
            }
            Self::Array(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(item.canonicalized_depth(depth + 1)?);
                }
                Ok(Self::Array(out))
            }
            Self::Object(entries) => {
                let mut dedup: BTreeMap<String, JsonValue> = BTreeMap::new();
                for (k, v) in entries {
                    dedup.insert(k.clone(), v.canonicalized_depth(depth + 1)?);
                }
                Ok(Self::Object(dedup.into_iter().collect()))
            }
        }
    }

    /// Returns a canonically normalized clone with all object keys deduplicated (last-write-wins)
    /// and sorted lexicographically.
    pub fn canonicalized(&self) -> Self {
        self.try_canonicalized()
            .expect("JSON canonicalization exceeded MAX_NESTING_DEPTH")
    }

    /// Serializes to compact canonical JSON (sorted deduplicated keys), enforcing `MAX_NESTING_DEPTH`.
    pub fn try_to_canonical_string(&self) -> Result<String, JsonError> {
        let canon = self.try_canonicalized()?;
        let mut out = String::new();
        write_compact_checked(&canon, 0, &mut out)?;
        Ok(out)
    }

    /// Serializes to compact JSON preserving key order, enforcing `MAX_NESTING_DEPTH`.
    pub fn try_to_compact_string(&self) -> Result<String, JsonError> {
        let mut out = String::new();
        write_compact_checked(self, 0, &mut out)?;
        Ok(out)
    }

    /// Serializes to indented human-readable JSON with canonically sorted deduplicated keys,
    /// enforcing `MAX_NESTING_DEPTH`.
    pub fn try_to_pretty_string(&self) -> Result<String, JsonError> {
        let canon = self.try_canonicalized()?;
        let mut out = String::new();
        write_pretty_checked(&canon, 0, &mut out)?;
        Ok(out)
    }

    /// Serializes to compact canonical JSON (no insignificant whitespace, sorted deduplicated keys).
    pub fn to_canonical_string(&self) -> String {
        self.try_to_canonical_string()
            .expect("JSON canonical serialization exceeded MAX_NESTING_DEPTH")
    }

    /// Serializes to compact JSON preserving key order.
    pub fn to_compact_string(&self) -> String {
        self.try_to_compact_string()
            .expect("JSON compact serialization exceeded MAX_NESTING_DEPTH")
    }

    /// Serializes to indented human-readable JSON with canonically sorted deduplicated keys.
    pub fn to_pretty_string(&self) -> String {
        self.try_to_pretty_string()
            .expect("JSON pretty serialization exceeded MAX_NESTING_DEPTH")
    }
}

impl From<bool> for JsonValue {
    fn from(value: bool) -> Self {
        Self::Bool(value)
    }
}

impl From<i64> for JsonValue {
    fn from(value: i64) -> Self {
        Self::Int(value)
    }
}

impl From<u64> for JsonValue {
    fn from(value: u64) -> Self {
        Self::Uint(value)
    }
}

impl From<usize> for JsonValue {
    fn from(value: usize) -> Self {
        Self::Uint(value as u64)
    }
}

impl From<String> for JsonValue {
    fn from(value: String) -> Self {
        Self::Str(value)
    }
}

impl From<&str> for JsonValue {
    fn from(value: &str) -> Self {
        Self::Str(value.to_string())
    }
}

fn write_escaped_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_compact_checked(val: &JsonValue, depth: usize, out: &mut String) -> Result<(), JsonError> {
    use std::fmt::Write as _;
    if depth > MAX_NESTING_DEPTH {
        return Err(JsonError::new(0, "JSON serialization nesting depth exceeded"));
    }
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(true) => out.push_str("true"),
        JsonValue::Bool(false) => out.push_str("false"),
        JsonValue::Int(v) => {
            let _ = write!(out, "{v}");
        }
        JsonValue::Uint(v) => {
            let _ = write!(out, "{v}");
        }
        JsonValue::Str(s) => write_escaped_str(s, out),
        JsonValue::Array(items) => {
            out.push('[');
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_compact_checked(item, depth + 1, out)?;
            }
            out.push(']');
        }
        JsonValue::Object(entries) => {
            out.push('{');
            for (idx, (k, v)) in entries.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_escaped_str(k, out);
                out.push(':');
                write_compact_checked(v, depth + 1, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

fn write_indent(depth: usize, out: &mut String) {
    for _ in 0..depth {
        out.push_str("  ");
    }
}

fn write_pretty_checked(val: &JsonValue, depth: usize, out: &mut String) -> Result<(), JsonError> {
    if depth > MAX_NESTING_DEPTH {
        return Err(JsonError::new(0, "JSON serialization nesting depth exceeded"));
    }
    match val {
        JsonValue::Null
        | JsonValue::Bool(_)
        | JsonValue::Int(_)
        | JsonValue::Uint(_)
        | JsonValue::Str(_) => write_compact_checked(val, depth, out)?,
        JsonValue::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return Ok(());
            }
            out.push_str("[\n");
            for (idx, item) in items.iter().enumerate() {
                write_indent(depth + 1, out);
                write_pretty_checked(item, depth + 1, out)?;
                if idx + 1 < items.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            write_indent(depth, out);
            out.push(']');
        }
        JsonValue::Object(entries) => {
            if entries.is_empty() {
                out.push_str("{}");
                return Ok(());
            }
            out.push_str("{\n");
            for (idx, (k, v)) in entries.iter().enumerate() {
                write_indent(depth + 1, out);
                write_escaped_str(k, out);
                out.push_str(": ");
                write_pretty_checked(v, depth + 1, out)?;
                if idx + 1 < entries.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            write_indent(depth, out);
            out.push('}');
        }
    }
    Ok(())
}

/// Parses a UTF-8 JSON document into a `JsonValue`, enforcing `MAX_JSON_INPUT_BYTES` (64 MiB)
/// and `MAX_NESTING_DEPTH` (256).
pub fn parse_json(input: &str) -> Result<JsonValue, JsonError> {
    if input.len() > MAX_JSON_INPUT_BYTES {
        return Err(JsonError::new(
            0,
            format!("JSON input size ({} bytes) exceeds maximum ({MAX_JSON_INPUT_BYTES} bytes)", input.len()),
        ));
    }
    let mut parser = Parser {
        src: input,
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    parser.skip_ws();
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(JsonError::new(
            parser.pos,
            "unexpected trailing characters after JSON value",
        ));
    }
    Ok(val)
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, JsonError> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| JsonError::new(self.pos, "unexpected end of input"))?;
        match b {
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'"' => self.parse_string().map(JsonValue::Str),
            b'[' => self.parse_array(),
            b'{' => self.parse_object(),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(JsonError::new(
                self.pos,
                format!("unexpected byte 0x{other:02x} while parsing value"),
            )),
        }
    }

    fn parse_literal(&mut self, expected: &[u8], value: JsonValue) -> Result<JsonValue, JsonError> {
        let start = self.pos;
        if self.bytes[self.pos..].starts_with(expected) {
            self.pos += expected.len();
            Ok(value)
        } else {
            Err(JsonError::new(
                start,
                format!("expected literal '{}'", String::from_utf8_lossy(expected)),
            ))
        }
    }

    fn parse_array(&mut self) -> Result<JsonValue, JsonError> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(JsonError::new(self.pos, "JSON nesting depth exceeded"));
        }
        self.depth += 1;
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            let val = self.parse_value()?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => {
                    return Err(JsonError::new(self.pos, "expected ',' or ']' in array"));
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, JsonError> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(JsonError::new(self.pos, "JSON nesting depth exceeded"));
        }
        self.depth += 1;
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        let mut seen_keys = HashSet::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Object(entries));
        }
        loop {
            self.skip_ws();
            let key_start = self.pos;
            if self.peek() != Some(b'"') {
                return Err(JsonError::new(
                    self.pos,
                    "expected string key in JSON object",
                ));
            }
            let key = self.parse_string()?;
            if !seen_keys.insert(key.clone()) {
                return Err(JsonError::new(
                    key_start,
                    format!("duplicate key '{key}' in JSON object"),
                ));
            }
            self.skip_ws();
            if self.bump() != Some(b':') {
                return Err(JsonError::new(
                    self.pos,
                    "expected ':' after JSON object key",
                ));
            }
            let value = self.parse_value()?;
            entries.push((key, value));
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Object(entries));
                }
                _ => {
                    return Err(JsonError::new(self.pos, "expected ',' or '}' in object"));
                }
            }
        }
    }

    fn parse_number(&mut self) -> Result<JsonValue, JsonError> {
        let start = self.pos;
        let negative = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JsonError::new(
                        start,
                        "leading zeros are not allowed in JSON numbers",
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(JsonError::new(self.pos, "expected digit in JSON number"));
            }
        }

        // Consume optional fractional or exponent parts if an external tool emits them.
        if self.peek() == Some(b'.') || matches!(self.peek(), Some(b'e' | b'E')) {
            if self.peek() == Some(b'.') {
                self.pos += 1;
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JsonError::new(
                        self.pos,
                        "expected digit after decimal point",
                    ));
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JsonError::new(self.pos, "expected digit in exponent"));
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            let slice = &self.src[start..self.pos];
            return Err(JsonError::new(
                start,
                format!("non-integer JSON number '{slice}' is not supported"),
            ));
        }

        let slice = &self.src[start..self.pos];
        if negative {
            let v = slice.parse::<i64>().map_err(|_| {
                JsonError::new(start, format!("signed integer out of i64 range: '{slice}'"))
            })?;
            // Normalize `-0` to canonical `Uint(0)` so `0` and `-0` compare identically!
            if v == 0 {
                Ok(JsonValue::Uint(0))
            } else {
                Ok(JsonValue::Int(v))
            }
        } else {
            let v = slice.parse::<u64>().map_err(|_| {
                JsonError::new(
                    start,
                    format!("unsigned integer out of u64 range: '{slice}'"),
                )
            })?;
            Ok(JsonValue::Uint(v))
        }
    }

    fn parse_string(&mut self) -> Result<String, JsonError> {
        let start = self.pos;
        if self.bump() != Some(b'"') {
            return Err(JsonError::new(start, "expected '\"'"));
        }
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self
                        .bump()
                        .ok_or_else(|| JsonError::new(self.pos, "unterminated escape sequence"))?;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                // High surrogate: must be followed by \uXXXX low surrogate.
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err(JsonError::new(
                                        self.pos,
                                        "unpaired UTF-16 high surrogate",
                                    ));
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(JsonError::new(
                                        self.pos,
                                        "invalid UTF-16 low surrogate",
                                    ));
                                }
                                let cp = 0x10000
                                    + (((u32::from(code) - 0xD800) << 10)
                                        | (u32::from(low) - 0xDC00));
                                let ch = char::from_u32(cp).ok_or_else(|| {
                                    JsonError::new(self.pos, "invalid Unicode scalar value")
                                })?;
                                out.push(ch);
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(JsonError::new(
                                    self.pos,
                                    "unexpected UTF-16 low surrogate",
                                ));
                            } else {
                                let ch = char::from_u32(u32::from(code)).ok_or_else(|| {
                                    JsonError::new(self.pos, "invalid Unicode scalar value")
                                })?;
                                out.push(ch);
                            }
                        }
                        other => {
                            return Err(JsonError::new(
                                self.pos - 1,
                                format!("invalid escape '\\{}'", other as char),
                            ));
                        }
                    }
                }
                0x00..=0x1F => {
                    return Err(JsonError::new(
                        self.pos,
                        format!("unescaped control byte 0x{b:02x} in string"),
                    ));
                }
                _ => {
                    let ch = self.src[self.pos..].chars().next().ok_or_else(|| {
                        JsonError::new(self.pos, "unexpected end of string")
                    })?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(JsonError::new(start, "unterminated JSON string"))
    }

    fn parse_hex4(&mut self) -> Result<u16, JsonError> {
        if self.pos + 4 > self.bytes.len() {
            return Err(JsonError::new(self.pos, "truncated \\uXXXX escape"));
        }
        let mut val: u16 = 0;
        for _ in 0..4 {
            let b = self.bytes[self.pos];
            self.pos += 1;
            let nib = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => {
                    return Err(JsonError::new(
                        self.pos - 1,
                        format!("invalid hex digit 0x{b:02x} in \\u escape"),
                    ));
                }
            };
            val = (val << 4) | nib;
        }
        Ok(val)
    }
}


