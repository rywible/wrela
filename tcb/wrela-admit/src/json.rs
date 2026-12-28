//! Zero-dependency RFC 8259 JSON parser and canonical serializer (duplicate-key rejecting).

use std::collections::{BTreeMap, HashSet};
use std::fmt::{self, Write as _};

pub const MAX_JSON_INPUT_BYTES: usize = 64 * 1024 * 1024;
pub const MAX_NESTING_DEPTH: usize = 256;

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
            Self::Object(e) => e.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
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
            Self::Array(a) => Some(a.as_slice()),
            _ => None,
        }
    }
    pub fn as_object(&self) -> Option<&[(String, JsonValue)]> {
        match self {
            Self::Object(o) => Some(o.as_slice()),
            _ => None,
        }
    }
    pub fn req_str(&self, k: &str) -> Result<&str, String> {
        self.get(k)
            .and_then(Self::as_str)
            .ok_or_else(|| format!("missing or non-string field '{k}'"))
    }
    pub fn req_u64(&self, k: &str) -> Result<u64, String> {
        self.get(k)
            .and_then(Self::as_u64)
            .ok_or_else(|| format!("missing or non-u64 field '{k}'"))
    }
    pub fn req_bool(&self, k: &str) -> Result<bool, String> {
        self.get(k)
            .and_then(Self::as_bool)
            .ok_or_else(|| format!("missing or non-bool field '{k}'"))
    }
    pub fn req_array(&self, k: &str) -> Result<&[JsonValue], String> {
        self.get(k)
            .and_then(Self::as_array)
            .ok_or_else(|| format!("missing or non-array field '{k}'"))
    }
    pub fn req_object(&self, k: &str) -> Result<&JsonValue, String> {
        match self.get(k) {
            Some(v @ Self::Object(_)) => Ok(v),
            _ => Err(format!("missing or non-object field '{k}'")),
        }
    }
    pub fn try_canonicalized(&self) -> Result<Self, JsonError> {
        self.canon_d(0)
    }
    fn canon_d(&self, d: usize) -> Result<Self, JsonError> {
        if d > MAX_NESTING_DEPTH {
            return Err(JsonError::new(
                0,
                "JSON serialization nesting depth exceeded",
            ));
        }
        match self {
            Self::Null | Self::Bool(_) | Self::Int(_) | Self::Uint(_) | Self::Str(_) => {
                Ok(self.clone())
            }
            Self::Array(xs) => xs
                .iter()
                .map(|i| i.canon_d(d + 1))
                .collect::<Result<Vec<_>, _>>()
                .map(Self::Array),
            Self::Object(es) => {
                let mut m = BTreeMap::new();
                for (k, v) in es {
                    m.insert(k.clone(), v.canon_d(d + 1)?);
                }
                Ok(Self::Object(m.into_iter().collect()))
            }
        }
    }
    pub fn canonicalized(&self) -> Self {
        self.try_canonicalized()
            .expect("JSON canonicalization exceeded MAX_NESTING_DEPTH")
    }
    pub fn try_to_canonical_string(&self) -> Result<String, JsonError> {
        let mut o = String::new();
        write_json(&self.try_canonicalized()?, 0, false, &mut o)?;
        Ok(o)
    }
    pub fn try_to_compact_string(&self) -> Result<String, JsonError> {
        let mut o = String::new();
        write_json(self, 0, false, &mut o)?;
        Ok(o)
    }
    pub fn try_to_pretty_string(&self) -> Result<String, JsonError> {
        let mut o = String::new();
        write_json(&self.try_canonicalized()?, 0, true, &mut o)?;
        Ok(o)
    }
    pub fn to_canonical_string(&self) -> String {
        self.try_to_canonical_string()
            .expect("JSON canonical serialization exceeded MAX_NESTING_DEPTH")
    }
    pub fn to_compact_string(&self) -> String {
        self.try_to_compact_string()
            .expect("JSON compact serialization exceeded MAX_NESTING_DEPTH")
    }
    pub fn to_pretty_string(&self) -> String {
        self.try_to_pretty_string()
            .expect("JSON pretty serialization exceeded MAX_NESTING_DEPTH")
    }
}

impl From<bool> for JsonValue {
    fn from(v: bool) -> Self {
        Self::Bool(v)
    }
}
impl From<i64> for JsonValue {
    fn from(v: i64) -> Self {
        Self::Int(v)
    }
}
impl From<u64> for JsonValue {
    fn from(v: u64) -> Self {
        Self::Uint(v)
    }
}
impl From<usize> for JsonValue {
    fn from(v: usize) -> Self {
        Self::Uint(v as u64)
    }
}
impl From<String> for JsonValue {
    fn from(v: String) -> Self {
        Self::Str(v)
    }
}
impl From<&str> for JsonValue {
    fn from(v: &str) -> Self {
        Self::Str(v.to_string())
    }
}

fn write_esc(s: &str, out: &mut String) {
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
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_json(
    val: &JsonValue,
    depth: usize,
    pretty: bool,
    out: &mut String,
) -> Result<(), JsonError> {
    if depth > MAX_NESTING_DEPTH {
        return Err(JsonError::new(
            0,
            "JSON serialization nesting depth exceeded",
        ));
    }
    let pad = |o: &mut String, n: usize| {
        for _ in 0..n {
            o.push_str("  ");
        }
    };
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        JsonValue::Int(v) => {
            let _ = write!(out, "{v}");
        }
        JsonValue::Uint(v) => {
            let _ = write!(out, "{v}");
        }
        JsonValue::Str(s) => write_esc(s, out),
        JsonValue::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return Ok(());
            }
            out.push('[');
            if pretty {
                out.push('\n');
            }
            for (i, item) in items.iter().enumerate() {
                if pretty {
                    pad(out, depth + 1);
                } else if i > 0 {
                    out.push(',');
                }
                write_json(item, depth + 1, pretty, out)?;
                if pretty {
                    if i + 1 < items.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
            }
            if pretty {
                pad(out, depth);
            }
            out.push(']');
        }
        JsonValue::Object(entries) => {
            if entries.is_empty() {
                out.push_str("{}");
                return Ok(());
            }
            out.push('{');
            if pretty {
                out.push('\n');
            }
            for (i, (k, v)) in entries.iter().enumerate() {
                if pretty {
                    pad(out, depth + 1);
                } else if i > 0 {
                    out.push(',');
                }
                write_esc(k, out);
                out.push_str(if pretty { ": " } else { ":" });
                write_json(v, depth + 1, pretty, out)?;
                if pretty {
                    if i + 1 < entries.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
            }
            if pretty {
                pad(out, depth);
            }
            out.push('}');
        }
    }
    Ok(())
}

pub fn parse_json(input: &str) -> Result<JsonValue, JsonError> {
    if input.len() > MAX_JSON_INPUT_BYTES {
        return Err(JsonError::new(
            0,
            format!(
                "JSON input size ({} bytes) exceeds maximum ({MAX_JSON_INPUT_BYTES})",
                input.len()
            ),
        ));
    }
    let mut p = Parser {
        src: input,
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    p.ws();
    let val = p.val()?;
    p.ws();
    if p.pos != p.bytes.len() {
        return Err(JsonError::new(
            p.pos,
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
    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }
    fn lit(&mut self, exp: &[u8], val: JsonValue) -> Result<JsonValue, JsonError> {
        if self.bytes[self.pos..].starts_with(exp) {
            self.pos += exp.len();
            Ok(val)
        } else {
            Err(JsonError::new(
                self.pos,
                format!("expected '{}'", String::from_utf8_lossy(exp)),
            ))
        }
    }
    fn val(&mut self) -> Result<JsonValue, JsonError> {
        self.ws();
        match self
            .peek()
            .ok_or_else(|| JsonError::new(self.pos, "unexpected end of input"))?
        {
            b'n' => self.lit(b"null", JsonValue::Null),
            b't' => self.lit(b"true", JsonValue::Bool(true)),
            b'f' => self.lit(b"false", JsonValue::Bool(false)),
            b'"' => self.str().map(JsonValue::Str),
            b'[' => self.arr(),
            b'{' => self.obj(),
            b'-' | b'0'..=b'9' => self.num(),
            other => Err(JsonError::new(
                self.pos,
                format!("unexpected byte 0x{other:02x}"),
            )),
        }
    }
    fn arr(&mut self) -> Result<JsonValue, JsonError> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(JsonError::new(self.pos, "JSON nesting depth exceeded"));
        }
        self.depth += 1;
        self.pos += 1;
        self.ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.val()?);
            self.ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(JsonError::new(self.pos, "expected ',' or ']' in array")),
            }
        }
    }
    fn obj(&mut self) -> Result<JsonValue, JsonError> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(JsonError::new(self.pos, "JSON nesting depth exceeded"));
        }
        self.depth += 1;
        self.pos += 1;
        self.ws();
        let (mut es, mut seen) = (Vec::new(), HashSet::new());
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Object(es));
        }
        loop {
            self.ws();
            let ks = self.pos;
            if self.peek() != Some(b'"') {
                return Err(JsonError::new(self.pos, "expected string key in object"));
            }
            let key = self.str()?;
            if !seen.insert(key.clone()) {
                return Err(JsonError::new(
                    ks,
                    format!("duplicate key '{key}' in JSON object"),
                ));
            }
            self.ws();
            if self.bump() != Some(b':') {
                return Err(JsonError::new(self.pos, "expected ':' after key"));
            }
            es.push((key, self.val()?));
            self.ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Object(es));
                }
                _ => return Err(JsonError::new(self.pos, "expected ',' or '}' in object")),
            }
        }
    }
    fn num(&mut self) -> Result<JsonValue, JsonError> {
        let start = self.pos;
        let neg = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JsonError::new(start, "leading zeros not allowed"));
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(JsonError::new(self.pos, "expected digit in number")),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            if self.peek() == Some(b'.') {
                self.pos += 1;
                if !matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JsonError::new(self.pos, "expected digit after '.'"));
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
            return Err(JsonError::new(
                start,
                format!(
                    "non-integer JSON number '{}' is not supported",
                    &self.src[start..self.pos]
                ),
            ));
        }
        let s = &self.src[start..self.pos];
        if neg {
            let v = s
                .parse::<i64>()
                .map_err(|_| JsonError::new(start, format!("i64 overflow: '{s}'")))?;
            Ok(if v == 0 {
                JsonValue::Uint(0)
            } else {
                JsonValue::Int(v)
            })
        } else {
            s.parse::<u64>()
                .map(JsonValue::Uint)
                .map_err(|_| JsonError::new(start, format!("u64 overflow: '{s}'")))
        }
    }
    fn str(&mut self) -> Result<String, JsonError> {
        let start = self.pos;
        if self.bump() != Some(b'"') {
            return Err(JsonError::new(start, "expected '\"'"));
        }
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    match self
                        .bump()
                        .ok_or_else(|| JsonError::new(self.pos, "unterminated escape"))?
                    {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.hex4()?;
                            let cp = if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err(JsonError::new(
                                        self.pos,
                                        "unpaired UTF-16 high surrogate",
                                    ));
                                }
                                self.pos += 2;
                                let lo = self.hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&lo) {
                                    return Err(JsonError::new(
                                        self.pos,
                                        "invalid UTF-16 low surrogate",
                                    ));
                                }
                                0x10000
                                    + (((u32::from(code) - 0xD800) << 10)
                                        | (u32::from(lo) - 0xDC00))
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(JsonError::new(
                                    self.pos,
                                    "unexpected UTF-16 low surrogate",
                                ));
                            } else {
                                u32::from(code)
                            };
                            out.push(char::from_u32(cp).ok_or_else(|| {
                                JsonError::new(self.pos, "invalid Unicode scalar")
                            })?);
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
                    return Err(JsonError::new(self.pos, "unescaped control byte in string"));
                }
                _ => {
                    let ch = self.src[self.pos..]
                        .chars()
                        .next()
                        .ok_or_else(|| JsonError::new(self.pos, "unexpected EOF"))?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(JsonError::new(start, "unterminated JSON string"))
    }
    fn hex4(&mut self) -> Result<u16, JsonError> {
        if self.pos + 4 > self.bytes.len() {
            return Err(JsonError::new(self.pos, "truncated \\uXXXX"));
        }
        let mut val = 0u16;
        for _ in 0..4 {
            let b = self.bytes[self.pos];
            self.pos += 1;
            let nib = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                _ => return Err(JsonError::new(self.pos - 1, "invalid hex in \\u")),
            };
            val = (val << 4) | u16::from(nib);
        }
        Ok(val)
    }
}
