use super::*;

#[test]
fn roundtrip_nested_and_canonical_key_order() {
    let val = JsonValue::object(vec![
        ("z", JsonValue::Int(-42)),
        ("a", JsonValue::Uint(u64::MAX)),
        ("m", JsonValue::Bool(true)),
        ("n", JsonValue::Null),
        (
            "nested",
            JsonValue::Array(vec![
                JsonValue::Str("hello\n\"world\"\\/\t\x01".to_string()),
                JsonValue::object(vec![
                    ("b", JsonValue::Uint(2)),
                    ("a", JsonValue::Uint(1)),
                ]),
            ]),
        ),
    ]);

    let canonical = val.to_canonical_string();
    assert_eq!(
        canonical,
        "{\"a\":18446744073709551615,\"m\":true,\"n\":null,\"nested\":[\"hello\\n\\\"world\\\"\\\\/\\t\\u0001\",{\"a\":1,\"b\":2}],\"z\":-42}"
    );

    let parsed = parse_json(&canonical).expect("canonical JSON should parse");
    assert_eq!(parsed, val.canonicalized());

    let pretty = val.to_pretty_string();
    let parsed_pretty = parse_json(&pretty).expect("pretty JSON should parse");
    assert_eq!(parsed_pretty, val.canonicalized());
}

#[test]
fn parses_unicode_escapes_and_surrogate_pairs() {
    let raw = r#"{"greek":"\u03bb","emoji":"\uD83D\uDE80","neg_min":-9223372036854775808,"zero":0}"#;
    let parsed = parse_json(raw).expect("unicode escapes should parse");
    assert_eq!(parsed.get("greek").and_then(JsonValue::as_str), Some("λ"));
    assert_eq!(parsed.get("emoji").and_then(JsonValue::as_str), Some("🚀"));
    assert_eq!(
        parsed.get("neg_min").and_then(JsonValue::as_i64),
        Some(i64::MIN)
    );
    assert_eq!(parsed.get("zero").and_then(JsonValue::as_u64), Some(0));
}

#[test]
fn rejects_malformed_json() {
    for bad in [
        "",
        "{",
        "[1,]",
        "{\"a\": 01}",
        "\"unterminated",
        "\"bad\\xescape\"",
        "\"\\uD800\"",
        "\"raw\nnewline\"",
        "true false",
        "1.5",
    ] {
        assert!(parse_json(bad).is_err(), "expected error for `{bad}`");
    }
}

#[test]
fn rejects_duplicate_object_keys() {
    let err1 = parse_json(r#"{"k": 1, "k": 2}"#).expect_err("duplicate key must fail");
    assert!(err1.message.contains("duplicate key 'k'"), "got: {err1}");

    // Unicode-escaped duplicate key must also be rejected!
    let err2 = parse_json(r#"{"nested": {"a": true, "\u0061": false}}"#)
        .expect_err("escaped duplicate key must fail");
    assert!(err2.message.contains("duplicate key 'a'"), "got: {err2}");

    // Same key in distinct sibling objects is valid.
    let ok = parse_json(r#"[{"k": 1}, {"k": 2}]"#).expect("distinct objects may share keys");
    assert_eq!(ok.as_array().unwrap().len(), 2);
}
