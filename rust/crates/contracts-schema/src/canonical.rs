//! Deterministic canonical JSON serialization and SHA-256 verification helpers.

use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::BTreeMap;

use crate::error::SchemaError;
use crate::fs_safe::sha256_bytes;

/// Recursively canonicalize a `serde_json::Value` by sorting all object keys
/// lexicographically while preserving array element ordering.
pub fn canonicalize_json_value(value: &Value) -> Value {
    match value {
        Value::Object(map) => {
            let mut sorted = BTreeMap::new();
            for (k, v) in map {
                sorted.insert(k.clone(), canonicalize_json_value(v));
            }
            let mut out = Map::with_capacity(sorted.len());
            for (k, v) in sorted {
                out.insert(k, v);
            }
            Value::Object(out)
        }
        Value::Array(items) => Value::Array(items.iter().map(canonicalize_json_value).collect()),
        other => other.clone(),
    }
}

/// Serialize a value to compact canonical JSON (`sort_keys=True`, no extra whitespace).
pub fn to_canonical_json_string<T: Serialize + ?Sized>(value: &T) -> Result<String, SchemaError> {
    let raw = serde_json::to_value(value)?;
    let canonical = canonicalize_json_value(&raw);
    Ok(serde_json::to_string(&canonical)?)
}

/// Serialize a value to pretty-printed canonical JSON with a trailing newline.
pub fn to_pretty_canonical_json_string<T: Serialize + ?Sized>(
    value: &T,
) -> Result<String, SchemaError> {
    let raw = serde_json::to_value(value)?;
    let canonical = canonicalize_json_value(&raw);
    let mut s = serde_json::to_string_pretty(&canonical)?;
    s.push('\n');
    Ok(s)
}

/// Compute the deterministic lowercase 64-hex SHA-256 digest of a value's
/// compact canonical JSON representation.
pub fn canonical_json_sha256<T: Serialize + ?Sized>(value: &T) -> Result<String, SchemaError> {
    let json = to_canonical_json_string(value)?;
    Ok(sha256_bytes(json.as_bytes()))
}

/// Return `true` iff `digest` is an exact lowercase 64-character SHA-256 hex string.
pub fn is_valid_sha256_hex(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
