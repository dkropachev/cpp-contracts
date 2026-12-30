//! Deterministic canonical JSON serialization and SHA-256 verification helpers.

use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::error::SchemaError;

/// Recursively canonicalize a `serde_json::Value` by sorting all object keys
/// lexicographically while preserving array element ordering.
pub fn canonicalize_json_value(value: &Value) -> Value {
    let mut canonical = value.clone();
    canonical.sort_all_objects();
    canonical
}

// Reuse the owned tree from serialization. With serde_json's default
// sorted map the sort is a no-op. It also handles feature unification
// with a consumer that enables preserve_order.
fn canonical_value<T: Serialize + ?Sized>(value: &T) -> Result<Value, SchemaError> {
    let mut canonical = serde_json::to_value(value)?;
    canonical.sort_all_objects();
    Ok(canonical)
}

/// Serialize a value to compact canonical JSON (`sort_keys=True`, no extra whitespace).
pub fn to_canonical_json_string<T: Serialize + ?Sized>(value: &T) -> Result<String, SchemaError> {
    let canonical = canonical_value(value)?;
    Ok(serde_json::to_string(&canonical)?)
}

/// Serialize a value to pretty-printed canonical JSON with a trailing newline.
pub fn to_pretty_canonical_json_string<T: Serialize + ?Sized>(
    value: &T,
) -> Result<String, SchemaError> {
    into_pretty_canonical_json_string(serde_json::to_value(value)?)
}

/// Format an owned JSON tree in place, preserving the canonical trailing newline.
pub fn into_pretty_canonical_json_string(mut value: Value) -> Result<String, SchemaError> {
    value.sort_all_objects();
    let mut s = serde_json::to_string_pretty(&value)?;
    s.push('\n');
    Ok(s)
}

/// Compute the deterministic lowercase 64-hex SHA-256 digest of a value's
/// compact canonical JSON representation.
pub fn canonical_json_sha256<T: Serialize + ?Sized>(value: &T) -> Result<String, SchemaError> {
    let mut digest = Sha256::new();
    serde_json::to_writer(&mut digest, &canonical_value(value)?)?;
    Ok(hex::encode(digest.finalize()))
}

/// Return `true` iff `digest` is an exact lowercase 64-character SHA-256 hex string.
pub fn is_valid_sha256_hex(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha256_bytes;

    #[test]
    fn nested_keys_and_array_order_match_the_serialized_digest() {
        #[derive(Serialize)]
        struct Manifest<'a> {
            targets: Vec<Value>,
            label: &'a str,
        }
        let manifest = Manifest {
            targets: vec![
                serde_json::json!({"z": 3,"b": [{"last":null,"first":true}, 2, 1]}),
                serde_json::json!({"z": 0, "a": u64::MAX}),
            ],
            label: "π\n",
        };
        let expected = r#"{"label":"π\n","targets":[{"b":[{"first":true,"last":null},2,1],"z":3},{"a":18446744073709551615,"z":0}]}"#;
        let value = serde_json::to_value(&manifest).unwrap();
        let original = serde_json::to_string(&value).unwrap();
        let canonical = canonicalize_json_value(&value);
        assert_eq!(serde_json::to_string(&value).unwrap(), original);
        assert_eq!(serde_json::to_string(&canonical).unwrap(), expected);
        assert_eq!(to_canonical_json_string(&manifest).unwrap(), expected);
        assert_eq!(
            canonical_json_sha256(&manifest).unwrap(),
            sha256_bytes(expected.as_bytes())
        );
        assert_eq!(
            to_pretty_canonical_json_string(&manifest).unwrap(),
            format!("{}\n", serde_json::to_string_pretty(&canonical).unwrap())
        );
    }
}
