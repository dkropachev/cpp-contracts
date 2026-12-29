//! Cross-process reuse of scoped evidence. A digest from a trusted prior
//! invocation authorizes a specific snapshot. Nothing in the cache directory
//! itself can supply that authority. This store never issues full proof hits.
use crate::IncrementalError;
use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_valid_sha256_hex, read_regular_bytes,
    reject_symlink_ancestors, sha256_bytes, to_pretty_canonical_json_string,
};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::path::Path;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Snapshot<T> {
    schema_version: u32,
    context_sha256: String,
    evidence: T,
}

pub fn save<T: Serialize>(
    path: &Path,
    context: &impl Serialize,
    evidence: &T,
) -> Result<String, IncrementalError> {
    reject_symlink_ancestors(path, None)?;
    let encoded = to_pretty_canonical_json_string(&Snapshot {
        schema_version: 1,
        context_sha256: canonical_json_sha256(context)?,
        evidence,
    })?;
    atomic_write_text(path, &encoded)?;
    Ok(sha256_bytes(encoded.as_bytes()))
}

/// The caller supplies both the current static context and an adapter that
/// rechecks dynamic dependencies, including negative lookups and macro inputs.
pub fn restore<T: DeserializeOwned>(
    path: &Path,
    expected: &str,
    context: &impl Serialize,
    recheck: impl FnOnce(&T) -> Result<(), IncrementalError>,
) -> Result<T, IncrementalError> {
    reject_symlink_ancestors(path, None)?;
    let bytes = read_regular_bytes(path)?;
    if !is_valid_sha256_hex(expected) || sha256_bytes(&bytes) != expected {
        return Err(IncrementalError::Integrity(
            "scoped evidence digest mismatch".into(),
        ));
    }
    let saved: Snapshot<T> = serde_json::from_slice(&bytes)?;
    if saved.schema_version != 1 || saved.context_sha256 != canonical_json_sha256(context)? {
        return Err(IncrementalError::Integrity(
            "scoped evidence inputs changed".into(),
        ));
    }
    recheck(&saved.evidence)?;
    Ok(saved.evidence)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn only_pinned_fresh_evidence_survives_a_restart() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("checks.json");
        let checks = vec!["ready".to_string()];
        let pin = save(&path, &("compiler", 1), &checks).unwrap();
        let reload = |pin: &str, version, fresh: bool| {
            restore(&path, pin, &("compiler", version), |v: &Vec<String>| {
                assert_eq!(v, &checks);
                fresh
                    .then_some(())
                    .ok_or_else(|| IncrementalError::Integrity("header changed".into()))
            })
        };
        assert_eq!(reload(&pin, 1, true).unwrap(), checks);
        assert!(reload(&pin, 2, true).is_err());
        assert!(reload(&pin, 1, false).is_err());
        assert!(reload(&"0".repeat(64), 1, true).is_err());
        let other = save(&path, &("compiler", 1), &vec!["other"]).unwrap();
        assert_ne!(pin, other);
        assert!(reload(&pin, 1, true).is_err());
        fs::remove_file(&path).unwrap();
        assert!(reload(&pin, 1, true).is_err());
    }
}
