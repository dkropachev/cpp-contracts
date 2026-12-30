//! Read one Clang declaration. Alternating JSON objects and arrays in a
//! template-heavy translation unit can exceed serde_json's default depth.
//! Enforce a fixed bound before parsing on a stack sized for deeper nodes.
use serde::{de::Error as _, Deserialize};
use serde_json::{Deserializer, Error, Value};
use std::collections::BTreeMap;
use std::path::Path;

const MAX_NESTING: usize = 256;

/// A prefilter only. Preserve decimal prefix hits, even in malformed chunks,
/// so the same declarations reach parsing and exact location checks.
#[derive(Default)]
pub(super) struct OffsetIndex(Vec<String>);

impl OffsetIndex {
    pub(super) fn by_file<'a>(
        offsets: impl Iterator<Item = (&'a Path, u64)>,
    ) -> BTreeMap<&'a Path, Self> {
        let mut files = BTreeMap::<_, Self>::new();
        for (path, offset) in offsets {
            files.entry(path).or_default().0.push(offset.to_string());
        }
        for Self(keys) in files.values_mut() {
            keys.sort_unstable();
            // Every hit on "123" is already a hit on "12". Removing longer
            // keys leaves disjoint prefix ranges for binary search.
            keys.dedup_by(|later, earlier| later.starts_with(earlier.as_str()));
        }
        files
    }

    pub(super) fn matches(&self, text: &str) -> bool {
        const MARKER: &str = r#""offset": "#;
        text.match_indices(MARKER).any(|(start, _)| {
            let suffix = &text[start + MARKER.len()..];
            let end = self.0.partition_point(|key| key.as_str() <= suffix);
            end > 0 && suffix.starts_with(&self.0[end - 1])
        })
    }
}

fn nesting(text: &str) -> Result<usize, Error> {
    let (mut depth, mut peak) = (0usize, 0usize);
    let (mut quoted, mut escaped) = (false, false);
    for byte in text.bytes() {
        match byte {
            _ if escaped => escaped = false,
            b'\\' if quoted => escaped = true,
            b'"' => quoted = !quoted,
            _ if quoted => (),
            b'{' | b'[' => {
                depth += 1;
                if depth > MAX_NESTING {
                    return Err(Error::custom("Clang declaration nesting exceeds 256"));
                }
                peak = peak.max(depth);
            }
            b'}' | b']' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| Error::custom("unexpected closing delimiter"))?;
            }
            _ => (),
        }
    }
    Ok(peak)
}

pub(super) fn declaration(text: &str) -> Result<Value, Error> {
    bounded(text, |mut reader| {
        let value = Value::deserialize(&mut reader)?;
        reader.end()?;
        Ok(value)
    })
}

/// Read the stream of JSON roots emitted by a filtered Clang AST dump.
/// Apply the depth limit independently of how many roots were returned.
pub fn declarations(text: &str) -> Result<Vec<Value>, Error> {
    bounded(text, |reader| reader.into_iter().collect())
}

fn bounded<T: Send>(
    text: &str,
    parse: impl FnOnce(Deserializer<serde_json::de::StrRead<'_>>) -> Result<T, Error> + Send,
) -> Result<T, Error> {
    if nesting(text)? < 100 {
        return parse(Deserializer::from_str(text));
    }
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                let mut reader = Deserializer::from_str(text);
                reader.disable_recursion_limit();
                parse(reader)
            })
            .map_err(Error::custom)?
            .join()
            .map_err(|_| Error::custom("Clang declaration parser failed"))?
    })
}

#[test]
fn accepts_deep_clang_records_but_keeps_a_bound() {
    let record = |n: usize| format!("{}null{}", r#"{"inner":["#.repeat(n), "]}".repeat(n));
    assert!(declaration(&record(128)).is_ok());
    assert!(declaration(&record(129)).is_err());
    let stream = record(80) + " []";
    assert!(declaration(&stream).is_err());
    assert_eq!(declarations(&stream).unwrap().len(), 2);
    assert!(declarations(&("[] ".to_string() + &record(129))).is_err());
    assert!(declarations(&(stream + " {")).is_err());
    assert!(declaration(&record(80).replace("null", "]")).is_err());
    let quoted = serde_json::json!({"text":"\\\"[]{}\\\\".repeat(512)}).to_string();
    assert_eq!(nesting(&quoted).unwrap(), 1);
    assert!(declaration(&quoted).is_ok());
}

#[test]
fn offset_prefilter_matches_literal_substrings() {
    let file = Path::new("a");
    let offsets = [12345, 123, 0, 1234, 123, u64::MAX];
    let index = OffsetIndex::by_file(offsets.into_iter().map(|n| (file, n)));
    for text in [
        r#""offset": 12399, "file": "x""#,
        r#""offset": 12, "offset": 00"#,
        r#""offset": "offset": 18446744073709551616"#,
        r#""offset": 184467440737095516159"#,
        r#""offset":123, "offset":  123, "offset": +123"#,
        r#""offset": -123, "offset": "#,
        r#"λ"offset": "offset": 123"#,
    ] {
        assert_eq!(
            index[file].matches(text),
            offsets
                .iter()
                .any(|n| text.contains(&format!(r#""offset": {n}"#))),
            "{text}"
        );
    }
}

#[test]
fn late_offset_hit_in_a_large_declaration() {
    let file = Path::new("a");
    let index = OffsetIndex::by_file((5000..5512).rev().map(|n| (file, n)));
    let mut text = r#""offset": 42, "#.repeat(1542);
    assert!(!index[file].matches(&text));
    text.push_str(r#""offset": 5000"#);
    assert!(index[file].matches(&text));
}
