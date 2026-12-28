//! Proofs use compact JSON. Job receipts use spaces after separators.
//! Both sort keys, escape non-ASCII characters and preserve wide integers.
use crate::Result;
use serde::Serialize;
use serde_json::{ser::Formatter, Serializer, Value};
use sha2::{Digest, Sha256};
use std::io::{self, Write};

struct Wire {
    compact: bool,
}

impl Wire {
    fn comma(&self, w: &mut (impl Write + ?Sized), first: bool) -> io::Result<()> {
        if first {
            Ok(())
        } else {
            w.write_all(if self.compact { b"," } else { b", " })
        }
    }
}

impl Formatter for Wire {
    fn begin_array_value<W: ?Sized + Write>(&mut self, w: &mut W, first: bool) -> io::Result<()> {
        self.comma(w, first)
    }
    fn begin_object_key<W: ?Sized + Write>(&mut self, w: &mut W, first: bool) -> io::Result<()> {
        self.comma(w, first)
    }
    fn begin_object_value<W: ?Sized + Write>(&mut self, w: &mut W) -> io::Result<()> {
        w.write_all(if self.compact { b":" } else { b": " })
    }
    fn write_string_fragment<W: ?Sized + Write>(
        &mut self,
        w: &mut W,
        text: &str,
    ) -> io::Result<()> {
        let mut start = 0;
        for (i, c) in text.char_indices() {
            if c >= '\u{7f}' {
                w.write_all(&text.as_bytes()[start..i])?;
                for unit in c.encode_utf16(&mut [0, 0]) {
                    write!(w, "\\u{unit:04x}")?;
                }
                start = i + c.len_utf8();
            }
        }
        w.write_all(&text.as_bytes()[start..])
    }
    fn write_number_str<W: ?Sized + Write>(&mut self, w: &mut W, n: &str) -> io::Result<()> {
        if let Some((base, exp)) = n.split_once(['e', 'E']) {
            let e = exp.parse::<i32>().map_err(io::Error::other)?;
            write!(w, "{base}e{e:+03}")
        } else {
            w.write_all(n.as_bytes())
        }
    }
}

fn hash(value: &Value, compact: bool) -> Result<String> {
    let mut bytes = Vec::new();
    value
        .serialize(&mut Serializer::with_formatter(
            &mut bytes,
            Wire { compact },
        ))
        .map_err(|e| e.to_string())?;
    Ok(hex::encode(Sha256::digest(&bytes)))
}

pub fn canonical_digest(value: &Value) -> Result<String> {
    hash(value, true)
}

pub fn digest(value: &Value) -> Result<String> {
    hash(value, false)
}
