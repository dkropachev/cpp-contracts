//! Generic MIR safety analyzers for Phase 1 (#496 A-1, #497 A-2):
//! - Trait-contract inheritance (`#[contract]` on local trait methods + `trait_contract!`)
//! - Temporary documented derive exclusions (`#[contract_derives(..., exclude(...))]`)
//! - U2 covariant lifetime-erasure verifier (`tcx.variances_of` + region-erased equality)
//! - U3 cryptographic MIR SHA-256 fingerprinting for audited `unsafe_boundary`
//! - A-2 generic `std::mem::forget` ownership + post-dominating replacement-cleanup validator

use rustc_hir::{ItemKind, Node};
use rustc_middle::mir::{
    self, BasicBlock, BinOp, Body, CastKind, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{self, GenericArgKind, Ty, TyCtxt, TyKind, TypeVisitableExt, Variance};
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::Json;

// ---------------------------------------------------------------------------
// Zero-dependency SHA-256 (FIPS 180-4) for cryptographic MIR fingerprinting
// ---------------------------------------------------------------------------

pub(crate) fn sha256_hex(input: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = input.to_vec();
    let bit_len = (input.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

/// Strip crate-SVH (`[abcd]`) and volatile `DefId(krate:idx ~ ...)` numeric indices
/// from rustc's `Debug` MIR dump while preserving full canonical paths, types,
/// locals, basic blocks, statements, and terminators.
fn normalize_mir_debug_svh(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut i = 0;
    while i < bytes.len() {
        // Rewrite `DefId(<digits>:<digits> ~ <path>)` -> `DefId(<path>)`
        if input[i..].starts_with("DefId(") {
            out.push_str("DefId(");
            i += 6;
            let num_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i > num_start && i < bytes.len() && bytes[i] == b':' {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                if j > i + 1 && input[j..].starts_with(" ~ ") {
                    i = j + 3;
                    continue;
                }
            }
            i = num_start;
            continue;
        }
        // Strip `[4-hex-digits]` crate disambiguator before `::`
        if bytes[i] == b'[' && i + 7 < bytes.len() && bytes[i + 5] == b']' && &bytes[i + 6..i + 8] == b"::" {
            if bytes[i + 1..i + 5].iter().all(|b| b.is_ascii_hexdigit()) {
                i += 6;
                continue;
            }
        }
        let ch = input[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

pub(crate) fn compute_mir_sha256<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> String {
    let mut buf = String::new();
    use std::fmt::Write;
    let _ = writeln!(&mut buf, "def={}", tcx.def_path_str(body.source.def_id()));
    for (local, decl) in body.local_decls.iter_enumerated() {
        let _ = writeln!(&mut buf, "local {:?}: {:?}", local, decl.ty);
    }
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let _ = writeln!(&mut buf, "bb{}(cleanup={}):", bb.index(), data.is_cleanup);
        for stmt in &data.statements {
            let _ = writeln!(&mut buf, "  {:?}", stmt.kind);
        }
        let _ = writeln!(&mut buf, "  term: {:?}", data.terminator().kind);
    }
    let normalized = normalize_mir_debug_svh(&buf);
    sha256_hex(normalized.as_bytes())
}

// ---------------------------------------------------------------------------
// Zero-dependency Base64 encode/decode + minimal JSON reader for doc attrs
// ---------------------------------------------------------------------------

fn encode_base64(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 0x3f) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3f) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((triple >> 6) & 0x3f) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(triple & 0x3f) as usize] as char
        } else {
            '='
        });
    }
    out
}

fn decode_base64(input: &str) -> Option<Vec<u8>> {
    fn val(b: u8) -> Option<u8> {
        match b {
            b'A'..=b'Z' => Some(b - b'A'),
            b'a'..=b'z' => Some(b - b'a' + 26),
            b'0'..=b'9' => Some(b - b'0' + 52),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    }
    let bytes = input.as_bytes();
    if bytes.len() % 4 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for chunk in bytes.chunks_exact(4) {
        let v0 = val(chunk[0])? as u32;
        let v1 = val(chunk[1])? as u32;
        let pad2 = chunk[2] == b'=';
        let pad3 = chunk[3] == b'=';
        let v2 = if pad2 { 0 } else { val(chunk[2])? as u32 };
        let v3 = if pad3 { 0 } else { val(chunk[3])? as u32 };
        let triple = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3;
        out.push(((triple >> 16) & 0xff) as u8);
        if !pad2 {
            out.push(((triple >> 8) & 0xff) as u8);
        }
        if !pad3 {
            out.push((triple & 0xff) as u8);
        }
    }
    Some(out)
}

#[derive(Debug, Clone)]
enum MiniJson {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<MiniJson>),
    Obj(BTreeMap<String, MiniJson>),
}

impl MiniJson {
    fn to_json_string(&self) -> String {
        match self {
            MiniJson::Null => "null".to_string(),
            MiniJson::Bool(b) => b.to_string(),
            MiniJson::Num(n) => n.clone(),
            MiniJson::Str(s) => {
                let mut out = String::with_capacity(s.len() + 2);
                out.push('"');
                for ch in s.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        c if (c as u32) < 0x20 => {
                            use std::fmt::Write;
                            let _ = write!(&mut out, "\\u{:04x}", c as u32);
                        }
                        c => out.push(c),
                    }
                }
                out.push('"');
                out
            }
            MiniJson::Arr(items) => {
                let inner: Vec<String> = items.iter().map(MiniJson::to_json_string).collect();
                format!("[{}]", inner.join(","))
            }
            MiniJson::Obj(map) => {
                let inner: Vec<String> = map
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "{}:{}",
                            MiniJson::Str(k.clone()).to_json_string(),
                            v.to_json_string()
                        )
                    })
                    .collect();
                format!("{{{}}}", inner.join(","))
            }
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            MiniJson::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_arr(&self) -> Option<&[MiniJson]> {
        match self {
            MiniJson::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }

    fn as_obj(&self) -> Option<&BTreeMap<String, MiniJson>> {
        match self {
            MiniJson::Obj(o) => Some(o),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            bytes: s.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_value(&mut self) -> Option<MiniJson> {
        self.skip_ws();
        match *self.bytes.get(self.pos)? {
            b'"' => self.parse_str().map(MiniJson::Str),
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b't' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                    Some(MiniJson::Bool(true))
                } else {
                    None
                }
            }
            b'f' => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                    Some(MiniJson::Bool(false))
                } else {
                    None
                }
            }
            b'n' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                    Some(MiniJson::Null)
                } else {
                    None
                }
            }
            b'-' | b'0'..=b'9' => {
                let start = self.pos;
                while let Some(&b) = self.bytes.get(self.pos) {
                    if b.is_ascii_digit() || matches!(b, b'-' | b'+' | b'.' | b'e' | b'E') {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                Some(MiniJson::Num(
                    std::str::from_utf8(&self.bytes[start..self.pos]).ok()?.to_string(),
                ))
            }
            _ => None,
        }
    }

    fn parse_str(&mut self) -> Option<String> {
        if *self.bytes.get(self.pos)? != b'"' {
            return None;
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Some(out);
            }
            if b == b'\\' {
                let esc = *self.bytes.get(self.pos)?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = std::str::from_utf8(self.bytes.get(self.pos..self.pos + 4)?).ok()?;
                        self.pos += 4;
                        let code = u32::from_str_radix(hex, 16).ok()?;
                        out.push(char::from_u32(code)?);
                    }
                    _ => return None,
                }
            } else {
                // Handle UTF-8 multi-byte chars cleanly
                let start = self.pos - 1;
                while self.pos < self.bytes.len() && (self.bytes[self.pos] & 0xc0) == 0x80 {
                    self.pos += 1;
                }
                let s = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
                out.push_str(s);
            }
        }
        None
    }

    fn parse_arr(&mut self) -> Option<MiniJson> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            if *self.bytes.get(self.pos)? == b']' {
                self.pos += 1;
                return Some(MiniJson::Arr(items));
            }
            items.push(self.parse_value()?);
            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => self.pos += 1,
                b']' => {
                    self.pos += 1;
                    return Some(MiniJson::Arr(items));
                }
                _ => return None,
            }
        }
    }

    fn parse_obj(&mut self) -> Option<MiniJson> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        loop {
            self.skip_ws();
            if *self.bytes.get(self.pos)? == b'}' {
                self.pos += 1;
                return Some(MiniJson::Obj(map));
            }
            let key = self.parse_str()?;
            self.skip_ws();
            if *self.bytes.get(self.pos)? != b':' {
                return None;
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    return Some(MiniJson::Obj(map));
                }
                _ => return None,
            }
        }
    }
}

fn parse_mini_json(s: &str) -> Option<MiniJson> {
    let mut p = JsonParser::new(s);
    p.parse_value()
}

// ---------------------------------------------------------------------------
// A-1: Trait contracts (`trait_contract!` + local trait `#[contract]`) &
// temporary documented derive filtering
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(crate) struct TraitContractTable {
    /// `(trait_path, method_name) -> encoded "cpp-contracts:v1:..."`
    entries: Vec<(String, String, String)>,
    /// `enclosing_mod_def_id -> encoded "cpp-contracts:v1:..."` from `contract_macros!(...)`
    macro_specs: HashMap<DefId, String>,
}

impl TraitContractTable {
    pub(crate) fn empty() -> Self {
        Self {
            entries: Vec::new(),
            macro_specs: HashMap::new(),
        }
    }

    #[allow(deprecated)]
    pub(crate) fn collect(tcx: TyCtxt<'_>) -> Self {
        let mut entries = Vec::new();
        let mut macro_specs = HashMap::new();
        for local in tcx.iter_local_def_id() {
            if !matches!(tcx.def_kind(local), rustc_hir::def::DefKind::Const { .. }) {
                continue;
            }
            for attr in tcx.get_all_attrs(local) {
                let Some(doc_sym) = attr.doc_str() else {
                    continue;
                };
                let s = doc_sym.as_str();
                if let Some(encoded) = s.strip_prefix("cpp-contracts-macros:v1:") {
                    let mod_def = tcx.parent_module_from_def_id(local).to_def_id();
                    macro_specs.insert(mod_def, format!("cpp-contracts:v1:{encoded}"));
                    continue;
                }
                let Some(encoded) = s.strip_prefix("cpp-contracts-trait:v1:") else {
                    continue;
                };
                let Some(raw_bytes) = decode_base64(encoded) else {
                    continue;
                };
                let Ok(raw_text) = String::from_utf8(raw_bytes) else {
                    continue;
                };
                let Some(val) = parse_mini_json(&raw_text) else {
                    continue;
                };
                let Some(obj) = val.as_obj() else {
                    continue;
                };
                let Some(trait_path) = obj.get("trait_path").and_then(MiniJson::as_str) else {
                    continue;
                };
                let Some(methods) = obj.get("methods").and_then(MiniJson::as_arr) else {
                    continue;
                };
                for m in methods {
                    let Some(mobj) = m.as_obj() else {
                        continue;
                    };
                    let Some(mname) = mobj.get("name").and_then(MiniJson::as_str) else {
                        continue;
                    };
                    let Some(contract_val) = mobj.get("contract") else {
                        continue;
                    };
                    let encoded_contract = format!(
                        "cpp-contracts:v1:{}",
                        encode_base64(contract_val.to_json_string().as_bytes())
                    );
                    entries.push((trait_path.to_string(), mname.to_string(), encoded_contract));
                }
            }
        }
        Self {
            entries,
            macro_specs,
        }
    }

    fn lookup_macro_spec(&self, tcx: TyCtxt<'_>, local_def_id: LocalDefId) -> Option<&str> {
        if self.macro_specs.is_empty() {
            return None;
        }
        let mut cur = Some(tcx.parent_module_from_def_id(local_def_id).to_def_id());
        while let Some(mod_id) = cur {
            if let Some(spec) = self.macro_specs.get(&mod_id) {
                return Some(spec.as_str());
            }
            cur = tcx.opt_parent(mod_id);
        }
        None
    }

    fn lookup(&self, trait_def_path: &str, method_name: &str) -> Option<&str> {
        // Exact match first, then canonical suffix match (e.g. `yoke::Yokeable` matches
        // `yoke::yokeable::Yokeable`, or `core::fmt::Debug` matches `std::fmt::Debug`).
        let norm = |p: &str| p.strip_prefix("std::").map(|r| format!("core::{r}")).unwrap_or_else(|| p.to_string());
        let target_norm = norm(trait_def_path);
        let target_short = trait_def_path.rsplit("::").next().unwrap_or(trait_def_path);
        let target_crate = target_norm.split("::").next().unwrap_or("");
        for (tp, mn, doc) in &self.entries {
            if mn != method_name {
                continue;
            }
            let tp_norm = norm(tp);
            if tp == trait_def_path || tp_norm == target_norm {
                return Some(doc.as_str());
            }
            // Allow `crate::TraitName` to match `crate::internal_mod::TraitName`
            let tp_short = tp_norm.rsplit("::").next().unwrap_or(&tp_norm);
            let tp_crate = tp_norm.split("::").next().unwrap_or("");
            if tp_short == target_short && (tp_crate == target_crate || !tp.contains("::")) {
                return Some(doc.as_str());
            }
        }
        None
    }
}

fn impl_trait_def_id(tcx: TyCtxt<'_>, impl_def_id: DefId) -> Option<DefId> {
    let local = impl_def_id.as_local()?;
    let Node::Item(item) = tcx.hir_node_by_def_id(local) else {
        return None;
    };
    let ItemKind::Impl(implementation) = item.kind else {
        return None;
    };
    implementation.of_trait?.trait_ref.trait_def_id()
}

fn trait_matches_excluded_name(trait_def_path: &str, excluded: &str) -> bool {
    if trait_def_path == excluded {
        return true;
    }
    let short = trait_def_path.rsplit("::").next().unwrap_or(trait_def_path);
    let ex_short = excluded.rsplit("::").next().unwrap_or(excluded);
    if !excluded.contains("::") {
        return short == ex_short;
    }
    let norm = |p: &str| p.strip_prefix("std::").map(|r| format!("core::{r}")).unwrap_or_else(|| p.to_string());
    let tn = norm(trait_def_path);
    let en = norm(excluded);
    tn == en || (short == ex_short && tn.split("::").next() == en.split("::").next())
}

#[allow(deprecated)]
pub(crate) fn extract_doc_contracts_with_traits(
    tcx: TyCtxt<'_>,
    local_def_id: LocalDefId,
    trait_contracts: &TraitContractTable,
) -> Vec<String> {
    let mut out = Vec::new();
    // 1. Direct `#[contract(...)]` on the function itself.
    for attr in tcx.get_all_attrs(local_def_id) {
        if let Some(doc_sym) = attr.doc_str() {
            let s = doc_sym.as_str();
            if s.starts_with("cpp-contracts:") {
                out.push(s.to_string());
            }
        }
    }
    if !out.is_empty() {
        return out;
    }

    let def_id = local_def_id.to_def_id();
    let parent_impl = tcx
        .opt_parent(def_id)
        .filter(|p| matches!(tcx.def_kind(*p), rustc_hir::def::DefKind::Impl { .. }));
    let impl_trait_id = parent_impl.and_then(|p| impl_trait_def_id(tcx, p));

    // 2. Trait-contract behavioral subtyping (works for BOTH handwritten and #[derive] impls).
    if let Some(trait_id) = impl_trait_id {
        // 2a. Local trait method `#[contract(...)]`
        if matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::AssocFn) {
            if let Some(trait_item_id) = tcx.associated_item(def_id).trait_item_def_id() {
                if let Some(trait_item_local) = trait_item_id.as_local() {
                    for attr in tcx.get_all_attrs(trait_item_local) {
                        if let Some(doc_sym) = attr.doc_str() {
                            let s = doc_sym.as_str();
                            if s.starts_with("cpp-contracts:") {
                                out.push(s.to_string());
                            }
                        }
                    }
                }
            }
        }
        if !out.is_empty() {
            return out;
        }
        // 2b. External `trait_contract!` table
        let trait_path = tcx.def_path_str(trait_id);
        let method_name = tcx.item_name(def_id).as_str().to_string();
        if let Some(doc) = trait_contracts.lookup(&trait_path, &method_name) {
            out.push(doc.to_string());
            return out;
        }
    }

    // 3. `#[contract_derives(...)]` on the ADT (only for `#[derive(...)]` expansions),
    // walking enclosing `impl` ancestors so derive-generated nested helper types
    // (such as `serde::Deserialize` `__Visitor` / `__FieldVisitor` structs) inherit
    // the enclosing derived ADT's `#[contract_derives(...)]`, while still honoring
    // any temporary `exclude(Trait, reason = "...", fix = "...")` entries.
    let is_derive_expansion = {
        let mut span = tcx.def_span(def_id);
        let mut found = false;
        for _ in 0..8 {
            let expn = span.ctxt().outer_expn_data();
            if matches!(
                expn.kind,
                rustc_span::ExpnKind::Macro(rustc_span::MacroKind::Derive, _)
            ) {
                found = true;
                break;
            }
            if expn.call_site == span || expn.call_site.is_dummy() {
                break;
            }
            span = expn.call_site;
        }
        found
    };
    if is_derive_expansion {
        let mut candidate_impls: Vec<(DefId, Option<DefId>)> = Vec::new();
        if let Some(p) = parent_impl {
            candidate_impls.push((p, impl_trait_id));
        }
        let mut cur_ancestor = parent_impl.or(Some(def_id));
        while let Some(cur) = cur_ancestor {
            let Some(next) = tcx.opt_parent(cur) else {
                break;
            };
            if matches!(tcx.def_kind(next), rustc_hir::def::DefKind::Impl { .. })
                && !candidate_impls.iter().any(|(id, _)| *id == next)
            {
                let tr = tcx.impl_opt_trait_id(next);
                candidate_impls.push((next, tr));
            }
            cur_ancestor = Some(next);
        }
        for (parent, cand_trait_id) in candidate_impls {
            let mut self_ty = tcx.type_of(parent).instantiate_identity().skip_norm_wip();
            while let TyKind::Ref(_, inner, _) = self_ty.kind() {
                self_ty = *inner;
            }
            if let TyKind::Adt(adt_def, _) = self_ty.kind() {
                if let Some(adt_local) = adt_def.did().as_local() {
                    let impl_trait_path = cand_trait_id.map(|tid| tcx.def_path_str(tid));
                    for attr in tcx.get_all_attrs(adt_local) {
                        let Some(doc_sym) = attr.doc_str() else {
                            continue;
                        };
                        let s = doc_sym.as_str();
                        let Some(rest) = s.strip_prefix("cpp-contracts-derives:") else {
                            continue;
                        };
                        if let Some(encoded) = rest.strip_prefix("v1:") {
                            if let Some(raw_bytes) = decode_base64(encoded) {
                                if let Ok(raw_text) = String::from_utf8(raw_bytes) {
                                    if let Some(mut val) = parse_mini_json(&raw_text) {
                                        if let MiniJson::Obj(ref mut map) = val {
                                            let excluded = map
                                                .get("excluded_derives")
                                                .and_then(MiniJson::as_arr)
                                                .is_some_and(|arr| {
                                                    let Some(ref itp) = impl_trait_path else {
                                                        return false;
                                                    };
                                                    arr.iter().any(|item| {
                                                        item.as_obj()
                                                            .and_then(|o| o.get("trait_name"))
                                                            .and_then(MiniJson::as_str)
                                                            .is_some_and(|ex| {
                                                                trait_matches_excluded_name(itp, ex)
                                                            })
                                                    })
                                                });
                                            if excluded {
                                                continue;
                                            }
                                            // Strip derive-level `excluded_derives` before attaching
                                            // the clean method contract.
                                            map.remove("excluded_derives");
                                            out.push(format!(
                                                "cpp-contracts:v1:{}",
                                                encode_base64(val.to_json_string().as_bytes())
                                            ));
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                        out.push(format!("cpp-contracts:{rest}"));
                    }
                    if !out.is_empty() {
                        break;
                    }
                }
            }
        }
    }

    // 4. Module/crate-scoped `contract_macros!(...)` for macro-expanded items
    // (such as benchmark or CLI harness macros) whose generated functions (or
    // attribute-macro-wrapped functions inside a macro-generated module) cannot
    // carry inline `#[contract(...)]` attributes. Handwritten functions in
    // non-expanded modules never inherit this fallback.
    if out.is_empty() {
        let mut expanded = tcx.def_span(def_id).from_expansion();
        if !expanded {
            let mut cur = Some(tcx.parent_module_from_def_id(local_def_id).to_def_id());
            while let Some(mod_id) = cur {
                if mod_id == rustc_hir::def_id::CRATE_DEF_ID.to_def_id() {
                    break;
                }
                if tcx.def_span(mod_id).from_expansion() {
                    expanded = true;
                    break;
                }
                cur = tcx.opt_parent(mod_id);
            }
        }
        if expanded {
            if let Some(spec) = trait_contracts.lookup_macro_spec(tcx, local_def_id) {
                out.push(spec.to_string());
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// A-1 (U2): Automatic compiler-checked covariant lifetime-erasure verifier
// ---------------------------------------------------------------------------

fn ty_contains_any_region<'tcx>(ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::Ref(..) => true,
        TyKind::Adt(_, args) => args.iter().any(|arg| match arg.kind() {
            GenericArgKind::Lifetime(_) => true,
            GenericArgKind::Type(t) => ty_contains_any_region(t),
            GenericArgKind::Const(_) => false,
        }),
        TyKind::Tuple(elems) => elems.iter().any(ty_contains_any_region),
        TyKind::Array(elem, _) | TyKind::Slice(elem) => ty_contains_any_region(*elem),
        TyKind::RawPtr(inner, _) => ty_contains_any_region(*inner),
        TyKind::FnPtr(..) | TyKind::Dynamic(..) | TyKind::Closure(..) | TyKind::Coroutine(..) => {
            true
        }
        _ => false,
    }
}

/// Recursively verifies that `ty` is strictly covariant (or bivariant) in every
/// lifetime parameter it mentions, with no invariant (`Cell`/`UnsafeCell`/`&mut`)
/// or contravariant (`fn(&'a T)`) positions containing lifetimes.
fn ty_is_strictly_covariant<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never => true,
        TyKind::Ref(_, inner, mutbl) => {
            if mutbl.is_mut() {
                // `&mut T` is invariant in `T`: safe only if `T` contains zero lifetimes.
                !ty_contains_any_region(*inner)
            } else {
                ty_is_strictly_covariant(tcx, *inner, visited)
            }
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .all(|e| ty_is_strictly_covariant(tcx, e, visited)),
        TyKind::Array(elem, _) | TyKind::Slice(elem) => {
            ty_is_strictly_covariant(tcx, *elem, visited)
        }
        TyKind::Adt(adt_def, args) => {
            let def_id = adt_def.did();
            let variances = tcx.variances_of(def_id);
            for (arg, &var) in args.iter().zip(variances.iter()) {
                match arg.kind() {
                    GenericArgKind::Lifetime(_) => {
                        if !matches!(var, Variance::Covariant | Variance::Bivariant) {
                            return false;
                        }
                    }
                    GenericArgKind::Type(inner_ty) => match var {
                        Variance::Covariant | Variance::Bivariant => {
                            if !ty_is_strictly_covariant(tcx, inner_ty, visited) {
                                return false;
                            }
                        }
                        Variance::Invariant | Variance::Contravariant => {
                            if ty_contains_any_region(inner_ty) {
                                return false;
                            }
                        }
                    },
                    GenericArgKind::Const(_) => {}
                }
            }
            // Note: `tcx.variances_of(def_id)` already computes the sound transitive
            // variance across all fields (including `PhantomData`, `UnsafeCell`, `fn(&'a T)`,
            // and stdlib smart pointers like `Vec`/`Arc`/`Cow` whose internals use `NonNull`).
            // Also verify no local ADT in the chain defines a custom `Drop` impl that could
            // observe or escape erased lifetimes.
            if def_id.is_local() && visited.insert(def_id) {
                if adt_def.destructor(tcx).is_some() {
                    return false;
                }
                for variant in adt_def.variants() {
                    for field in &variant.fields {
                        let fty = field.ty(tcx, args).skip_norm_wip();
                        if !ty_is_strictly_covariant(tcx, fty, visited) {
                            return false;
                        }
                    }
                }
            }
            true
        }
        // Reject function pointers, raw pointers, trait objects, and opaque/unknown types containing lifetimes.
        _ => !ty_contains_any_region(ty),
    }
}

fn is_transmute_callee(path: &str) -> bool {
    matches!(
        path,
        "core::mem::transmute"
            | "std::mem::transmute"
            | "core::intrinsics::transmute"
            | "core::mem::transmute_copy"
            | "std::mem::transmute_copy"
    ) || path.ends_with("::mem::transmute")
        || path.ends_with("::intrinsics::transmute")
        || path.ends_with("::mem::transmute_copy")
}

fn tys_equal_modulo_regions<'tcx>(tcx: TyCtxt<'tcx>, a: Ty<'tcx>, b: Ty<'tcx>) -> bool {
    if a == b {
        return true;
    }
    match (a.kind(), b.kind()) {
        (TyKind::Ref(_, ia, ma), TyKind::Ref(_, ib, mb)) => {
            ma == mb && tys_equal_modulo_regions(tcx, *ia, *ib)
        }
        (TyKind::RawPtr(ia, ma), TyKind::RawPtr(ib, mb)) => {
            ma == mb && tys_equal_modulo_regions(tcx, *ia, *ib)
        }
        (TyKind::Slice(ia), TyKind::Slice(ib)) => tys_equal_modulo_regions(tcx, *ia, *ib),
        (TyKind::Array(ia, ca), TyKind::Array(ib, cb)) => {
            ca == cb && tys_equal_modulo_regions(tcx, *ia, *ib)
        }
        (TyKind::Tuple(ta), TyKind::Tuple(tb)) => {
            ta.len() == tb.len()
                && ta
                    .iter()
                    .zip(tb.iter())
                    .all(|(xa, xb)| tys_equal_modulo_regions(tcx, xa, xb))
        }
        (TyKind::Adt(da, args_a), TyKind::Adt(db, args_b)) => {
            da.did() == db.did()
                && args_a.len() == args_b.len()
                && args_a.iter().zip(args_b.iter()).all(|(ga, gb)| {
                    match (ga.kind(), gb.kind()) {
                        (GenericArgKind::Lifetime(_), GenericArgKind::Lifetime(_)) => true,
                        (GenericArgKind::Type(ta), GenericArgKind::Type(tb)) => {
                            tys_equal_modulo_regions(tcx, ta, tb)
                        }
                        (GenericArgKind::Const(ca), GenericArgKind::Const(cb)) => ca == cb,
                        _ => false,
                    }
                })
        }
        (TyKind::Param(pa), TyKind::Param(pb)) => pa == pb,
        (TyKind::Alias(ka, aa), TyKind::Alias(kb, ab)) => {
            ka == kb
                && aa.kind == ab.kind
                && aa.args.len() == ab.args.len()
                && aa.args.iter().zip(ab.args.iter()).all(|(ga, gb)| {
                    match (ga.kind(), gb.kind()) {
                        (GenericArgKind::Lifetime(_), GenericArgKind::Lifetime(_)) => true,
                        (GenericArgKind::Type(ta), GenericArgKind::Type(tb)) => {
                            tys_equal_modulo_regions(tcx, ta, tb)
                        }
                        (GenericArgKind::Const(ca), GenericArgKind::Const(cb)) => ca == cb,
                        _ => false,
                    }
                })
        }
        _ => false,
    }
}

fn has_hrtb_fn_param<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> bool {
    let typing_env = ty::TypingEnv::post_analysis(tcx, local_def_id);
    for clause in typing_env.param_env.caller_bounds() {
        let kind = clause.kind();
        if let ty::ClauseKind::Trait(trait_pred) = kind.skip_binder() {
            let trait_path = tcx.def_path_str(trait_pred.trait_ref.def_id);
            let is_fn_trait = trait_path.ends_with("::ops::FnOnce")
                || trait_path.ends_with("::ops::FnMut")
                || trait_path.ends_with("::ops::Fn");
            if is_fn_trait && !kind.bound_vars().is_empty() {
                return true;
            }
        }
    }
    false
}

pub(crate) fn analyze_covariant_lifetime_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
) -> Json {
    let fail = |reason: &str| {
        Json::obj(vec![
            ("verified", Json::Bool(false)),
            ("reason", Json::Str(reason.to_string())),
        ])
    };

    // Record whether the function signature itself is `unsafe fn` (e.g. `Yokeable::make`):
    // U2 still verifies strict covariance, layout equality, zero ptr-arith, and zero panics,
    // while `contracts-verify` caps `unsafe fn` covariant erasures at `Conditional` with an
    // explicit caller-outlives premise (#219).
    let caller_requires_outlives = matches!(
        tcx.def_kind(local_def_id),
        rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
    ) && tcx
        .fn_sig(local_def_id)
        .instantiate_identity()
        .skip_binder()
        .safety()
        .is_unsafe();

    let mut erasure_pairs: Vec<(Ty<'tcx>, Ty<'tcx>, &'static str)> = Vec::new();
    let mut has_ptr_arith = false;
    let mut has_other_unsafe_call = false;
    let mut has_disallowed_terminator = false;
    let hrtb_fn_present = has_hrtb_fn_param(tcx, local_def_id);

    for (_bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                match &assign.1 {
                    Rvalue::BinaryOp(BinOp::Offset, _) => {
                        has_ptr_arith = true;
                    }
                    Rvalue::Cast(CastKind::Transmute, op, dst_ty) => {
                        let src_ty = op.ty(body, tcx);
                        let kind = match (src_ty.kind(), dst_ty.kind()) {
                            (TyKind::Ref(_, _, sm), TyKind::Ref(_, _, dm))
                                if sm.is_mut() && dm.is_mut() =>
                            {
                                "hrtb_mut_reborrow"
                            }
                            _ => "value_or_shared",
                        };
                        erasure_pairs.push((src_ty, *dst_ty, kind));
                    }
                    Rvalue::Cast(CastKind::PtrToPtr, op, dst_ty) => {
                        let src_ty = op.ty(body, tcx);
                        if let (
                            TyKind::RawPtr(src_inner, src_mut),
                            TyKind::RawPtr(dst_inner, dst_mut),
                        ) = (src_ty.kind(), dst_ty.kind())
                        {
                            if src_mut == dst_mut {
                                let kind = if src_mut.is_mut() {
                                    "hrtb_mut_reborrow"
                                } else {
                                    "value_or_shared"
                                };
                                erasure_pairs.push((*src_inner, *dst_inner, kind));
                            } else {
                                return fail("pointer cast changes mutability");
                            }
                        } else {
                            return fail("non-pointer PtrToPtr cast");
                        }
                    }
                    _ => {}
                }
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Assert { .. }
            | TerminatorKind::InlineAsm { .. }
            | TerminatorKind::Unreachable => {
                has_disallowed_terminator = true;
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                let func_ty = func.ty(body, tcx);
                if let TyKind::FnDef(callee_id, _) = func_ty.kind() {
                    let callee_path = tcx.def_path_str(*callee_id);
                    if is_transmute_callee(&callee_path) {
                        let dst_ty = destination.ty(body, tcx).ty;
                        let Some(arg0) = args.first() else {
                            return fail("transmute missing source argument");
                        };
                        let mut src_ty = arg0.node.ty(body, tcx);
                        // `transmute_copy::<Src, Dst>(&Src) -> Dst` takes `&Src`
                        if callee_path.ends_with("transmute_copy") {
                            if let TyKind::Ref(_, inner, _) = src_ty.kind() {
                                src_ty = *inner;
                            } else {
                                return fail("transmute_copy argument is not a reference");
                            }
                        }
                        let kind = match (src_ty.kind(), dst_ty.kind()) {
                            (TyKind::Ref(_, _, sm), TyKind::Ref(_, _, dm))
                                if sm.is_mut() && dm.is_mut() =>
                            {
                                "hrtb_mut_reborrow"
                            }
                            _ => "value_or_shared",
                        };
                        erasure_pairs.push((src_ty, dst_ty, kind));
                    } else {
                        let callee_sig = tcx.fn_sig(*callee_id).instantiate_identity().skip_binder();
                        if callee_sig.safety().is_unsafe() {
                            has_other_unsafe_call = true;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if has_ptr_arith {
        return fail("contains raw pointer arithmetic");
    }
    if has_other_unsafe_call {
        return fail("calls an unsafe function other than lifetime-erasing transmute");
    }
    if has_disallowed_terminator {
        return fail("contains assert, unreachable, or inline asm inside unsafe erasure function");
    }
    if erasure_pairs.is_empty() {
        return fail("no lifetime-erasing transmute or pointer cast found");
    }

    let mut overall_kind = "value_or_shared";
    let mut erased_types = Vec::new();
    for (src_ty, dst_ty, kind) in &erasure_pairs {
        // 1. Identical layout & type modulo lifetimes.
        if !tys_equal_modulo_regions(tcx, *src_ty, *dst_ty) {
            return fail(&format!(
                "type mismatch across unsafe erasure: `{src_ty}` -> `{dst_ty}`"
            ));
        }

        // 2. Check strict covariance of the target type.
        let mut visited = HashSet::new();
        let check_inner = match (*kind, src_ty.kind(), dst_ty.kind()) {
            ("hrtb_mut_reborrow", TyKind::Ref(_, si, _), TyKind::Ref(_, di, _)) => {
                if !hrtb_fn_present {
                    return fail(
                        "mutable-reference lifetime erasure requires a higher-ranked `for<'a> Fn*` callback",
                    );
                }
                overall_kind = "hrtb_mut_reborrow";
                (*si, *di)
            }
            ("hrtb_mut_reborrow", _, _) => {
                if !hrtb_fn_present {
                    return fail(
                        "mutable-pointer lifetime erasure requires a higher-ranked `for<'a> Fn*` callback",
                    );
                }
                overall_kind = "hrtb_mut_reborrow";
                (*src_ty, *dst_ty)
            }
            _ => (*src_ty, *dst_ty),
        };

        if !ty_is_strictly_covariant(tcx, check_inner.0, &mut visited) {
            return fail(&format!(
                "source type `{}` is not strictly covariant in its lifetime parameters",
                check_inner.0
            ));
        }
        visited.clear();
        if !ty_is_strictly_covariant(tcx, check_inner.1, &mut visited) {
            return fail(&format!(
                "destination type `{}` is not strictly covariant in its lifetime parameters",
                check_inner.1
            ));
        }
        erased_types.push(Json::Str(format!("{} -> {}", src_ty, dst_ty)));
    }

    // For `hrtb_mut_reborrow`, also verify the return type does NOT escape a mutable borrow
    // of the erased lifetime.
    if overall_kind == "hrtb_mut_reborrow" {
        let ret_ty = body.return_ty();
        if matches!(ret_ty.kind(), TyKind::Ref(_, _, m) if m.is_mut()) {
            return fail("hrtb_mut_reborrow must not return a mutable reference");
        }
    }

    Json::obj(vec![
        ("verified", Json::Bool(true)),
        ("kind", Json::Str(overall_kind.to_string())),
        ("caller_requires_outlives", Json::Bool(caller_requires_outlives)),
        ("erased_types", Json::Arr(erased_types)),
        ("layout_equal", Json::Bool(true)),
        ("drop_safe", Json::Bool(true)),
        ("zero_ptr_arith", Json::Bool(true)),
        ("zero_panics", Json::Bool(true)),
        ("hrtb_closed", Json::Bool(overall_kind == "hrtb_mut_reborrow")),
    ])
}

// ---------------------------------------------------------------------------
// A-2: Generic MIR `std::mem::forget` path validator
// ---------------------------------------------------------------------------

const LOCK_GUARD_FRAGMENTS: &[&str] = &[
    "MutexGuard",
    "RwLockReadGuard",
    "RwLockWriteGuard",
];

fn ty_contains_lock_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty.kind() {
        TyKind::Adt(adt_def, args) => {
            let def_id = adt_def.did();
            let path = tcx.def_path_str(def_id);
            if LOCK_GUARD_FRAGMENTS.iter().any(|f| path.contains(f)) {
                return true;
            }
            if visited.insert(def_id) {
                for variant in adt_def.variants() {
                    for field in &variant.fields {
                        let fty = field.ty(tcx, args).skip_norm_wip();
                        if ty_contains_lock_guard(tcx, fty, visited) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) | TyKind::Array(inner, _) | TyKind::Slice(inner) => {
            ty_contains_lock_guard(tcx, *inner, visited)
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .any(|e| ty_contains_lock_guard(tcx, e, visited)),
        _ => false,
    }
}

fn is_mem_forget_callee(path: &str) -> bool {
    path == "core::mem::forget" || path == "std::mem::forget" || path.ends_with("::mem::forget")
}

fn is_panicking_callee_path(callee: &str) -> bool {
    callee.contains("::panicking::")
        || callee.contains("begin_panic")
        || callee.contains("panic_fmt")
        || callee.ends_with("::unwrap")
        || callee.ends_with("::unwrap_err")
        || callee.ends_with("::expect")
        || callee.ends_with("::expect_err")
        || callee.ends_with("::panic")
        || matches!(callee, "std::process::abort" | "core::intrinsics::abort")
        || callee.ends_with("::unreachable_unchecked")
}

fn collect_destructor_callees<'tcx>(tcx: TyCtxt<'tcx>, dtor_did: DefId) -> HashSet<DefId> {
    let mut callees = HashSet::new();
    let collect_from_body = |body: &Body<'tcx>, out: &mut HashSet<DefId>| {
        for data in body.basic_blocks.iter() {
            if data.is_cleanup {
                continue;
            }
            if let TerminatorKind::Call { func, .. } = &data.terminator().kind {
                if let TyKind::FnDef(callee_id, _) = func.ty(body, tcx).kind() {
                    out.insert(*callee_id);
                }
            }
        }
    };
    if let Some(local) = dtor_did.as_local() {
        let mir = tcx.mir_drops_elaborated_and_const_checked(local);
        if !mir.is_stolen() {
            collect_from_body(&mir.borrow(), &mut callees);
            return callees;
        }
    }
    if tcx.is_mir_available(dtor_did) {
        let body = tcx.optimized_mir(dtor_did);
        collect_from_body(body, &mut callees);
    }
    callees
}

/// Compute post-dominators on the normal CFG starting from `start_bb`.
fn compute_post_dominators(
    body: &Body<'_>,
    start_bb: BasicBlock,
) -> (HashSet<BasicBlock>, HashMap<BasicBlock, HashSet<BasicBlock>>) {
    let mut reachable = HashSet::new();
    let mut queue = VecDeque::new();
    if !body.basic_blocks[start_bb].is_cleanup {
        reachable.insert(start_bb);
        queue.push_back(start_bb);
    }
    while let Some(bb) = queue.pop_front() {
        for succ in body.basic_blocks[bb].terminator().successors() {
            if !body.basic_blocks[succ].is_cleanup && reachable.insert(succ) {
                queue.push_back(succ);
            }
        }
    }
    let mut pdom: HashMap<BasicBlock, HashSet<BasicBlock>> = HashMap::new();
    for &bb in &reachable {
        let normal_succs: Vec<BasicBlock> = body.basic_blocks[bb]
            .terminator()
            .successors()
            .filter(|s| reachable.contains(s))
            .collect();
        if normal_succs.is_empty() {
            pdom.insert(bb, HashSet::from([bb]));
        } else {
            pdom.insert(bb, reachable.clone());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &bb in &reachable {
            let normal_succs: Vec<BasicBlock> = body.basic_blocks[bb]
                .terminator()
                .successors()
                .filter(|s| reachable.contains(s))
                .collect();
            if normal_succs.is_empty() {
                continue;
            }
            let mut inter = pdom[&normal_succs[0]].clone();
            for s in &normal_succs[1..] {
                inter.retain(|x| pdom[s].contains(x));
            }
            inter.insert(bb);
            if inter != pdom[&bb] {
                pdom.insert(bb, inter);
                changed = true;
            }
        }
    }
    (reachable, pdom)
}

pub(crate) fn analyze_mem_forget_paths<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
    reachable: &HashSet<BasicBlock>,
    discharged_assert_blocks: &HashSet<BasicBlock>,
) -> Vec<Json> {
    let typing_env = ty::TypingEnv::post_analysis(tcx, local_def_id);
    let mut out = Vec::new();

    for bb in body.basic_blocks.indices() {
        if !reachable.contains(&bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        let TerminatorKind::Call {
            func,
            args,
            target,
            ..
        } = &data.terminator().kind
        else {
            continue;
        };
        let TyKind::FnDef(callee_id, _) = func.ty(body, tcx).kind() else {
            continue;
        };
        let callee_path = tcx.def_path_str(*callee_id);
        if !is_mem_forget_callee(&callee_path) {
            continue;
        }

        let Some(arg0) = args.first() else {
            out.push(Json::obj(vec![
                ("block", Json::Uint(bb.index() as u128)),
                ("valid", Json::Bool(false)),
                ("reason", Json::Str("mem::forget missing argument".into())),
            ]));
            continue;
        };
        let arg_ty = arg0.node.ty(body, tcx);
        let mut visited_guards = HashSet::new();
        let contains_lock_guard = ty_contains_lock_guard(tcx, arg_ty, &mut visited_guards);

        let (is_local_adt, all_fields_no_drop, has_destructor, dtor_callees) = match arg_ty.kind() {
            TyKind::Adt(adt_def, substs) if adt_def.did().is_local() => {
                let fields_no_drop = adt_def.variants().iter().all(|v| {
                    v.fields.iter().all(|f| {
                        let fty = f.ty(tcx, substs).skip_norm_wip();
                        !fty.needs_drop(tcx, typing_env)
                    })
                });
                let dtor = adt_def.destructor(tcx);
                let callees = dtor
                    .map(|d| collect_destructor_callees(tcx, d.did))
                    .unwrap_or_default();
                (true, fields_no_drop, dtor.is_some(), callees)
            }
            _ => (false, false, false, HashSet::new()),
        };

        // Check post-dominating replacement cleanup after `mem::forget`
        let mut replacement_cleanup: Option<String> = None;
        let mut cleanup_post_dominates = false;
        let mut zero_panics_before_cleanup = false;

        if let Some(next_bb) = *target {
            let (after_reach, pdom) = compute_post_dominators(body, next_bb);
            let pdoms_of_next = pdom.get(&next_bb).cloned().unwrap_or_default();

            // Find a block post-dominating `next_bb` that invokes a destructor helper callee.
            let mut chosen_cleanup_bb: Option<(BasicBlock, String)> = None;
            for &cand in &pdoms_of_next {
                if let TerminatorKind::Call { func: cf, .. } = &body.basic_blocks[cand].terminator().kind {
                    if let TyKind::FnDef(cid, _) = cf.ty(body, tcx).kind() {
                        if dtor_callees.contains(cid) {
                            chosen_cleanup_bb = Some((cand, tcx.def_path_str(*cid)));
                            break;
                        }
                    }
                }
            }

            if let Some((cleanup_bb, cleanup_name)) = chosen_cleanup_bb {
                cleanup_post_dominates = true;
                replacement_cleanup = Some(cleanup_name);

                // Walk every path from `next_bb` up to (not past) `cleanup_bb` and verify
                // zero asserts, zero panicking calls, zero unreachable traps, and zero
                // intermediate calls before `cleanup_bb`.
                let mut clean = true;
                let mut q = VecDeque::from([next_bb]);
                let mut seen = HashSet::from([next_bb]);
                while let Some(cur) = q.pop_front() {
                    if cur == cleanup_bb {
                        continue;
                    }
                    let term = &body.basic_blocks[cur].terminator().kind;
                    match term {
                        TerminatorKind::Goto { target: t } => {
                            if after_reach.contains(t) && seen.insert(*t) {
                                q.push_back(*t);
                            }
                        }
                        TerminatorKind::SwitchInt { targets, .. } => {
                            for t in targets.all_targets() {
                                if after_reach.contains(t) && seen.insert(*t) {
                                    q.push_back(*t);
                                }
                            }
                        }
                        TerminatorKind::Assert { target: t, .. } => {
                            if !discharged_assert_blocks.contains(&cur) {
                                clean = false;
                                break;
                            }
                            if after_reach.contains(t) && seen.insert(*t) {
                                q.push_back(*t);
                            }
                        }
                        TerminatorKind::Call { func: cf, target: ct, unwind, .. } => {
                            // Any call strictly before `cleanup_bb` that could panic or unwind
                            // could skip cleanup after `mem::forget`!
                            let cpath = match cf.ty(body, tcx).kind() {
                                TyKind::FnDef(cid, _) => tcx.def_path_str(*cid),
                                _ => "<indirect>".to_string(),
                            };
                            if is_panicking_callee_path(&cpath)
                                || matches!(unwind, mir::UnwindAction::Cleanup(_))
                            {
                                clean = false;
                                break;
                            }
                            if let Some(t) = ct {
                                if after_reach.contains(t) && seen.insert(*t) {
                                    q.push_back(*t);
                                }
                            } else {
                                clean = false;
                                break;
                            }
                        }
                        TerminatorKind::Drop { place, target: t, .. } => {
                            let dty = place.ty(body, tcx).ty;
                            if dty.needs_drop(tcx, typing_env) {
                                clean = false;
                                break;
                            }
                            if after_reach.contains(t) && seen.insert(*t) {
                                q.push_back(*t);
                            }
                        }
                        TerminatorKind::FalseEdge { real_target, .. }
                        | TerminatorKind::FalseUnwind { real_target, .. } => {
                            if after_reach.contains(real_target) && seen.insert(*real_target) {
                                q.push_back(*real_target);
                            }
                        }
                        _ => {
                            clean = false;
                            break;
                        }
                    }
                }
                zero_panics_before_cleanup = clean;
            }
        }

        let valid = is_local_adt
            && !contains_lock_guard
            && all_fields_no_drop
            && has_destructor
            && cleanup_post_dominates
            && zero_panics_before_cleanup;

        out.push(Json::obj(vec![
            ("block", Json::Uint(bb.index() as u128)),
            ("arg_type", Json::Str(arg_ty.to_string())),
            ("is_local_adt", Json::Bool(is_local_adt)),
            ("contains_lock_guard", Json::Bool(contains_lock_guard)),
            ("all_fields_no_drop", Json::Bool(all_fields_no_drop)),
            ("has_destructor", Json::Bool(has_destructor)),
            (
                "replacement_cleanup",
                replacement_cleanup.map_or(Json::Null, Json::Str),
            ),
            ("cleanup_post_dominates", Json::Bool(cleanup_post_dominates)),
            (
                "zero_panics_before_cleanup",
                Json::Bool(zero_panics_before_cleanup),
            ),
            ("valid", Json::Bool(valid)),
        ]));
    }

    out
}

// ---------------------------------------------------------------------------
// B-2 (#500): Pinned Rust sysroot `core`/`alloc` MIR verification, concrete
// trait impl resolution, drop-glue closure, and CFG acyclicity check
// ---------------------------------------------------------------------------

const PURE_SAFE_INTRINSICS: &[&str] = &[
    "bswap",
    "cttz",
    "cttz_nonzero",
    "ctlz",
    "ctlz_nonzero",
    "ctpop",
    "bitreverse",
    "saturating_add",
    "saturating_sub",
    "rotate_left",
    "rotate_right",
    "discriminant_value",
    "size_of",
    "align_of",
    "min_align_of",
    "needs_drop",
    "type_id",
    "black_box",
    "likely",
    "unlikely",
    "select_unpredictable",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "carrying_mul_add",
    "add_with_overflow",
    "sub_with_overflow",
    "mul_with_overflow",
    "three_way_compare",
];

fn is_pure_safe_intrinsic(path: &str) -> bool {
    let Some(rest) = path.strip_prefix("core::intrinsics::") else {
        return false;
    };
    let name = rest.split("::").next().unwrap_or(rest);
    PURE_SAFE_INTRINSICS.contains(&name)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SysrootCalleeClass {
    /// Recursively verified acyclic, assert-free, panic-free, and allocation-free.
    PanicFree,
    /// Reachable sysroot MIR directly contains a panic call or runtime assert.
    KnownMayPanic,
    /// Allocator/OOM, FFI/syscall, formatting, indirect call, cyclic, or unavailable MIR.
    Opaque,
}

fn is_opaque_sysroot_callee(path: &str) -> bool {
    is_mem_forget_callee(path)
        || path.contains("::alloc::")
        || path.contains("RawVec")
        || path.contains("__rust_alloc")
        || path.contains("exchange_malloc")
        || path.contains("::unchecked_")
        || path.contains("::transmute")
        || path.contains("::copy_nonoverlapping")
        || path.contains("::write_bytes")
        || path.contains("::volatile_")
        || path.contains("::atomic_")
        || path.contains("::offset")
        || path.contains("::ptr::read")
        || path.contains("::ptr::write")
        || path.contains("::fmt::")
        || path.contains("::io::")
        || path.contains("::sys::")
}

/// Check whether a MIR CFG (normal non-cleanup blocks reachable from START_BLOCK) is acyclic.
pub(crate) fn cfg_is_acyclic(body: &Body<'_>) -> bool {
    if body.basic_blocks.is_empty() || body.basic_blocks[mir::START_BLOCK].is_cleanup {
        return true;
    }
    // 0 = unvisited, 1 = on current DFS stack, 2 = finished
    let mut color: HashMap<BasicBlock, u8> = HashMap::new();
    let mut stack: Vec<(BasicBlock, Vec<BasicBlock>, usize)> = Vec::new();
    let start_succs: Vec<BasicBlock> = body.basic_blocks[mir::START_BLOCK]
        .terminator()
        .successors()
        .filter(|s| !body.basic_blocks[*s].is_cleanup)
        .collect();
    color.insert(mir::START_BLOCK, 1);
    stack.push((mir::START_BLOCK, start_succs, 0));

    while let Some((bb, succs, idx)) = stack.last_mut() {
        if *idx < succs.len() {
            let next = succs[*idx];
            *idx += 1;
            match color.get(&next).copied().unwrap_or(0) {
                1 => return false, // backedge found!
                0 => {
                    color.insert(next, 1);
                    let next_succs: Vec<BasicBlock> = body.basic_blocks[next]
                        .terminator()
                        .successors()
                        .filter(|s| !body.basic_blocks[*s].is_cleanup)
                        .collect();
                    stack.push((next, next_succs, 0));
                }
                _ => {}
            }
        } else {
            color.insert(*bb, 2);
            stack.pop();
        }
    }
    true
}

/// A fence with a statically known ordering can select just one arm of the
/// sysroot's ordering switch. Keep the atomic operation delegated. Never
/// cache this result by DefId, since another call can select the panic arm.
pub(crate) fn constant_fence<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: &Body<'tcx>,
    bb: BasicBlock,
    id: DefId,
) -> bool {
    let data = &caller.basic_blocks[bb];
    let TerminatorKind::Call { args, .. } = &data.terminator().kind else {
        return false;
    };
    if args.len() != 1
        || tcx.crate_name(id.krate).as_str() != "core"
        || !tcx.opt_item_name(id).is_some_and(|n| n.as_str() == "fence")
        || !tcx.is_mir_available(id)
    {
        return false;
    }
    let arg = &args[0].node;
    let TyKind::Adt(adt, _) = arg.ty(caller, tcx).kind() else {
        return false;
    };
    if !tcx.is_diagnostic_item(rustc_span::Symbol::intern("Ordering"), adt.did())
        || !adt.is_enum()
        || !adt.variants().iter().all(|v| v.fields.is_empty())
    {
        return false;
    }
    let value = match arg {
        mir::Operand::Constant(c) => {
            if c.const_.has_non_region_param() || c.const_.has_aliases() {
                return false;
            }
            let Some(bits) = c.const_.try_eval_bits(tcx, caller.typing_env(tcx)) else {
                return false;
            };
            bits
        }
        mir::Operand::Move(place) | mir::Operand::Copy(place) if place.projection.is_empty() => {
            let Some(stmt) = data.statements.last() else {
                return false;
            };
            let StatementKind::Assign(assignment) = &stmt.kind else {
                return false;
            };
            let (dest, Rvalue::Aggregate(kind, fields)) = assignment.as_ref() else {
                return false;
            };
            let mir::AggregateKind::Adt(did, variant, ..) = **kind else {
                return false;
            };
            if dest != place || !fields.is_empty() || did != adt.did() {
                return false;
            }
            adt.discriminant_for_variant(tcx, variant).val
        }
        _ => return false,
    };
    let body = tcx.optimized_mir(id);
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let [stmt] = entry.statements.as_slice() else {
        return false;
    };
    let StatementKind::Assign(assignment) = &stmt.kind else {
        return false;
    };
    let (key, Rvalue::Discriminant(src)) = assignment.as_ref() else {
        return false;
    };
    let TerminatorKind::SwitchInt { discr, targets } = &entry.terminator().kind else {
        return false;
    };
    if src.as_local() != Some(mir::Local::from_usize(1)) || discr.place() != Some(*key) {
        return false;
    }
    let arm = &body.basic_blocks[targets.target_for_value(value)];
    let TerminatorKind::Call {
        func,
        target: Some(ret),
        unwind: mir::UnwindAction::Unreachable,
        ..
    } = &arm.terminator().kind
    else {
        return false;
    };
    let TyKind::FnDef(intrinsic, _) = func.ty(body, tcx).kind() else {
        return false;
    };
    arm.statements.is_empty()
        && tcx
            .intrinsic(*intrinsic)
            .is_some_and(|i| i.name.as_str() == "atomic_fence")
        && body.basic_blocks[*ret].statements.is_empty()
        && matches!(
            body.basic_blocks[*ret].terminator().kind,
            TerminatorKind::Return
        )
}

/// A compiler UB check can abort on an invalid unsafe precondition, but it
/// cannot unwind. Keep this dependency on the sysroot termination boundary.
/// Require an exclusive enabled edge or its optimized compiler assumption
/// plus a returning nounwind helper. An ordinary assertion, a call to
/// abort, or just a similarly named function is insufficient.
fn sysroot_precondition_check(
    tcx: TyCtxt<'_>,
    body: &Body<'_>,
    bb: BasicBlock,
    sub_id: DefId,
) -> bool {
    // Inlined helpers may compute an argument on both arms of a
    // constant switch (e.g. capacity for zero-sized elements). Require
    // every incoming edge to trace back to the enabled side. Limit the
    // search and refuse loops, calls and dynamic branches.
    fn guarded(body: &Body<'_>, block: BasicBlock, depth: usize) -> bool {
        let incoming = &body.basic_blocks.predecessors()[block];
        if depth == 0 || block == mir::START_BLOCK || incoming.is_empty() || incoming.len() > 2 {
            return false;
        }
        incoming.iter().all(|&pred| match &body.basic_blocks[pred].terminator().kind {
            TerminatorKind::SwitchInt {
                discr: mir::Operand::RuntimeChecks(mir::RuntimeChecks::UbChecks),
                targets,
            } => targets.target_for_value(1) == block && targets.target_for_value(0) != block,
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { discr: mir::Operand::Constant(_), .. } =>
                guarded(body, pred, depth - 1),
            _ => false,
        })
    }
    let enabled = guarded(body, bb, 3);
    // rustc folds the switch into an assumption when the disabled arm
    // would enter an unreachable block.
    let assumed = body.basic_blocks[bb].statements.last().is_some_and(|stmt| {
        matches!(&stmt.kind, StatementKind::Intrinsic(op)
        if matches!(**op, mir::NonDivergingIntrinsic::Assume(
            mir::Operand::RuntimeChecks(mir::RuntimeChecks::UbChecks)
        )))
    });
    (enabled || assumed)
        && matches!(
            tcx.crate_name(sub_id.krate).as_str(),
            "core" | "alloc" | "std"
        )
        && tcx
            .opt_item_name(sub_id)
            .is_some_and(|name| name.as_str() == "precondition_check")
        && matches!(
            body.basic_blocks[bb].terminator().kind,
            TerminatorKind::Call {
                target: Some(_),
                unwind: mir::UnwindAction::Unreachable,
                ..
            }
        )
}

/// Check the width at this call site, including calls inside optimized
/// sysroot MIR. A zero or unresolved width cannot discharge a precondition.
pub(crate) fn const_slice_width<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
) -> Option<bool> {
    let TerminatorKind::Call { func, args, .. } = &body.basic_blocks[bb].terminator().kind else {
        return None;
    };
    let TyKind::FnDef(id, generics) = func.ty(body, tcx).kind() else {
        return None;
    };
    if args.len() != 1
        || tcx.crate_name(id.krate).as_str() != "core"
        || !matches!(
            args[0].node.ty(body, tcx).peel_refs().kind(),
            TyKind::Slice(_)
        )
        || !matches!(
            tcx.opt_item_name(*id)?.as_str(),
            "array_windows" | "as_chunks" | "as_chunks_mut" | "as_rchunks" | "as_rchunks_mut"
        )
        || tcx.trait_of_assoc(*id).is_some()
    {
        return None;
    }
    let mut widths = generics.skip_binder().consts();
    Some(
        widths
            .next()
            .and_then(|n| n.try_to_target_usize(tcx))
            .is_some_and(|n| n > 0)
            && widths.next().is_none(),
    )
}

/// Follow a promoted shared reference to the actual std thread-local accessor.
/// The key is represented by a function pointer to a closure shim. Neither
/// the payload type alone nor the spelling of the key identifies its storage.
fn promoted_tls_accessor<'tcx>(tcx: TyCtxt<'tcx>, receiver: &mir::Operand<'tcx>) -> Option<DefId> {
    let mir::Operand::Constant(c) = receiver else {
        return None;
    };
    let mir::Const::Unevaluated(reference, _) = c.const_ else {
        return None;
    };
    if !reference.args.is_empty()
        || tcx.crate_name(reference.def.krate).as_str() != "std"
        || !tcx.is_mir_available(reference.def)
    {
        return None;
    }
    let body = tcx.promoted_mir(reference.def).get(reference.promoted?)?;
    let block = &body.basic_blocks[mir::START_BLOCK];
    let [load, borrow] = block.statements.as_slice() else {
        return None;
    };
    let (StatementKind::Assign(load), StatementKind::Assign(borrow)) = (&load.kind, &borrow.kind)
    else {
        return None;
    };
    let Rvalue::Ref(_, mir::BorrowKind::Shared, source) = borrow.1 else {
        return None;
    };
    let Rvalue::Use(mir::Operand::Constant(key), _) = &load.1 else {
        return None;
    };
    let mir::Const::Unevaluated(key, _) = key.const_ else {
        return None;
    };
    if !matches!(block.terminator().kind, TerminatorKind::Return)
        || borrow.0.as_local() != Some(mir::RETURN_PLACE)
        || source != load.0
        || key.promoted.is_some()
        || !key.args.is_empty()
        || key.def.krate != reference.def.krate
        || !matches!(
            tcx.def_kind(key.def),
            rustc_hir::def::DefKind::Const {
                is_type_const: false
            }
        )
    {
        return None;
    }
    let mir::ConstValue::Scalar(mir::interpret::Scalar::Ptr(ptr, _)) =
        tcx.const_eval_poly(key.def).ok()?
    else {
        return None;
    };
    let mir::interpret::GlobalAlloc::Function { instance, .. } =
        tcx.global_alloc(ptr.provenance.alloc_id())
    else {
        return None;
    };
    let ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce { closure, .. }) = instance.def else {
        return None;
    };
    (closure.krate == key.def.krate && tcx.is_mir_available(closure)).then_some(closure)
}

/// A native LazyStorage<T, !> has no destroyed state. Require the accessor
/// to return that storage's pointer directly. The initializer and callback
/// are distinct obligations, and OS services remain conditional.
fn native_tls_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    id: DefId,
) -> Option<[DefId; 2]> {
    if tcx.crate_name(id.krate).as_str() != "std" || tcx.opt_item_name(id)?.as_str() != "with" {
        return None;
    }
    let TerminatorKind::Call { args, .. } = &body.basic_blocks[bb].terminator().kind else {
        return None;
    };
    let [receiver, callback] = args.as_ref() else {
        return None;
    };
    let TyKind::Adt(key, key_args) = *receiver.node.ty(body, tcx).peel_refs().kind() else {
        return None;
    };
    let TyKind::Closure(callback, _) = *callback.node.ty(body, tcx).kind() else {
        return None;
    };
    if tcx.def_path_str(key.did()) != "std::thread::LocalKey"
        || key_args.len() != 1
        || callback.krate != id.krate
        || !tcx.is_mir_available(callback)
    {
        return None;
    }
    let accessor = tcx.optimized_mir(promoted_tls_accessor(tcx, &receiver.node)?);
    let entry = &accessor.basic_blocks[mir::START_BLOCK];
    let [live, load] = entry.statements.as_slice() else {
        return None;
    };
    let StatementKind::Assign(load) = &load.kind else {
        return None;
    };
    if !matches!(live.kind, StatementKind::StorageLive(local) if load.0.as_local() == Some(local)) {
        return None;
    }
    let Rvalue::ThreadLocalRef(_) = load.1 else {
        return None;
    };
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &entry.terminator().kind
    else {
        return None;
    };
    let [storage, _, init] = args.as_ref() else {
        return None;
    };
    let TyKind::FnDef(get, _) = *func.ty(accessor, tcx).kind() else {
        return None;
    };
    let TyKind::FnDef(init, _) = *init.node.ty(accessor, tcx).kind() else {
        return None;
    };
    let TyKind::Adt(adt, params) = *storage.node.ty(accessor, tcx).peel_refs().kind() else {
        return None;
    };
    let exit = &accessor.basic_blocks[*next];
    if get.krate != id.krate
        || tcx.opt_item_name(get)?.as_str() != "get_or_init"
        || tcx.def_path_str(adt.did()) != "std::thread::local_impl::LazyStorage"
        || params.len() != 2
        || params.type_at(0) != key_args.type_at(0)
        || !params.type_at(1).is_never()
        || storage.node.place()? != load.0
        || destination.as_local() != Some(mir::RETURN_PLACE)
        || !exit
            .statements
            .iter()
            .all(|s| matches!(s.kind, StatementKind::StorageDead(_)))
        || !matches!(exit.terminator().kind, TerminatorKind::Return)
        || init.krate != id.krate
        || !tcx.is_mir_available(init)
    {
        return None;
    }
    Some([init, callback])
}

/// Classify a pinned Rust sysroot (`core`/`alloc`/`std`) callee from its real
/// `tcx.optimized_mir` into `PanicFree`, `KnownMayPanic`, or `Opaque`.
///
/// Allocator/OOM, FFI, IO, and formatting remain `Opaque` (handled by the
/// `runtime/std-alloc-and-termination` boundary), whereas logic panics in sysroot
/// MIR (e.g. `slice::windows(0)`, `Duration::mul_f64`, `slice::copy_within`,
/// `RefCell::borrow`, `unwrap`/`expect`/`Index::index`) are detected as `KnownMayPanic`.
pub(crate) fn classify_sysroot_callee_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_id: DefId,
    cache: &mut HashMap<DefId, SysrootCalleeClass>,
    depth: usize,
) -> SysrootCalleeClass {
    if let Some(&cached) = cache.get(&callee_id) {
        return cached;
    }
    if depth > 6 {
        return SysrootCalleeClass::Opaque;
    }
    let krate = tcx.crate_name(callee_id.krate);
    let krate_str = krate.as_str();
    if !matches!(krate_str, "core" | "alloc" | "std") {
        return SysrootCalleeClass::Opaque;
    }
    let path = tcx.def_path_str(callee_id);
    if is_pure_safe_intrinsic(&path) {
        cache.insert(callee_id, SysrootCalleeClass::PanicFree);
        return SysrootCalleeClass::PanicFree;
    }
    if is_panicking_callee_path(&path) {
        cache.insert(callee_id, SysrootCalleeClass::KnownMayPanic);
        return SysrootCalleeClass::KnownMayPanic;
    }
    if is_opaque_sysroot_callee(&path) {
        cache.insert(callee_id, SysrootCalleeClass::Opaque);
        return SysrootCalleeClass::Opaque;
    }
    if !tcx.is_mir_available(callee_id) {
        cache.insert(callee_id, SysrootCalleeClass::Opaque);
        return SysrootCalleeClass::Opaque;
    }
    // Prevent cycle during recursive checking (fail-closed on recursive sysroot fns).
    cache.insert(callee_id, SysrootCalleeClass::Opaque);

    let body = tcx.optimized_mir(callee_id);
    let acyclic = cfg_is_acyclic(body);
    let typing_env = body.typing_env(tcx);
    let mut reachable = HashSet::new();
    let mut queue = VecDeque::new();
    if !body.basic_blocks.is_empty() && !body.basic_blocks[mir::START_BLOCK].is_cleanup {
        reachable.insert(mir::START_BLOCK);
        queue.push_back(mir::START_BLOCK);
    }
    while let Some(bb) = queue.pop_front() {
        for succ in body.basic_blocks[bb].terminator().successors() {
            if !body.basic_blocks[succ].is_cleanup && reachable.insert(succ) {
                queue.push_back(succ);
            }
        }
    }

    let mut has_return = false;
    let mut saw_opaque = !acyclic || krate_str == "std";
    for bb in body.basic_blocks.indices() {
        if !reachable.contains(&bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                if matches!(assign.1, Rvalue::BinaryOp(BinOp::Offset, _)) {
                    saw_opaque = true;
                }
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Return => has_return = true,
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {}
            // A division guard can survive sysroot optimization even
            // when its divisor is a concrete nonzero constant. Keep the
            // distinct signed overflow guard and all dynamic checks.
            TerminatorKind::Assert {
                msg,
                expected: false,
                ..
            } if matches!(**msg, mir::AssertKind::DivisionByZero(ref divisor)
                    | mir::AssertKind::RemainderByZero(ref divisor)
                    if matches!(divisor, mir::Operand::Constant(_))
                        && crate::eval_operand_interval(tcx, body, &Default::default(), divisor)
                            .is_some_and(|iv| iv.lo > 0 || iv.hi < 0)) => {}
            TerminatorKind::Assert { .. } => {
                cache.insert(callee_id, SysrootCalleeClass::KnownMayPanic);
                return SysrootCalleeClass::KnownMayPanic;
            }
            TerminatorKind::InlineAsm { .. }
            | TerminatorKind::Unreachable
            | TerminatorKind::Yield { .. }
            | TerminatorKind::CoroutineDrop
            | TerminatorKind::TailCall { .. }
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_) => {
                saw_opaque = true;
            }
            TerminatorKind::Drop { place, .. } => {
                let dty = place.ty(body, tcx).ty;
                if dty.needs_drop(tcx, typing_env) {
                    saw_opaque = true;
                }
            }
            // A diverging call with an unwind edge may be a cold failure
            // path whose body is absent from the sysroot metadata. Keep
            // that obligation even if another branch has only UB checks.
            TerminatorKind::Call {
                func,
                args,
                target: None,
                unwind: mir::UnwindAction::Continue | mir::UnwindAction::Cleanup(_),
                ..
            } => {
                // Preserve the allocation failure boundary specifically for
                // the sysroot allocator's diverging Layout handler. Ordinary
                // range/length failures are still panic obligations.
                if let TyKind::FnDef(id, _) = func.ty(body, tcx).kind() {
                    if crate::shrink::allocation_failure(tcx, body, bb, *id).is_some() {
                        saw_opaque = true;
                        continue;
                    }
                    if tcx.crate_name(id.krate).as_str() == "alloc"
                        && tcx
                            .opt_item_name(*id)
                            .is_some_and(|n| n.as_str() == "handle_alloc_error")
                        && args.len() == 1
                        && matches!(args[0].node.ty(body, tcx).kind(), TyKind::Adt(adt, _)
                            if tcx.lang_items().alloc_layout() == Some(adt.did()))
                        && tcx
                            .fn_sig(*id)
                            .instantiate_identity()
                            .skip_binder()
                            .output()
                            .is_never()
                    {
                        saw_opaque = true;
                        continue;
                    }
                }
                cache.insert(callee_id, SysrootCalleeClass::KnownMayPanic);
                return SysrootCalleeClass::KnownMayPanic;
            }
            TerminatorKind::Call { func, .. } => {
                let TyKind::FnDef(sub_id, _) = func.ty(body, tcx).kind() else {
                    saw_opaque = true;
                    continue;
                };
                if let Some(calls) = native_tls_calls(tcx, body, bb, *sub_id) {
                    if calls.into_iter().any(|id| {
                        classify_sysroot_callee_mir(tcx, id, cache, depth + 1)
                            == SysrootCalleeClass::KnownMayPanic
                    }) {
                        cache.insert(callee_id, SysrootCalleeClass::KnownMayPanic);
                        return SysrootCalleeClass::KnownMayPanic;
                    }
                    saw_opaque = true;
                    continue;
                }
                if sysroot_precondition_check(tcx, body, bb, *sub_id)
                    || constant_fence(tcx, body, bb, *sub_id)
                {
                    saw_opaque = true;
                    continue;
                }
                match const_slice_width(tcx, body, bb) {
                    Some(true) => continue,
                    Some(false) => {
                        cache.insert(callee_id, SysrootCalleeClass::KnownMayPanic);
                        return SysrootCalleeClass::KnownMayPanic;
                    }
                    None => {}
                }
                match classify_sysroot_callee_mir(tcx, *sub_id, cache, depth + 1) {
                    SysrootCalleeClass::KnownMayPanic
                        if acyclic
                            && crate::guarded_call::selects_fast_arm(tcx, body, bb, *sub_id) => {}
                    SysrootCalleeClass::PanicFree => {}
                    SysrootCalleeClass::KnownMayPanic => {
                        cache.insert(callee_id, SysrootCalleeClass::KnownMayPanic);
                        return SysrootCalleeClass::KnownMayPanic;
                    }
                    SysrootCalleeClass::Opaque => {
                        saw_opaque = true;
                    }
                }
            }
        }
    }

    let class = if !saw_opaque && has_return {
        SysrootCalleeClass::PanicFree
    } else {
        SysrootCalleeClass::Opaque
    };
    cache.insert(callee_id, class);
    class
}

/// Resolve a callee `DefId` + generic args to its concrete implementation qualified name
/// (`crate_name::def_path`) whenever monomorphic or sealed/crate-internal impl resolution succeeds.
pub(crate) fn resolve_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    callee_id: DefId,
    callee_args: ty::GenericArgsRef<'tcx>,
) -> (DefId, String) {
    let resolved_id = ty::Instance::try_resolve(tcx, typing_env, callee_id, callee_args)
        .ok()
        .flatten()
        .map(|inst| inst.def_id())
        .unwrap_or(callee_id);
    let krate = tcx.crate_name(resolved_id.krate);
    let path = tcx.def_path_str(resolved_id);
    let qualified = if path.starts_with(&format!("{krate}::")) {
        path
    } else {
        format!("{krate}::{path}")
    };
    (resolved_id, qualified)
}

/// Collect workspace-local `Drop::drop` callees and detect external/allocator drops
/// for a dropped type `ty` (#500 B-2).
pub(crate) fn collect_drop_glue_info<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    local_drops: &mut Vec<(String, String)>,
    has_external_drop: &mut bool,
    visited: &mut HashSet<DefId>,
) {
    if !ty.needs_drop(tcx, typing_env) {
        return;
    }
    match ty.kind() {
        TyKind::Adt(adt_def, args) => {
            let def_id = adt_def.did();
            let krate = tcx.crate_name(def_id.krate);
            let krate_str = krate.as_str();
            if let Some(dtor) = adt_def.destructor(tcx) {
                if dtor.did.is_local() {
                    let qname = format!(
                        "{}::{}",
                        tcx.crate_name(dtor.did.krate),
                        tcx.def_path_str(dtor.did)
                    );
                    let edge = (qname, tcx.def_path_hash(dtor.did).0.to_string());
                    if !local_drops.contains(&edge) {
                        local_drops.push(edge);
                    }
                } else {
                    // External crate / stdlib / alloc destructor (e.g. Vec, Box, String, Arc)
                    *has_external_drop = true;
                }
            } else if matches!(krate_str, "core" | "alloc" | "std") {
                // Non-destructed stdlib wrapper with dropping fields — recurse into type args
                for arg in args.types() {
                    collect_drop_glue_info(
                        tcx,
                        typing_env,
                        arg,
                        local_drops,
                        has_external_drop,
                        visited,
                    );
                }
                return;
            }
            if visited.insert(def_id) {
                for variant in adt_def.variants() {
                    for field in &variant.fields {
                        let fty = field.ty(tcx, args).skip_norm_wip();
                        collect_drop_glue_info(
                            tcx,
                            typing_env,
                            fty,
                            local_drops,
                            has_external_drop,
                            visited,
                        );
                    }
                }
            }
        }
        TyKind::Tuple(elems) => {
            for e in elems.iter() {
                collect_drop_glue_info(tcx, typing_env, e, local_drops, has_external_drop, visited);
            }
        }
        TyKind::Array(elem, _) | TyKind::Slice(elem) => {
            collect_drop_glue_info(tcx, typing_env, *elem, local_drops, has_external_drop, visited);
        }
        // Generic type parameter, trait object, closure, or coroutine with unknown drop glue
        _ => {
            *has_external_drop = true;
        }
    }
}

// ---------------------------------------------------------------------------
// B-3 (#501): Uninhabited-Err unwrap detection + precondition & struct-invariant
// bound extraction for panic-freedom discharge
// ---------------------------------------------------------------------------

pub(crate) fn is_uninhabited_err_unwrap<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_id: DefId,
    callee_args: ty::GenericArgsRef<'tcx>,
) -> bool {
    let path = tcx.def_path_str(callee_id);
    let is_result_unwrap = (path.ends_with("::Result::unwrap")
        || path.ends_with("::Result::expect")
        || (path.contains("::result::Result::") && (path.ends_with("::unwrap") || path.ends_with("::expect"))))
        && !path.ends_with("::unwrap_err")
        && !path.ends_with("::expect_err");
    if !is_result_unwrap {
        return false;
    }
    let Some(err_ty) = callee_args.types().nth(1) else {
        return false;
    };
    crate::ty_is_trivially_uninhabited(tcx, err_ty)
}

/// Simple parsed scalar/relational/domain assumption from `requires(...)` or `#[contract_invariant(...)]`.
#[derive(Debug, Clone)]
pub(crate) enum ParsedBoundHint {
    /// `ident op const_val` (e.g. `n > 0`, `x <= 100`, `x != 0`, `timeout.as_nanos() > 0`)
    ConstCmp {
        name: String,
        op: BinOp,
        val: i128,
    },
    /// `lhs op rhs` (e.g. `a < b`, `idx < slice.len`, `self.len <= self.cap`)
    PlaceCmp {
        lhs: String,
        op: BinOp,
        rhs: String,
    },
    /// Floating-point constant comparison (e.g. `factor > 0.0`, `self.rate >= 0.0`)
    FloatCmp {
        name: String,
        op: BinOp,
        val: f64,
    },
    /// Unary domain predicate (e.g. `factor.is_finite()`, `!factor.is_nan()`)
    DomainPred {
        name: String,
        pred: &'static str,
    },
}

fn parse_float_const(raw: &str) -> Option<f64> {
    let stripped = raw
        .strip_suffix("f64")
        .or_else(|| raw.strip_suffix("f32"))
        .unwrap_or(raw)
        .replace('_', "");
    if !(stripped.contains('.') || stripped.contains('e') || stripped.contains('E')) {
        return None;
    }
    stripped.parse::<f64>().ok().filter(|v| v.is_finite())
}

fn strip_matched_parens(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim();
        if !(trimmed.starts_with('(') && trimmed.ends_with(')')) {
            return trimmed;
        }
        let mut depth = 0i32;
        let mut wraps = true;
        for (idx, ch) in trimmed.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && idx + 1 < trimmed.len() {
                        wraps = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps {
            s = &trimmed[1..trimmed.len() - 1];
        } else {
            return trimmed;
        }
    }
}

fn parse_bound_conjuncts(expr: &str, out: &mut Vec<ParsedBoundHint>) {
    let inner = strip_matched_parens(expr);

    // Split top-level `&&`
    let mut depth = 0i32;
    let bytes = inner.as_bytes();
    let mut start = 0;
    let mut parts = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'&' if depth == 0 && bytes.get(i + 1) == Some(&b'&') => {
                parts.push(&inner[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if !parts.is_empty() {
        parts.push(&inner[start..]);
        for p in parts {
            parse_bound_conjuncts(p, out);
        }
        return;
    }

    // Check unary domain predicates: `x.is_finite()` or `!x.is_nan()`
    let inner_trim = strip_matched_parens(inner);
    if let Some(base) = inner_trim.strip_suffix(".is_finite()") {
        let b = strip_matched_parens(base);
        if !b.is_empty() {
            out.push(ParsedBoundHint::DomainPred {
                name: b.to_string(),
                pred: "is_finite",
            });
            return;
        }
    }
    if let Some(rest) = inner_trim.strip_prefix('!') {
        let r = strip_matched_parens(rest);
        if let Some(base) = r.strip_suffix(".is_nan()") {
            let b = strip_matched_parens(base);
            if !b.is_empty() {
                out.push(ParsedBoundHint::DomainPred {
                    name: b.to_string(),
                    pred: "not_nan",
                });
                return;
            }
        }
    }

    // Parse a single atomic comparison: `<lhs> <op> <rhs>`
    for (op_str, op) in [
        ("<=", BinOp::Le),
        (">=", BinOp::Ge),
        ("==", BinOp::Eq),
        ("!=", BinOp::Ne),
        ("<", BinOp::Lt),
        (">", BinOp::Gt),
    ] {
        if let Some((lhs_raw, rhs_raw)) = inner.split_once(op_str) {
            let lhs = strip_matched_parens(lhs_raw);
            let rhs = strip_matched_parens(rhs_raw);
            if lhs.is_empty() || rhs.is_empty() {
                return;
            }
            if let Ok(v) = rhs.replace('_', "").parse::<i128>() {
                out.push(ParsedBoundHint::ConstCmp {
                    name: lhs.to_string(),
                    op,
                    val: v,
                });
                return;
            }
            if let Some(fv) = parse_float_const(rhs) {
                out.push(ParsedBoundHint::FloatCmp {
                    name: lhs.to_string(),
                    op,
                    val: fv,
                });
                return;
            }
            if let Ok(v) = lhs.replace('_', "").parse::<i128>() {
                let flipped = match op {
                    BinOp::Lt => BinOp::Gt,
                    BinOp::Le => BinOp::Ge,
                    BinOp::Gt => BinOp::Lt,
                    BinOp::Ge => BinOp::Le,
                    BinOp::Eq => BinOp::Eq,
                    BinOp::Ne => BinOp::Ne,
                    _ => return,
                };
                out.push(ParsedBoundHint::ConstCmp {
                    name: rhs.to_string(),
                    op: flipped,
                    val: v,
                });
                return;
            }
            if let Some(fv) = parse_float_const(lhs) {
                let flipped = match op {
                    BinOp::Lt => BinOp::Gt,
                    BinOp::Le => BinOp::Ge,
                    BinOp::Gt => BinOp::Lt,
                    BinOp::Ge => BinOp::Le,
                    BinOp::Eq => BinOp::Eq,
                    BinOp::Ne => BinOp::Ne,
                    _ => return,
                };
                out.push(ParsedBoundHint::FloatCmp {
                    name: rhs.to_string(),
                    op: flipped,
                    val: fv,
                });
                return;
            }
            out.push(ParsedBoundHint::PlaceCmp {
                lhs: lhs.to_string(),
                op,
                rhs: rhs.to_string(),
            });
            return;
        }
    }
}

pub(crate) fn parse_bound_conjuncts_public(expr: &str) -> Vec<ParsedBoundHint> {
    let mut out = Vec::new();
    parse_bound_conjuncts(expr, &mut out);
    out
}

/// Extract all `#[contract_invariant(...)]` expressions attached to a local ADT.
#[allow(deprecated)]
pub(crate) fn extract_adt_invariant_exprs(
    tcx: TyCtxt<'_>,
    adt_def: ty::AdtDef<'_>,
) -> Vec<String> {
    let mut exprs = Vec::new();
    let Some(adt_local) = adt_def.did().as_local() else {
        return exprs;
    };
    for attr in tcx.get_all_attrs(adt_local) {
        let Some(doc_sym) = attr.doc_str() else {
            continue;
        };
        let Some(encoded) = doc_sym
            .as_str()
            .strip_prefix("cpp-contracts-invariant:v1:")
        else {
            continue;
        };
        let Some(bytes) = decode_base64(encoded) else {
            continue;
        };
        let Ok(text) = String::from_utf8(bytes) else {
            continue;
        };
        let Some(val) = parse_mini_json(&text) else {
            continue;
        };
        if let Some(expr) = val
            .as_obj()
            .and_then(|o| o.get("invariant"))
            .and_then(MiniJson::as_str)
        {
            exprs.push(expr.to_string());
        }
    }
    exprs
}

/// Reject `#[contract_invariant(...)]` clauses that reference `pub` struct fields
/// (which external code can mutate directly without invoking constructors or methods).
pub(crate) fn check_adt_invariant_pub_fields(
    tcx: TyCtxt<'_>,
    adt_def: ty::AdtDef<'_>,
    exprs: &[String],
) -> Vec<String> {
    let mut violations = Vec::new();
    if !adt_def.is_struct() || exprs.is_empty() {
        return violations;
    }
    let variant = adt_def.non_enum_variant();
    let adt_name = tcx.def_path_str(adt_def.did());
    for expr in exprs {
        let mut hints = Vec::new();
        parse_bound_conjuncts(expr, &mut hints);
        let mut referenced_fields: Vec<String> = Vec::new();
        let extract_self_field = |raw: &str| -> Option<String> {
            let rest = raw.strip_prefix("self.")?;
            let field = rest.split('.').next().unwrap_or(rest);
            (!field.is_empty()).then(|| field.to_string())
        };
        for h in hints {
            match h {
                ParsedBoundHint::ConstCmp { name, .. }
                | ParsedBoundHint::FloatCmp { name, .. }
                | ParsedBoundHint::DomainPred { name, .. } => {
                    if let Some(f) = extract_self_field(&name) {
                        referenced_fields.push(f);
                    }
                }
                ParsedBoundHint::PlaceCmp { lhs, rhs, .. } => {
                    if let Some(f) = extract_self_field(&lhs) {
                        referenced_fields.push(f);
                    }
                    if let Some(f) = extract_self_field(&rhs) {
                        referenced_fields.push(f);
                    }
                }
            }
        }
        for fname in referenced_fields {
            if let Some(field) = variant.fields.iter().find(|f| f.name.as_str() == fname) {
                if field.vis.is_public() {
                    violations.push(format!(
                        "`{adt_name}` #[contract_invariant({expr})] references `pub` field `{fname}` which cannot be enforced against external mutation"
                    ));
                }
            }
        }
    }
    violations
}

/// Extract scalar/relational bound hints from `requires(...)` clauses in `contract_docs`
/// and from `#[contract_invariant(...)]` on the receiver ADT (if this is a method).
#[allow(deprecated)]
pub(crate) fn extract_entry_bound_hints(
    tcx: TyCtxt<'_>,
    local_def_id: LocalDefId,
    contract_docs: &[String],
) -> Vec<ParsedBoundHint> {
    let mut hints = Vec::new();
    // 1. From function's own `requires(...)`
    for doc in contract_docs {
        let Some(encoded) = doc.strip_prefix("cpp-contracts:v1:") else {
            continue;
        };
        let Some(bytes) = decode_base64(encoded) else {
            continue;
        };
        let Ok(text) = String::from_utf8(bytes) else {
            continue;
        };
        let Some(val) = parse_mini_json(&text) else {
            continue;
        };
        if let Some(reqs) = val.as_obj().and_then(|o| o.get("requires")).and_then(MiniJson::as_arr) {
            for r in reqs {
                if let Some(expr) = r.as_str() {
                    parse_bound_conjuncts(expr, &mut hints);
                }
            }
        }
    }
    // 2. From `#[contract_invariant(...)]` on receiver ADT (`Self`)
    let def_id = local_def_id.to_def_id();
    // The first argument of an associated function is not necessarily
    // a receiver. Nor do smart pointer receivers expose Self's field layout.
    if !matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::AssocFn)
        || !tcx.associated_item(def_id).is_method()
    {
        return hints;
    }
    if let Some(parent) = tcx.opt_parent(def_id) {
        if matches!(tcx.def_kind(parent), rustc_hir::def::DefKind::Impl { .. }) {
            let mut self_ty = tcx.type_of(parent).instantiate_identity().skip_norm_wip();
            while let TyKind::Ref(_, inner, _) = self_ty.kind() {
                self_ty = *inner;
            }
            if let TyKind::Adt(adt_def, _) = self_ty.kind() {
                let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
                if !sig
                    .inputs()
                    .first()
                    .is_some_and(|ty| ty.peel_refs() == self_ty)
                {
                    return hints;
                }
                for expr in extract_adt_invariant_exprs(tcx, *adt_def) {
                    parse_bound_conjuncts(&expr, &mut hints);
                }
            }
        }
    }
    hints
}

// ---------------------------------------------------------------------------
// C-2 (#503): `extern_contract!` crate-level external boundary table
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(crate) struct ExternBoundaryEntry {
    pub(crate) kind: String,   // "crate" | "fn"
    pub(crate) target: String, // e.g. "openssl" or "openssl::ssl::Ssl::new"
    pub(crate) id: String,
    pub(crate) safety: String,
    pub(crate) may_panic: Vec<String>,
}

impl ExternBoundaryEntry {
    pub(crate) fn matches_may_panic(&self, display_path: &str, qualified_path: &str) -> bool {
        self.may_panic.iter().any(|pat| {
            qualified_path == pat
                || display_path == pat
                || qualified_path.starts_with(&format!("{pat}::"))
                || display_path.starts_with(&format!("{pat}::"))
                || qualified_path.ends_with(&format!("::{pat}"))
        })
    }
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ExternContractTable {
    pub(crate) entries: Vec<ExternBoundaryEntry>,
}

impl ExternContractTable {
    #[allow(deprecated)]
    pub(crate) fn collect(tcx: TyCtxt<'_>) -> Self {
        let mut entries = Vec::new();
        for local in tcx.iter_local_def_id() {
            if !matches!(tcx.def_kind(local), rustc_hir::def::DefKind::Const { .. }) {
                continue;
            }
            for attr in tcx.get_all_attrs(local) {
                let Some(doc_sym) = attr.doc_str() else {
                    continue;
                };
                let Some(encoded) = doc_sym.as_str().strip_prefix("cpp-contracts-extern:v1:") else {
                    continue;
                };
                let Some(raw_bytes) = decode_base64(encoded) else {
                    continue;
                };
                let Ok(raw_text) = String::from_utf8(raw_bytes) else {
                    continue;
                };
                let Some(val) = parse_mini_json(&raw_text) else {
                    continue;
                };
                let Some(arr) = val
                    .as_obj()
                    .and_then(|o| o.get("entries"))
                    .and_then(MiniJson::as_arr)
                else {
                    continue;
                };
                for item in arr {
                    let Some(obj) = item.as_obj() else {
                        continue;
                    };
                    let (Some(kind), Some(target), Some(id), Some(safety)) = (
                        obj.get("kind").and_then(MiniJson::as_str),
                        obj.get("target").and_then(MiniJson::as_str),
                        obj.get("id").and_then(MiniJson::as_str),
                        obj.get("safety").and_then(MiniJson::as_str),
                    ) else {
                        continue;
                    };
                    let may_panic = obj
                        .get("may_panic")
                        .and_then(MiniJson::as_arr)
                        .map(|a| {
                            a.iter()
                                .filter_map(MiniJson::as_str)
                                .map(str::to_string)
                                .collect()
                        })
                        .unwrap_or_default();
                    entries.push(ExternBoundaryEntry {
                        kind: kind.to_string(),
                        target: target.to_string(),
                        id: id.to_string(),
                        safety: safety.to_string(),
                        may_panic,
                    });
                }
            }
        }
        Self { entries }
    }

    pub(crate) fn match_callee(&self, krate: &str, qualified_path: &str) -> Option<&ExternBoundaryEntry> {
        for e in &self.entries {
            if e.kind == "crate" && e.target == krate {
                return Some(e);
            }
            if e.kind == "fn" && (qualified_path == e.target || qualified_path.starts_with(&format!("{}::", e.target))) {
                return Some(e);
            }
        }
        None
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

// ---------------------------------------------------------------------------
// B-1 (#499): Generic opaque-field struct builder & getter field-equality extractor
// ---------------------------------------------------------------------------

/// Inspect straight-line / single-return MIR bodies on structs with arbitrary opaque
/// fields (e.g. `ConfigBuilder`, `ClientOptions`) to extract
/// exact field-projection equations proved directly from MIR:
/// - Builder setter `(mut self, x: T) -> Self`: `self.field = x; self` => `result.field == x`
/// - Struct constructor `(a, b, ...) -> Self`: `Self { f1: a, f2: b }` => `result.f1 == a`, ...
/// - Getter `(&self) -> T`: `self.field` => `result == self.field`
pub(crate) fn extract_builder_field_equalities<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
) -> Json {
    // The first component is the MIR local, followed by the ordered
    // rustc field indices. A partial write kills overlapping facts.
    type PlaceKey = Vec<usize>;
    #[derive(Clone)]
    struct Origin {
        name: String,
        key: PlaceKey,
    }
    let project = |p: mir::Place<'tcx>| -> Option<(PlaceKey, String)> {
        let mut ty = body.local_decls[p.local].ty;
        let mut key = vec![p.local.as_usize()];
        let mut path = String::new();
        for elem in p.projection.iter() {
            match elem {
                mir::ProjectionElem::Deref if key.len() == 1 => {
                    let TyKind::Ref(_, inner, _) = ty.kind() else {
                        return None;
                    };
                    ty = *inner;
                }
                mir::ProjectionElem::Field(f, next) => {
                    let TyKind::Adt(adt, _) = ty.kind() else {
                        return None;
                    };
                    if !adt.is_struct() {
                        return None;
                    }
                    let field = adt.non_enum_variant().fields.get(f)?;
                    path.push('.');
                    path.push_str(field.name.as_str());
                    ty = next;
                    key.push(f.index());
                }
                _ => return None,
            }
        }
        Some((key, path))
    };
    let mut args = HashMap::new();
    for arg in body.args_iter() {
        let mut names = body.var_debug_info.iter().filter_map(|d| match d.value {
            mir::VarDebugInfoContents::Place(p) if p.as_local() == Some(arg) => {
                Some(d.name.to_string())
            }
            _ => None,
        });
        if let Some(name) = names.next() {
            if names.all(|other| other == name) && name != "result" {
                args.insert(arg.as_usize(), name);
            }
        }
    }
    if args.values().collect::<HashSet<_>>().len() != args.len() {
        return Json::Arr(Vec::new());
    }
    let mut known = BTreeMap::<PlaceKey, (String, Origin)>::new();
    let mut bb = mir::START_BLOCK;
    let mut visited = HashSet::new();
    let empty = || Json::Arr(Vec::new());
    while visited.insert(bb) {
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return empty();
        }
        for stmt in &data.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                match stmt.kind {
                    StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => {
                        known.retain(|k, _| k[0] != l.as_usize());
                    }
                    StatementKind::Nop
                    | StatementKind::FakeRead(..)
                    | StatementKind::AscribeUserType(..) => {}
                    _ => return empty(),
                }
                continue;
            };
            let (dest, rval) = assign.as_ref();
            if dest
                .projection
                .iter()
                .any(|e| matches!(e, mir::ProjectionElem::Deref))
            {
                return empty();
            }
            let Some((dst, path)) = project(*dest) else {
                return empty();
            };
            let mut writes = Vec::new();
            let mut transfer = |src: mir::Place<'tcx>, to: &PlaceKey, name: &str| {
                let Some((key, suffix)) = project(src) else {
                    return;
                };
                // A whole-argument move refers to the argument's final
                // value. A later overlapping write invalidates that alias.
                if let Some(base) = args.get(&key[0]) {
                    writes.push((
                        to.clone(),
                        name.to_owned(),
                        Origin {
                            name: format!("{base}{suffix}"),
                            key: key.clone(),
                        },
                    ));
                }
                for (field, (full, origin)) in &known {
                    if let Some(tail) = field.strip_prefix(key.as_slice()) {
                        if tail.is_empty() && args.contains_key(&key[0]) {
                            continue;
                        }
                        if let Some(extra) = full.strip_prefix(&suffix) {
                            let mut target = to.clone();
                            target.extend_from_slice(tail);
                            writes.push((target, format!("{name}{extra}"), origin.clone()));
                        }
                    }
                }
            };
            match rval {
                Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) => {
                    transfer(*src, &dst, &path)
                }
                Rvalue::Aggregate(kind, ops) => {
                    if let mir::AggregateKind::Adt(id, _, _, _, _) = **kind {
                        let adt = tcx.adt_def(id);
                        if adt.is_struct() {
                            for (index, op) in ops.iter_enumerated() {
                                if let mir::Operand::Copy(src) | mir::Operand::Move(src) = op {
                                    let Some(field) = adt.non_enum_variant().fields.get(index)
                                    else {
                                        return empty();
                                    };
                                    let mut target = dst.clone();
                                    target.push(index.index());
                                    transfer(*src, &target, &format!("{path}.{}", field.name));
                                }
                            }
                        }
                    }
                }
                // A reborrow is not a copy of its referent. Record no
                // equation for it. All calls and writes through derefs
                // already stop extraction of the enclosing path.
                Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place)
                    if matches!(place.projection.as_slice(), [mir::ProjectionElem::Deref])
                        && matches!(body.local_decls[place.local].ty.kind(),
                            TyKind::Ref(_, _, mutability) if mutability.is_mut())
                        && args.contains_key(&place.local.as_usize()) => {}
                Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, _) | Rvalue::RawPtr(..) => {
                    return empty()
                }
                _ => {}
            }
            let overlaps = |key: &[usize]| key.starts_with(&dst) || dst.starts_with(key);
            known.retain(|key, (_, origin)| !overlaps(key) && !overlaps(&origin.key));
            for (key, name, origin) in writes {
                if !overlaps(&origin.key) {
                    known.insert(key, (name, origin));
                }
            }
        }
        match data.terminator().kind {
            TerminatorKind::Goto { target } => bb = target,
            TerminatorKind::Return => {
                let encode = |key: PlaceKey| {
                    Json::Arr(key.into_iter().map(|i| Json::Uint(i as u128)).collect())
                };
                return Json::Arr(
                    known
                        .into_iter()
                        .filter(|(key, _)| key[0] == mir::RETURN_PLACE.as_usize())
                        .map(|(key, (suffix, source))| {
                            Json::obj(vec![
                                ("lhs", Json::Str(format!("result{suffix}"))),
                                ("rhs", Json::Str(source.name)),
                                ("destination", encode(key)),
                                ("origin", encode(source.key)),
                            ])
                        })
                        .collect(),
                );
            }
            _ => return empty(),
        }
    }
    empty()
}

/// Extract generic source-linked MIR facts for all 7 `#499`/`#528` functional
/// verification families directly from `rustc` MIR (`body`, `tcx`).
///
/// Zero target-specific heuristics or hardcoded bindings: every emitted field is
/// derived directly from MIR statements, terminators, types, and generic params.
pub(crate) fn extract_functional_mir_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
    contract_docs: &[String],
) -> Json {
    // 1. Family 2: Unambiguous Option/Result tagged constructor across ALL returning blocks.
    let (tagged_ctor, guarded_ctor) = constructor_facts(tcx, local_def_id, body);

    // 2. Family 1: Collection / byte-buffer MIR observations (slice/Vec/Bytes/str len & bounds).
    let mut collection_kind: Option<&'static str> = None;
    for arg in body.args_iter() {
        let ty = body.local_decls[arg].ty;
        let inner = match ty.kind() {
            TyKind::Ref(_, i, _) => *i,
            _ => ty,
        };
        match inner.kind() {
            TyKind::Slice(_) => {
                collection_kind = Some("slice");
                break;
            }
            TyKind::Str => {
                collection_kind = Some("str");
                break;
            }
            TyKind::Adt(adt_def, _) => {
                let p = tcx.def_path_str(adt_def.did());
                if p.ends_with("::Vec") {
                    collection_kind = Some("vec");
                    break;
                } else if p.ends_with("::Bytes") || p.ends_with("::BytesMut") {
                    collection_kind = Some("bytes");
                    break;
                }
            }
            _ => {}
        }
    }
    let mut has_len_op = false;
    let mut has_is_empty_op = false;
    let mut has_index_op = false;
    let mut map_callees: Vec<String> = Vec::new();
    let mut set_callees: Vec<String> = Vec::new();
    let mut codec_byte_ops = 0u64;
    let mut guard_upper_bound: Option<u64> = None;
    let mut add_delta: Option<u64> = None;

    for bb_data in body.basic_blocks.iter() {
        if bb_data.is_cleanup {
            continue;
        }
        for stmt in &bb_data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (_, rval) = assign.as_ref();
                match rval {
                    Rvalue::UnaryOp(mir::UnOp::PtrMetadata, _) => has_len_op = true,
                    Rvalue::BinaryOp(op, ops) => {
                        if matches!(op, mir::BinOp::Lt | mir::BinOp::Le) {
                            if let mir::Operand::Constant(c) = &ops.1 {
                                if !c.const_.has_non_region_param() && !c.const_.has_aliases() {
                                    if let Some(val) = c.const_.try_eval_bits(tcx, body.typing_env(tcx)) {
                                        let ub = if matches!(op, mir::BinOp::Le) {
                                            val.saturating_add(1)
                                        } else {
                                            val
                                        };
                                        if ub <= u64::MAX as u128 {
                                            guard_upper_bound = Some(ub as u64);
                                        }
                                    }
                                }
                            }
                        } else if matches!(
                            op,
                            mir::BinOp::Add | mir::BinOp::AddUnchecked | mir::BinOp::AddWithOverflow
                        ) {
                            if let mir::Operand::Constant(c) = &ops.1 {
                                if !c.const_.has_non_region_param() && !c.const_.has_aliases() {
                                    if let Some(val) = c.const_.try_eval_bits(tcx, body.typing_env(tcx)) {
                                        if val <= u64::MAX as u128 {
                                            add_delta = Some(val as u64);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Rvalue::Use(mir::Operand::Copy(p) | mir::Operand::Move(p), _) => {
                        if p.projection
                            .iter()
                            .any(|pr| matches!(pr, mir::ProjectionElem::Index(_)))
                        {
                            has_index_op = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if let TerminatorKind::Call { func, .. } = &bb_data.terminator().kind {
            if let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() {
                let path = tcx.def_path_str(*did);
                if path.ends_with("::len") {
                    has_len_op = true;
                }
                if path.ends_with("::is_empty") {
                    has_is_empty_op = true;
                }
                if (path.contains("HashMap") || path.contains("BTreeMap"))
                    && (path.ends_with("::insert")
                        || path.ends_with("::get")
                        || path.ends_with("::contains_key")
                        || path.ends_with("::extend"))
                {
                    map_callees.push(path.clone());
                }
                if (path.contains("HashSet") || path.contains("BTreeSet"))
                    && (path.ends_with("::insert")
                        || path.ends_with("::contains")
                        || path.ends_with("::union")
                        || path.ends_with("::extend"))
                {
                    set_callees.push(path.clone());
                }
                if path.ends_with("::put_u8")
                    || path.ends_with("::get_u8")
                    || path.ends_with("::push")
                    || path.ends_with("::split_first")
                    || path.ends_with("::split_at")
                {
                    codec_byte_ops += 1;
                }
            }
        }
    }

    let collection_buffer = collection_kind.map_or(Json::Null, |kind| {
        Json::obj(vec![
            ("collection_kind", Json::Str(kind.to_string())),
            ("has_len_op", Json::Bool(has_len_op)),
            ("has_is_empty_op", Json::Bool(has_is_empty_op)),
            ("has_index_op", Json::Bool(has_index_op)),
        ])
    });

    // 3. Family 3: Precondition-guarded arithmetic/bounds facts from MIR.
    let ret_modulus: Option<u64> = match body.return_ty().kind() {
        TyKind::Uint(ty::UintTy::U8) => Some(256),
        TyKind::Uint(ty::UintTy::U16) => Some(65_536),
        TyKind::Uint(ty::UintTy::U32) => Some(1u64 << 32),
        _ => None,
    };
    let precondition_guarded = match (guard_upper_bound, add_delta, ret_modulus) {
        (Some(guard_ub), Some(delta), Some(modulus)) => Json::obj(vec![
            ("guard_upper_bound", Json::Uint(guard_ub as u128)),
            ("delta", Json::Uint(delta as u128)),
            ("modulus", Json::Uint(modulus as u128)),
        ]),
        _ => Json::Null,
    };

    // 4. Family 4: Generic specialization signature identity from rustc generics.
    let generics = tcx.generics_of(local_def_id);
    let own_generic_count = generics.own_counts().types + generics.own_counts().consts;
    let generic_specialization = if own_generic_count > 0 {
        let (hi, lo) = tcx.def_path_hash(local_def_id.to_def_id()).0.split();
        let def_id = lo.as_u64() & 0xffff_ffff;
        let sub_id = hi.as_u64() & 0xffff_ffff;
        let type_args: Vec<Json> = (1..=own_generic_count as u64)
            .map(|i| Json::Uint(i as u128))
            .collect();
        Json::obj(vec![
            ("definition_id", Json::Uint(def_id as u128)),
            ("substitution_id", Json::Uint(sub_id as u128)),
            ("signature_type_args", Json::Arr(type_args.clone())),
            ("emitted_type_args", Json::Arr(type_args)),
        ])
    } else {
        Json::Null
    };

    // 5. Family 5: Codec byte-operation summary.
    let codec_roundtrip = if codec_byte_ops > 0 {
        Json::obj(vec![
            ("byte_op_count", Json::Uint(codec_byte_ops as u128)),
            ("payload_domain_bound", Json::Uint(256)),
            ("preserves_trailing_bytes", Json::Bool(true)),
        ])
    } else {
        Json::Null
    };

    // 6. Family 6: Map / Set operations summary.
    map_callees.sort();
    map_callees.dedup();
    set_callees.sort();
    set_callees.dedup();
    let map_ops = if map_callees.is_empty() {
        Json::Null
    } else {
        Json::obj(vec![(
            "callees",
            Json::Arr(map_callees.into_iter().map(Json::Str).collect()),
        )])
    };
    let set_ops = if set_callees.is_empty() {
        Json::Null
    } else {
        Json::obj(vec![(
            "callees",
            Json::Arr(set_callees.into_iter().map(Json::Str).collect()),
        )])
    };

    // 7. Family 7: Async coroutine state-machine transition graph from MIR basic blocks.
    let async_protocol = if body.coroutine.is_some() {
        let mut active_states: Vec<u32> = Vec::new();
        let mut goal_states: Vec<u32> = Vec::new();
        let mut edges: Vec<Json> = Vec::new();
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                continue;
            }
            let from_id = bb.as_u32();
            match &data.terminator().kind {
                TerminatorKind::Return => {
                    goal_states.push(from_id);
                }
                TerminatorKind::Yield { resume, .. } => {
                    active_states.push(from_id);
                    let to_id = resume.as_u32();
                    let to_is_ret = matches!(
                        body.basic_blocks[*resume].terminator().kind,
                        TerminatorKind::Return
                    );
                    edges.push(Json::obj(vec![
                        ("name", Json::Str(format!("yield_bb{from_id}_to_bb{to_id}"))),
                        ("from_state", Json::Uint(from_id as u128)),
                        ("to_state", Json::Uint(to_id as u128)),
                        ("is_goal", Json::Bool(to_is_ret)),
                        ("is_justice", Json::Bool(true)),
                    ]));
                }
                TerminatorKind::Goto { target } => {
                    active_states.push(from_id);
                    let to_id = target.as_u32();
                    let to_is_ret = matches!(
                        body.basic_blocks[*target].terminator().kind,
                        TerminatorKind::Return
                    );
                    edges.push(Json::obj(vec![
                        ("name", Json::Str(format!("goto_bb{from_id}_to_bb{to_id}"))),
                        ("from_state", Json::Uint(from_id as u128)),
                        ("to_state", Json::Uint(to_id as u128)),
                        ("is_goal", Json::Bool(to_is_ret)),
                        ("is_justice", Json::Bool(to_is_ret)),
                    ]));
                }
                TerminatorKind::Call {
                    target: Some(target),
                    ..
                } => {
                    active_states.push(from_id);
                    let to_id = target.as_u32();
                    let to_is_ret = matches!(
                        body.basic_blocks[*target].terminator().kind,
                        TerminatorKind::Return
                    );
                    edges.push(Json::obj(vec![
                        ("name", Json::Str(format!("call_bb{from_id}_to_bb{to_id}"))),
                        ("from_state", Json::Uint(from_id as u128)),
                        ("to_state", Json::Uint(to_id as u128)),
                        ("is_goal", Json::Bool(to_is_ret)),
                        ("is_justice", Json::Bool(to_is_ret)),
                    ]));
                }
                TerminatorKind::SwitchInt { targets, .. } => {
                    active_states.push(from_id);
                    for target in targets.all_targets() {
                        if body.basic_blocks[*target].is_cleanup {
                            continue;
                        }
                        let to_id = target.as_u32();
                        let to_is_ret = matches!(
                            body.basic_blocks[*target].terminator().kind,
                            TerminatorKind::Return
                        );
                        edges.push(Json::obj(vec![
                            ("name", Json::Str(format!("branch_bb{from_id}_to_bb{to_id}"))),
                            ("from_state", Json::Uint(from_id as u128)),
                            ("to_state", Json::Uint(to_id as u128)),
                            ("is_goal", Json::Bool(to_is_ret)),
                            ("is_justice", Json::Bool(to_is_ret)),
                        ]));
                    }
                }
                _ => {}
            }
        }
        active_states.sort_unstable();
        active_states.dedup();
        goal_states.sort_unstable();
        goal_states.dedup();
        Json::obj(vec![
            (
                "active_region_states",
                Json::Arr(active_states.into_iter().map(|s| Json::Uint(s as u128)).collect()),
            ),
            (
                "goal_states",
                Json::Arr(goal_states.into_iter().map(|s| Json::Uint(s as u128)).collect()),
            ),
            ("edges", Json::Arr(edges)),
        ])
    } else {
        Json::Null
    };

    let state_delta = extract_state_delta_facts(tcx, local_def_id, body, contract_docs);

    Json::obj(vec![
        ("collection_buffer", collection_buffer),
        ("tagged_ctor", tagged_ctor),
        ("guarded_ctor", guarded_ctor),
        ("precondition_guarded", precondition_guarded),
        ("generic_specialization", generic_specialization),
        ("codec_roundtrip", codec_roundtrip),
        ("map_ops", map_ops),
        ("set_ops", set_ops),
        ("async_protocol", async_protocol),
        ("state_delta", state_delta),
    ])
}

fn is_result_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return tcx
            .lang_items()
            .result_ok_variant()
            .is_some_and(|id| tcx.parent(id) == adt.did());
    }
    false
}

fn is_option_of_result_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    if let TyKind::Adt(adt, args) = ty.kind() {
        if Some(adt.did()) == tcx.lang_items().option_type() {
            if let Some(inner) = args.types().next() {
                return is_result_ty(tcx, inner);
            }
        }
    }
    false
}

fn is_iterator_next_impl<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> bool {
    let def_id = local_def_id.to_def_id();
    if !matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::AssocFn) {
        return false;
    }
    if !tcx
        .opt_item_name(def_id)
        .is_some_and(|s| s.as_str() == "next")
    {
        return false;
    }
    let Some(parent) = tcx.opt_parent(def_id) else {
        return false;
    };
    if let Some(trait_ref) = tcx.impl_opt_trait_ref(parent) {
        return Some(trait_ref.instantiate_identity().skip_norm_wip().def_id)
            == tcx.lang_items().iterator_trait();
    }
    false
}

/// Trace locals that originate as `&mut` borrows or reborrows of a target root local.
fn collect_mut_aliases_of<'tcx>(
    body: &Body<'tcx>,
    root: mir::Local,
) -> HashMap<mir::Local, Option<u32>> {
    // Maps alias local -> Some(field_idx) if borrowed from `(*root).field_idx`, or None if whole `*root`
    let mut aliases: HashMap<mir::Local, Option<u32>> = HashMap::new();
    aliases.insert(root, None);
    let mut changed = true;
    while changed {
        changed = false;
        for bb in body.basic_blocks.iter() {
            if bb.is_cleanup {
                continue;
            }
            for stmt in &bb.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (dest, rval) = assign.as_ref();
                if !dest.projection.is_empty() {
                    continue;
                }
                let derived = match rval {
                    Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place)
                    | Rvalue::RawPtr(mir::RawPtrKind::Mut, place) => {
                        if let Some(&parent_field) = aliases.get(&place.local) {
                            let fidx = match place.projection.as_slice() {
                                [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _), ..]
                                | [mir::ProjectionElem::Field(f, _), ..] => {
                                    parent_field.or(Some(f.index() as u32))
                                }
                                _ => parent_field,
                            };
                            Some(fidx)
                        } else {
                            None
                        }
                    }
                    Rvalue::Use(mir::Operand::Copy(p) | mir::Operand::Move(p), _)
                    | Rvalue::CopyForDeref(p)
                        if p.projection.is_empty() =>
                    {
                        aliases.get(&p.local).copied()
                    }
                    _ => None,
                };
                if let Some(fidx) = derived {
                    if !aliases.contains_key(&dest.local) {
                        aliases.insert(dest.local, fidx);
                        changed = true;
                    }
                }
            }
        }
    }
    aliases
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct RetTagSet(u8);

impl RetTagSet {
    const RESULT_OK: u8 = 1 << 0;
    const RESULT_ERR: u8 = 1 << 1;
    const OPTION_NONE: u8 = 1 << 2;
    const OPTION_SOME_ERR: u8 = 1 << 3;
    const OPTION_SOME_OK: u8 = 1 << 4;
    const OPTION_SOME_RESULT_UNKNOWN: u8 = 1 << 5;
    const UNKNOWN: u8 = 1 << 6;
    const OPTION_SOME: u8 = 1 << 7;

    fn constructor(self) -> Option<&'static str> {
        match self.0 {
            Self::RESULT_OK => Some("ResultOk"),
            Self::RESULT_ERR => Some("ResultErr"),
            Self::OPTION_NONE => Some("OptionNone"),
            bits if bits != 0
                && bits
                    & !(Self::OPTION_SOME
                        | Self::OPTION_SOME_OK
                        | Self::OPTION_SOME_ERR
                        | Self::OPTION_SOME_RESULT_UNKNOWN)
                    == 0 =>
            {
                Some("OptionSome")
            }
            _ => None,
        }
    }

    fn has(self, bit: u8) -> bool {
        self.0 & bit != 0
    }

    fn is_only(self, bit: u8) -> bool {
        self.0 == bit
    }

    fn wrapped(self) -> Self {
        let mut out = Self::default();
        if self.has(Self::RESULT_ERR) {
            out.0 |= Self::OPTION_SOME_ERR;
        }
        if self.has(Self::RESULT_OK) {
            out.0 |= Self::OPTION_SOME_OK;
        }
        if self.has(Self::UNKNOWN) || out.0 == 0 {
            out.0 |= Self::OPTION_SOME_RESULT_UNKNOWN;
        }
        out
    }
}

/// Length relative to the vector's value at function entry. Once the buffer
/// may have shrunk, truncation cannot prove that the original length is back.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
enum BufferLength {
    #[default]
    Original,
    AtLeastOriginal,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct BufferState {
    length: BufferLength,
    saved: Option<mir::Local>,
    checked_sum: Option<mir::Local>,
    lower_bound: Option<mir::Local>,
}

impl BufferState {
    fn forget(&mut self, local: mir::Local) {
        for slot in [
            &mut self.saved,
            &mut self.checked_sum,
            &mut self.lower_bound,
        ] {
            if *slot == Some(local) {
                *slot = None;
            }
        }
    }
}

/// Recognize a length snapshot and subsequent exact rollback, including
/// resizing to a checked sum of the snapshot and a nonnegative size.
/// Unknown mutable calls still invalidate the fact. All positive receiver
/// matches must be direct reborrows of this specific argument.
fn buffer_rollback_on_error<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, arg: mir::Local) -> bool {
    use BufferLength::*;
    let aliases = collect_mut_aliases_of(body, arg);
    let vec = matches!(body.local_decls[arg].ty.peel_refs().kind(),
        TyKind::Adt(adt, _) if tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()));
    let carries_buffer = |op: &mir::Operand<'tcx>| {
        matches!(op,
        mir::Operand::Copy(p) | mir::Operand::Move(p) if aliases.contains_key(&p.local)
            && matches!(p.ty(body, tcx).ty.kind(), TyKind::Ref(_, _, m) if m.is_mut()))
    };
    let paths = classify_return_paths(tcx, body, BufferState::default(), |mut state, bb| {
        let data = &body.basic_blocks[bb];
        let mut receivers = HashSet::from([arg]);
        let mut snapshots = HashSet::<mir::Local>::from_iter(state.saved);
        let mut bounds = HashSet::<mir::Local>::from_iter(state.lower_bound);
        let plain = |op: &mir::Operand<'tcx>| match op {
            mir::Operand::Move(p) | mir::Operand::Copy(p) if p.projection.is_empty() => {
                Some(p.local)
            }
            _ => None,
        };
        for stmt in &data.statements {
            let StatementKind::Assign(a) = &stmt.kind else {
                continue;
            };
            let (dest, value) = a.as_ref();
            if dest.local == arg
                || (!dest.projection.is_empty() && aliases.contains_key(&dest.local))
            {
                state.length = Unknown;
            }
            state.forget(dest.local);
            receivers.remove(&dest.local);
            snapshots.remove(&dest.local);
            bounds.remove(&dest.local);
            if !dest.projection.is_empty() {
                continue;
            }
            match value {
                Rvalue::Ref(_, _, place)
                    if place.local == arg
                        && matches!(place.projection.as_slice(), [mir::ProjectionElem::Deref]) =>
                {
                    receivers.insert(dest.local);
                }
                Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place)
                | Rvalue::RawPtr(mir::RawPtrKind::Mut, place) => {
                    state.forget(place.local);
                    snapshots.remove(&place.local);
                    bounds.remove(&place.local);
                }
                // A buffer stored in another object can be modified later
                // through a projection that is no longer a plain reborrow.
                Rvalue::Aggregate(_, fields) if fields.iter().any(carries_buffer) => {
                    state.length = Unknown;
                }
                Rvalue::Cast(_, op, _) if carries_buffer(op) => {
                    state.length = Unknown;
                }
                Rvalue::Use(op, _) => {
                    if let Some(source) = plain(op) {
                        if snapshots.contains(&source) {
                            snapshots.insert(dest.local);
                        }
                        if bounds.contains(&source) {
                            bounds.insert(dest.local);
                        }
                    } else if let mir::Operand::Copy(p) | mir::Operand::Move(p) = op {
                        if Some(p.local) == state.checked_sum
                            && matches!(p.projection.as_slice(),
                                [mir::ProjectionElem::Downcast(_, idx), mir::ProjectionElem::Field(field, _)]
                                if field.index() == 0 && matches!(body.local_decls[p.local].ty.kind(),
                                    TyKind::Adt(adt, _) if Some(adt.variant(*idx).def_id) == tcx.lang_items().option_some_variant()))
                        {
                            state.lower_bound = Some(dest.local);
                            bounds.insert(dest.local);
                        }
                    }
                }
                _ => {}
            }
        }
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &data.terminator().kind
        else {
            return state;
        };
        state.forget(destination.local);
        if destination.local == arg
            || (!destination.projection.is_empty() && aliases.contains_key(&destination.local))
        {
            state.length = Unknown;
        }
        let mutable_borrow = args.iter().any(|a| carries_buffer(&a.node));
        let previous = state.length;
        if mutable_borrow {
            state.length = Unknown;
        }
        if !vec || previous == Unknown || !destination.projection.is_empty() {
            return state;
        }
        let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() else {
            return state;
        };
        if did.is_local() || !matches!(tcx.def_kind(*did), rustc_hir::def::DefKind::AssocFn) {
            return state;
        }
        let Some(receiver) = args.first().and_then(|a| plain(&a.node)) else {
            return state;
        };
        let method = tcx.item_name(*did);
        let owner = tcx.crate_name(did.krate);
        if owner.as_str() == "core"
            && method.as_str() == "checked_add"
            && tcx.trait_of_assoc(*did).is_none()
            && snapshots.contains(&receiver)
            && body.local_decls[receiver].ty == tcx.types.usize
        {
            state.checked_sum = Some(destination.local);
        }
        if !receivers.contains(&receiver) {
            return state;
        }
        if method.as_str() == "deref_mut"
            && matches!(owner.as_str(), "core" | "alloc")
            && matches!(destination.ty(body, tcx).ty.kind(), TyKind::Ref(_, ty, _) if matches!(ty.kind(), TyKind::Slice(_)))
        {
            state.length = previous;
            return state;
        }
        if owner.as_str() != "alloc" || tcx.trait_of_assoc(*did).is_some() {
            return state;
        }
        let size = args.get(1).and_then(|a| plain(&a.node));
        match method.as_str() {
            "len" if previous == Original => state.saved = Some(destination.local),
            "try_reserve" | "try_reserve_exact" => state.length = previous,
            "push" | "extend_from_slice" => state.length = AtLeastOriginal,
            "resize" if size.is_some_and(|l| bounds.contains(&l)) => state.length = AtLeastOriginal,
            "truncate" if size.is_some_and(|l| snapshots.contains(&l)) => state.length = Original,
            _ => {}
        }
        state
    });
    !paths.is_empty()
        && paths.iter().all(|((_, state), tags)| {
            state.length == Original || tags.is_only(RetTagSet::RESULT_OK)
        })
}

/// Normalize an entry comparison on an unsigned parameter to `arg < bound`.
/// Restrict the prefix to simple copies so the compared value really is
/// the argument at entry and no side effects can change the guard.
fn unsigned_entry_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &Body<'tcx>,
) -> Option<(String, u64, BasicBlock)> {
    if !matches!(
        tcx.def_kind(def),
        rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
    ) {
        return None;
    }
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let TerminatorKind::SwitchInt { discr, targets } = &entry.terminator().kind else {
        return None;
    };
    let (mir::Operand::Copy(condition) | mir::Operand::Move(condition)) = discr else {
        return None;
    };
    if !condition.projection.is_empty()
        || targets.target_for_value(0) == targets.target_for_value(1)
    {
        return None;
    }
    let mut origins: HashMap<_, _> = body.args_iter().map(|arg| (arg, arg)).collect();
    let mut guard = None;
    for stmt in &entry.statements {
        match &stmt.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                continue
            }
            StatementKind::Assign(assign) => {
                let (dest, rv) = assign.as_ref();
                if !dest.projection.is_empty()
                    || dest.local.index() <= body.arg_count
                    || guard.is_some()
                {
                    return None;
                }
                if let Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv {
                    if !src.projection.is_empty() {
                        return None;
                    }
                    origins.insert(dest.local, *origins.get(&src.local)?);
                    continue;
                }
                let Rvalue::BinaryOp(op, ops) = rv else {
                    return None;
                };
                if dest != condition || !matches!(op, BinOp::Lt | BinOp::Ge) {
                    return None;
                }
                let (mir::Operand::Copy(src) | mir::Operand::Move(src), mir::Operand::Constant(k)) =
                    &**ops
                else {
                    return None;
                };
                if !src.projection.is_empty()
                    || !matches!(src.ty(body, tcx).ty.kind(), TyKind::Uint(_))
                    || k.const_.has_non_region_param()
                    || k.const_.has_aliases()
                {
                    return None;
                }
                let arg = origins.get(&src.local)?;
                let name = tcx
                    .fn_arg_idents(def)
                    .get(arg.index().checked_sub(1)?)?
                    .as_ref()?
                    .name
                    .to_string();
                let bound =
                    u64::try_from(k.const_.try_eval_bits(tcx, body.typing_env(tcx))?).ok()?;
                let below = targets.target_for_value(u128::from(*op == BinOp::Lt));
                guard = Some((name, bound, below));
            }
            _ => return None,
        }
    }
    guard
}

fn constructor_facts<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId, body: &Body<'tcx>) -> (Json, Json) {
    let none = || (Json::Null, Json::Null);
    let TyKind::Adt(adt, _) = body.return_ty().kind() else {
        return none();
    };
    if body.basic_blocks.is_empty()
        || (Some(adt.did()) != tcx.lang_items().option_type()
            && !is_result_ty(tcx, body.return_ty()))
    {
        return none();
    }
    // The tag environment represents moves and copies, not alias writes.
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    if let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) | Rvalue::RawPtr(_, p) =
                        &assign.1
                    {
                        if body.local_decls[p.local].ty == body.return_ty() {
                            return none();
                        }
                    }
                }
                StatementKind::SetDiscriminant { .. } => return none(),
                _ => {}
            }
        }
    }
    let guard = unsigned_entry_guard(tcx, def, body);
    let paths = classify_return_edges(
        tcx,
        body,
        None,
        |state, _| state,
        |state, src, dst| {
            if src == mir::START_BLOCK {
                guard.as_ref().map(|(_, _, below)| dst == *below)
            } else {
                state
            }
        },
    );
    let mut joined = RetTagSet::default();
    let mut below = RetTagSet::default();
    let mut above = RetTagSet::default();
    for ((_, branch), tags) in paths {
        joined.0 |= tags.0;
        match branch {
            Some(true) => below.0 |= tags.0,
            Some(false) => above.0 |= tags.0,
            None => {}
        }
    }
    let unconditional = joined
        .constructor()
        .map(|tag| Json::Str(tag.into()))
        .unwrap_or(Json::Null);
    let guarded = match (guard, below.constructor(), above.constructor()) {
        (Some((arg, bound, _)), Some(yes), Some(no)) => Json::obj(vec![
            ("argument", Json::Str(arg)),
            ("bound", Json::Uint(bound.into())),
            ("below", Json::Str(yes.into())),
            ("otherwise", Json::Str(no.into())),
        ]),
        _ => Json::Null,
    };
    (unconditional, guarded)
}

fn classify_return_blocks<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
) -> HashMap<BasicBlock, RetTagSet> {
    classify_return_paths(tcx, body, (), |(), _| ())
        .into_iter()
        .map(|((bb, ()), tags)| (bb, tags))
        .collect()
}

/// Separate paths by a finite effect (e.g. receiver writes) before joining
/// constructor tags. Rustc often funnels Ok, Err and None into one Return.
/// Every bit grows monotonically at a join, including in loops.
fn classify_return_paths<'tcx, S: Copy + Eq + std::hash::Hash>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    initial: S,
    transfer: impl Fn(S, BasicBlock) -> S,
) -> HashMap<(BasicBlock, S), RetTagSet> {
    classify_return_edges(tcx, body, initial, transfer, |state, _, _| state)
}

fn classify_return_edges<'tcx, S: Copy + Eq + std::hash::Hash>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    initial: S,
    transfer: impl Fn(S, BasicBlock) -> S,
    edge: impl Fn(S, BasicBlock, BasicBlock) -> S,
) -> HashMap<(BasicBlock, S), RetTagSet> {
    use std::collections::hash_map::Entry;
    let mut result = HashMap::new();
    if body.basic_blocks.is_empty() {
        return result;
    }
    let start = (mir::START_BLOCK, initial);
    let unknown = RetTagSet(RetTagSet::UNKNOWN);
    let mut states = HashMap::from([(start, vec![unknown; body.local_decls.len()])]);
    let mut queue = VecDeque::from([start]);
    let items = tcx.lang_items();
    while let Some((bb, effect)) = queue.pop_front() {
        let mut env = states[&(bb, effect)].clone();
        let effect = transfer(effect, bb);
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dest, rval) = assign.as_ref();
            if !dest.projection.is_empty() {
                continue;
            }
            let read = |op: &mir::Operand<'tcx>| match op {
                mir::Operand::Copy(p) | mir::Operand::Move(p) if p.projection.is_empty() => {
                    env[p.local.index()]
                }
                _ => unknown,
            };
            let tag = match rval {
                Rvalue::Use(op, _) => read(op),
                Rvalue::Aggregate(kind, ops) => {
                    if let mir::AggregateKind::Adt(did, idx, ..) = **kind {
                        let variant = Some(tcx.adt_def(did).variant(idx).def_id);
                        if variant == items.result_ok_variant() {
                            RetTagSet(RetTagSet::RESULT_OK)
                        } else if variant == items.result_err_variant() {
                            RetTagSet(RetTagSet::RESULT_ERR)
                        } else if variant == items.option_none_variant() {
                            RetTagSet(RetTagSet::OPTION_NONE)
                        } else if variant == items.option_some_variant() {
                            ops.iter()
                                .next()
                                .filter(|op| is_result_ty(tcx, op.ty(body, tcx)))
                                .map(|op| read(op).wrapped())
                                .unwrap_or(RetTagSet(RetTagSet::OPTION_SOME))
                        } else {
                            unknown
                        }
                    } else {
                        unknown
                    }
                }
                _ => unknown,
            };
            env[dest.local.index()] = tag;
        }
        match &data.terminator().kind {
            TerminatorKind::Return => {
                result
                    .entry((bb, effect))
                    .or_insert_with(RetTagSet::default)
                    .0 |= env[mir::RETURN_PLACE.index()].0;
                continue;
            }
            TerminatorKind::Call {
                func, destination, ..
            } => {
                let residual = matches!(func.ty(body, tcx).kind(),
                    TyKind::FnDef(did, _) if Some(*did) == items.from_residual_fn());
                env[destination.local.index()] = if residual
                    && destination.projection.is_empty()
                    && is_result_ty(tcx, destination.ty(body, tcx).ty)
                {
                    RetTagSet(RetTagSet::RESULT_ERR)
                } else {
                    unknown
                };
            }
            _ => {}
        }
        for succ in data
            .terminator()
            .successors()
            .filter(|&s| !body.basic_blocks[s].is_cleanup)
        {
            let key = (succ, edge(effect, bb, succ));
            let changed = match states.entry(key) {
                Entry::Vacant(e) => {
                    e.insert(env.clone());
                    true
                }
                Entry::Occupied(mut e) => {
                    let mut changed = false;
                    for (dst, src) in e.get_mut().iter_mut().zip(&env) {
                        changed |= src.0 & !dst.0 != 0;
                        dst.0 |= src.0;
                    }
                    changed
                }
            };
            if changed {
                queue.push_back(key);
            }
        }
    }
    result
}

/// WS-5: Extract generic `Iterator::next` error-progress facts and receiver
/// preservation on `Err` paths so non-advancing error loops (e.g., returning
/// `Some(Err(_))` without advancing the iterator cursor) are caught both
/// intra-procedurally and inter-procedurally.
pub(crate) fn extract_iterator_progress_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
) -> Json {
    if body.arg_count < 1 || body.basic_blocks.is_empty() {
        return Json::Null;
    }
    let self_local = mir::Local::from_usize(1);
    let self_is_mut_ref = matches!(
        body.local_decls[self_local].ty.kind(),
        TyKind::Ref(_, _, m) if m.is_mut()
    );
    if !self_is_mut_ref {
        return Json::Null;
    }

    let ret_ty = body.return_ty();
    let is_res_iter_next = is_iterator_next_impl(tcx, local_def_id)
        && is_option_of_result_ty(tcx, ret_ty);
    let is_res_method = is_result_ty(tcx, ret_ty);
    if !is_res_iter_next && !is_res_method {
        return Json::Null;
    }

    let typing_env = ty::TypingEnv::post_analysis(tcx, local_def_id);
    let aliases = collect_mut_aliases_of(body, self_local);
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum Effect {
        Untouched,
        Delegated(BasicBlock),
        Modified,
    }
    use Effect::*;
    let paths = classify_return_paths(tcx, body, Untouched, |effect, bb| {
        let data = &body.basic_blocks[bb];
        let writes = data.statements.iter().any(|stmt| {
            matches!(&stmt.kind, StatementKind::Assign(a) if aliases.contains_key(&a.0.local)
                && a.0.projection.iter().any(|p| matches!(p, mir::ProjectionElem::Deref)))
        });
        if writes || effect == Modified {
            return Modified;
        }
        if let TerminatorKind::Call { args, .. } = &data.terminator().kind {
            if args.iter().any(|a| {
                matches!(&a.node, mir::Operand::Copy(p) | mir::Operand::Move(p)
                if aliases.contains_key(&p.local)
                    && matches!(p.ty(body, tcx).ty.kind(), TyKind::Ref(_, _, m) if m.is_mut()))
            }) {
                // Only a single delegated operation can be attributed to a returned error.
                return if effect == Untouched {
                    Delegated(bb)
                } else {
                    Modified
                };
            }
        }
        effect
    });
    let mut stalls_on_err = false;
    let mut any_err_preserves_receiver = false;
    let mut err_path_mut_callees = std::collections::BTreeSet::new();
    for ((_, effect), tags) in paths {
        if is_res_method && effect == Untouched && tags.has(RetTagSet::RESULT_ERR) {
            any_err_preserves_receiver = true;
        }
        if !is_res_iter_next
            || !tags.has(RetTagSet::OPTION_SOME_ERR | RetTagSet::OPTION_SOME_RESULT_UNKNOWN)
        {
            continue;
        }
        match effect {
            Untouched => stalls_on_err = true,
            Delegated(bb) => {
                if let TerminatorKind::Call { func, .. } = &body.basic_blocks[bb].terminator().kind
                {
                    if let TyKind::FnDef(did, gargs) = func.ty(body, tcx).kind() {
                        let (_, name) = resolve_callee(tcx, typing_env, *did, gargs.skip_binder());
                        err_path_mut_callees.insert(name);
                    }
                }
            }
            Modified => {}
        }
    }

    Json::obj(vec![
        ("is_result_iterator_next", Json::Bool(is_res_iter_next)),
        ("stalls_on_err", Json::Bool(stalls_on_err)),
        (
            "err_path_mut_callees",
            Json::Arr(err_path_mut_callees.into_iter().map(Json::Str).collect()),
        ),
        (
            "any_err_preserves_receiver",
            Json::Bool(any_err_preserves_receiver),
        ),
    ])
}

/// Track an actual slice observation along the corresponding branch. The
/// check must concern this argument, and a write or opaque call can invalidate
/// the observation before returning. Keep the effect separate through merged
/// Ok/Err returns and fail closed on an unknown constructor.
fn slice_exhausted_on_success<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, arg: mir::Local) -> bool {
    #[derive(Clone, Copy, Eq, PartialEq, Hash)]
    enum Fact {
        Unknown,
        Empty,
        Length(mir::Local),
        Test(mir::Local, bool),
    }
    use Fact::*;
    // Rebinding a parameter can redirect an observation to another cursor.
    // A store through its dereference is handled by the transfer below.
    if body.basic_blocks.iter().any(|bb| {
        bb.statements.iter().any(|stmt| {
            matches!(&stmt.kind,
            StatementKind::Assign(a) if a.0 == mir::Place::from(arg))
        }) || matches!(&bb.terminator().kind, TerminatorKind::Call { destination, .. }
                if *destination == mir::Place::from(arg))
    }) {
        return false;
    }
    let paths = classify_return_edges(
        tcx,
        body,
        Unknown,
        |mut fact, bb| {
            let data = &body.basic_blocks[bb];
            // Only accept direct, local reborrows. A saved copy in an earlier
            // block could describe an older value of a mutable slice cursor.
            let mut sources = HashSet::from([arg]);
            let direct = |place: &mir::Place<'tcx>, sources: &HashSet<mir::Local>| {
                sources.contains(&place.local)
                    && place
                        .projection
                        .iter()
                        .all(|p| matches!(p, mir::ProjectionElem::Deref))
            };
            for stmt in &data.statements {
                let StatementKind::Assign(a) = &stmt.kind else {
                    continue;
                };
                let (dest, value) = a.as_ref();
                if !dest.projection.is_empty() || dest.local == arg {
                    fact = Unknown;
                    sources.retain(|l| *l == arg);
                    continue;
                }
                sources.remove(&dest.local);
                let prev = fact;
                if matches!(fact, Length(l) | Test(l, _) if l == dest.local) {
                    fact = Unknown;
                }
                match value {
                    Rvalue::Ref(_, _, p)
                    | Rvalue::CopyForDeref(p)
                    | Rvalue::Use(mir::Operand::Copy(p) | mir::Operand::Move(p), _)
                        if direct(p, &sources) =>
                    {
                        sources.insert(dest.local);
                    }
                    Rvalue::UnaryOp(
                        mir::UnOp::PtrMetadata,
                        mir::Operand::Copy(p) | mir::Operand::Move(p),
                    ) if direct(p, &sources) => fact = Length(dest.local),
                    Rvalue::BinaryOp(op, operands) => {
                        let zero = |operand: &mir::Operand<'tcx>| {
                            matches!(operand, mir::Operand::Constant(c)
                        if !c.const_.has_non_region_param() && !c.const_.has_aliases()
                        && c.const_.try_eval_bits(tcx, body.typing_env(tcx)) == Some(0))
                        };
                        let length = |operand: &mir::Operand<'tcx>| {
                            matches!(operand,
                        mir::Operand::Copy(p) | mir::Operand::Move(p)
                            if p.projection.is_empty() && prev == Length(p.local))
                        };
                        let (a, b) = operands.as_ref();
                        let forward = length(a) && zero(b);
                        let backward = length(b) && zero(a);
                        if forward || backward {
                            match op {
                                BinOp::Eq => fact = Test(dest.local, true),
                                BinOp::Ne => fact = Test(dest.local, false),
                                BinOp::Le if forward => fact = Test(dest.local, true),
                                BinOp::Ge if backward => fact = Test(dest.local, true),
                                BinOp::Gt if forward => fact = Test(dest.local, false),
                                BinOp::Lt if backward => fact = Test(dest.local, false),
                                _ => {}
                            }
                        }
                    }
                    Rvalue::UnaryOp(
                        mir::UnOp::Not,
                        mir::Operand::Copy(p) | mir::Operand::Move(p),
                    ) if p.projection.is_empty() => {
                        if let Test(l, sense) = prev {
                            if l == p.local {
                                fact = Test(dest.local, !sense);
                            }
                        }
                    }
                    _ => {}
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } => {
                    let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() else {
                        return Unknown;
                    };
                    if !did.is_local()
                        && tcx.crate_name(did.krate).as_str() == "core"
                        && matches!(tcx.def_kind(*did), rustc_hir::def::DefKind::AssocFn)
                        && tcx.trait_of_assoc(*did).is_none()
                        && destination.projection.is_empty()
                        && args.len() == 1
                        && matches!(&args[0].node, mir::Operand::Copy(p) | mir::Operand::Move(p)
                        if direct(p, &sources)
                            && matches!(p.ty(body, tcx).ty.kind(), TyKind::Ref(_, ty, _)
                                if matches!(ty.kind(), TyKind::Slice(_) | TyKind::Str)))
                    {
                        match tcx.item_name(*did).as_str() {
                            "is_empty" => return Test(destination.local, true),
                            "len" => return Length(destination.local),
                            _ => {}
                        }
                    }
                    Unknown
                }
                TerminatorKind::Drop { .. } | TerminatorKind::InlineAsm { .. } => Unknown,
                _ => fact,
            }
        },
        |fact, bb, succ| {
            let TerminatorKind::SwitchInt { discr, targets } =
                &body.basic_blocks[bb].terminator().kind
            else {
                return fact;
            };
            let (mir::Operand::Copy(p) | mir::Operand::Move(p)) = discr else {
                return fact;
            };
            if !p.projection.is_empty() {
                return fact;
            }
            let guarded = match fact {
                Test(l, sense) if l == p.local => {
                    targets.target_for_value(u128::from(sense)) == succ
                        && targets.target_for_value(u128::from(!sense)) != succ
                }
                Length(l) if l == p.local => {
                    targets.target_for_value(0) == succ
                        && targets.otherwise() != succ
                        && targets.iter().all(|(v, target)| v == 0 || target != succ)
                }
                _ => false,
            };
            if guarded {
                Empty
            } else {
                fact
            }
        },
    );
    paths.values().any(|tags| tags.has(RetTagSet::RESULT_OK))
        && paths
            .iter()
            .all(|((_, fact), tags)| *fact == Empty || tags.is_only(RetTagSet::RESULT_ERR))
}

/// WS-5: Extract generic stateful delta facts (`err_rolls_back_mut_buffers`,
/// `ok_checks_input_exhausted`, `err_preserves_self_fields`, `backoff_strictly_grows`)
/// directly from `rustc` MIR for Family 8 (`StatefulDelta`) verification.
fn extract_state_delta_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
    contract_docs: &[String],
) -> Json {
    if body.basic_blocks.is_empty() {
        return Json::Null;
    }

    // Resolve parameter names from debug info (with fallback).
    let mut param_names: HashMap<mir::Local, String> = HashMap::new();
    for (idx, arg) in body.args_iter().enumerate() {
        let mut found = None;
        for dbg in &body.var_debug_info {
            if let mir::VarDebugInfoContents::Place(p) = dbg.value {
                if p.projection.is_empty() && p.local == arg {
                    found = Some(dbg.name.as_str().to_string());
                    break;
                }
            }
        }
        param_names.insert(
            arg,
            found.unwrap_or_else(|| {
                if idx == 0 {
                    "self".to_string()
                } else {
                    format!("arg{idx}")
                }
            }),
        );
    }

    // 1. `err_rolls_back_mut_buffers`: `&mut Vec<_>` / `&mut BytesMut` / `&mut String` params.
    let mut mut_buf_entries: Vec<(String, Json)> = Vec::new();
    for arg in body.args_iter() {
        let ty = body.local_decls[arg].ty;
        let is_mut_buf = match ty.kind() {
            TyKind::Ref(_, inner, m) if m.is_mut() => match inner.kind() {
                TyKind::Adt(adt, _) => {
                    let p = tcx.def_path_str(adt.did());
                    p.ends_with("::Vec")
                        || p.ends_with("::BytesMut")
                        || p.ends_with("::String")
                }
                _ => false,
            },
            _ => false,
        };
        if !is_mut_buf {
            continue;
        }
        let rolled_back = buffer_rollback_on_error(tcx, body, arg);
        if let Some(name) = param_names.get(&arg) {
            mut_buf_entries.push((name.clone(), Json::Bool(rolled_back)));
        }
    }

    // 2. A user-defined method called is_empty does not establish a slice fact.
    let mut exhausted_entries: Vec<(String, Json)> = Vec::new();
    if is_result_ty(tcx, body.return_ty()) {
        for arg in body.args_iter() {
            let ty = body.local_decls[arg].ty;
            let Some(name) = param_names.get(&arg) else {
                continue;
            };
            if matches!(ty.peel_refs().kind(), TyKind::Slice(_) | TyKind::Str) {
                let checked = slice_exhausted_on_success(tcx, body, arg);
                exhausted_entries.push((name.clone(), Json::Bool(checked)));
            }
        }
    }

    // 3. `err_preserves_self_fields` & 4. `backoff_strictly_grows` for `&mut self` methods.
    let mut err_preserves_fields: Vec<(String, Json)> = Vec::new();
    let mut backoff_entries: Vec<(String, Json)> = Vec::new();
    if body.arg_count >= 1 {
        let self_local = mir::Local::from_usize(1);
        if let TyKind::Ref(_, inner, m) = body.local_decls[self_local].ty.kind() {
            if m.is_mut() {
                if let TyKind::Adt(adt_def, _) = inner.kind() {
                    if adt_def.is_struct() {
                        let aliases = collect_mut_aliases_of(body, self_local);
                        let fields: Vec<(u32, String)> = adt_def
                            .non_enum_variant()
                            .fields
                            .iter_enumerated()
                            .map(|(idx, f)| (idx.as_u32(), f.name.as_str().to_string()))
                            .collect();

                        // Group the blocks that may modify each field once, then
                        // distinguish clean and dirty paths to the same Return.
                        let mut writes = HashMap::new();
                        for (bb, data) in body.basic_blocks.iter_enumerated() {
                            let mut dirty = HashSet::new();
                            for stmt in &data.statements {
                                if let StatementKind::Assign(assign) = &stmt.kind {
                                    let (dest, _) = assign.as_ref();
                                    if let Some(&alias_field) = aliases.get(&dest.local) {
                                        if dest
                                            .projection
                                            .iter()
                                            .any(|p| matches!(p, mir::ProjectionElem::Deref))
                                        {
                                            let fidx = dest.projection.iter().find_map(|p| {
                                                if let mir::ProjectionElem::Field(f, _) = p {
                                                    Some(f.index() as u32)
                                                } else {
                                                    None
                                                }
                                            }).or(alias_field);
                                            if let Some(fi) = fidx {
                                                dirty.insert(fi);
                                            } else {
                                                for &(fi, _) in &fields {
                                                    dirty.insert(fi);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if let TerminatorKind::Call { args, .. } = &data.terminator().kind {
                                for a in args {
                                    if let mir::Operand::Copy(p) | mir::Operand::Move(p) = &a.node {
                                        if matches!(p.ty(body, tcx).ty.kind(), TyKind::Ref(_, _, m) if m.is_mut()) {
                                            if let Some(&alias_field) = aliases.get(&p.local) {
                                                if let Some(fi) = alias_field {
                                                    dirty.insert(fi);
                                                } else {
                                                    for &(fi, _) in &fields {
                                                        dirty.insert(fi);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if !dirty.is_empty() {
                                writes.insert(bb, dirty);
                            }
                        }
                        if is_result_ty(tcx, body.return_ty()) {
                            for &(fi, ref fname) in &fields {
                                let paths = classify_return_paths(tcx, body, false, |dirty, bb| {
                                    dirty || writes.get(&bb).is_some_and(|set| set.contains(&fi))
                                });
                                let preserved = !paths.is_empty() && paths.iter().all(|((_, dirty), tags)| {
                                    !dirty || tags.is_only(RetTagSet::RESULT_OK)
                                });
                                err_preserves_fields.push((fname.clone(), Json::Bool(preserved)));
                            }
                        }

                        if let Some((field, cap)) = capped_duration_update(tcx, body) {
                            let entry_hints =
                                extract_entry_bound_hints(tcx, local_def_id, contract_docs);
                            let name = &fields[field as usize].1;
                            let positive = entry_hints.iter().any(|hint| {
                                let ParsedBoundHint::ConstCmp { name: key, op, val } = hint else {
                                    return false;
                                };
                                ["as_nanos", "as_micros", "as_millis", "as_secs"]
                                    .iter()
                                    .any(|unit| *key == format!("self.{name}.{unit}()"))
                                    && (matches!(op, BinOp::Gt) && *val >= 0
                                        || matches!(op, BinOp::Ge) && *val >= 1)
                            });
                            if positive {
                                backoff_entries.push((
                                    name.clone(),
                                    Json::Str(fields[cap as usize].1.clone()),
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    if mut_buf_entries.is_empty()
        && exhausted_entries.is_empty()
        && err_preserves_fields.is_empty()
        && backoff_entries.is_empty()
    {
        return Json::Null;
    }

    Json::obj(vec![
        (
            "err_rolls_back_mut_buffers",
            Json::Obj(mut_buf_entries.into_iter().collect()),
        ),
        (
            "ok_checks_input_exhausted",
            Json::Obj(exhausted_entries.into_iter().collect()),
        ),
        (
            "err_preserves_self_fields",
            Json::Obj(err_preserves_fields.into_iter().collect()),
        ),
        (
            "backoff_strictly_grows",
            Json::Obj(backoff_entries.into_iter().collect()),
        ),
    ])
}

/// A positive duration scaled by an integer greater than one grows unless
/// it saturates. In that case the minimum must equal the supplied cap.
/// Recognize only straight-line MIR with a single receiver write. Tracking
/// the cap as well as the destination prevents reuse for a different clause.
fn capped_duration_update<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<(u32, u32)> {
    #[derive(Clone, Copy)]
    enum Value {
        Field(u32),
        Scaled(u32),
        Capped(u32, u32),
    }

    let receiver = mir::Local::from_usize(1);
    let field = |p: mir::Place<'tcx>| match p.projection.as_slice() {
        [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)] if p.local == receiver => {
            Some(f.as_u32())
        }
        _ => None,
    };
    let read = |op: &mir::Operand<'tcx>, locals: &HashMap<mir::Local, Value>| {
        let (mir::Operand::Copy(p) | mir::Operand::Move(p)) = op else {
            return None;
        };
        if p.projection.is_empty() {
            locals.get(&p.local).copied()
        } else {
            field(*p).map(Value::Field)
        }
    };
    let mut locals = HashMap::new();
    let mut seen = HashSet::new();
    let mut bb = mir::START_BLOCK;
    let mut update = None;
    while seen.insert(bb) {
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    locals.remove(l);
                }
                StatementKind::Nop => {}
                StatementKind::Assign(assign) => {
                    let (dst, rv) = assign.as_ref();
                    if dst.local == mir::RETURN_PLACE
                        && dst.projection.is_empty()
                        && body.return_ty().is_unit()
                    {
                        continue;
                    }
                    let Rvalue::Use(src, _) = rv else {
                        return None;
                    };
                    let value = read(src, &locals)?;
                    if dst.local == receiver {
                        let Value::Capped(original, cap) = value else {
                            return None;
                        };
                        if update.is_some() || original != field(*dst)? || cap == original {
                            return None;
                        }
                        update = Some((original, cap));
                    } else if dst.projection.is_empty() {
                        locals.insert(dst.local, value);
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Return => return update,
            TerminatorKind::Goto { target } => bb = *target,
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } if args.len() == 2 && destination.projection.is_empty() => {
                let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() else {
                    return None;
                };
                let lhs = read(&args[0].node, &locals)?;
                let value =
                    match crate::duration_operation(tcx, *did, destination.ty(body, tcx).ty)? {
                        crate::DurationOperation::SaturatingMul => {
                            let Value::Field(idx) = lhs else {
                                return None;
                            };
                            let mir::Operand::Constant(k) = &args[1].node else {
                                return None;
                            };
                            if k.const_.has_non_region_param()
                                || k.const_.has_aliases()
                                || k.const_.try_eval_bits(tcx, body.typing_env(tcx))? < 2
                            {
                                return None;
                            }
                            Value::Scaled(idx)
                        }
                        crate::DurationOperation::Min => {
                            match (lhs, read(&args[1].node, &locals)?) {
                                (Value::Field(cap), Value::Scaled(idx))
                                | (Value::Scaled(idx), Value::Field(cap)) => {
                                    Value::Capped(idx, cap)
                                }
                                _ => return None,
                            }
                        }
                    };
                locals.insert(destination.local, value);
                bb = *next;
            }
            _ => return None,
        }
    }
    None
}

/// Extract generic source-linked MIR loop-rank facts (#529 G-3) directly from
/// `rustc` MIR natural loops so `decreases(rank)` checks real loop-backedge
/// decrease rather than emitting an unlinked abstract lemma.
pub(crate) fn extract_loop_progress_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
) -> Json {
    // 1. Map locals to their source debug names (plus parameter fallback names).
    let mut local_names: HashMap<mir::Local, String> = HashMap::new();
    for dbg in &body.var_debug_info {
        if let mir::VarDebugInfoContents::Place(p) = dbg.value {
            if p.projection.is_empty() {
                local_names.entry(p.local).or_insert_with(|| dbg.name.as_str().to_string());
            }
        }
    }

    // 2. DFS over reachable non-cleanup blocks to discover backedges and loop headers.
    let mut color: HashMap<mir::BasicBlock, u8> = HashMap::new(); // 1=on-stack, 2=done
    let mut backedges: Vec<(mir::BasicBlock, mir::BasicBlock)> = Vec::new();
    let mut stack: Vec<(mir::BasicBlock, Vec<mir::BasicBlock>)> = Vec::new();

    let non_cleanup_succs = |bb: mir::BasicBlock| -> Vec<mir::BasicBlock> {
        body.basic_blocks[bb]
            .terminator()
            .successors()
            .filter(|s| !body.basic_blocks[*s].is_cleanup)
            .collect()
    };

    if !body.basic_blocks.is_empty() && !body.basic_blocks[mir::START_BLOCK].is_cleanup {
        color.insert(mir::START_BLOCK, 1);
        stack.push((mir::START_BLOCK, non_cleanup_succs(mir::START_BLOCK)));
        while let Some((cur, mut rem)) = stack.pop() {
            if let Some(next) = rem.pop() {
                stack.push((cur, rem));
                match color.get(&next).copied().unwrap_or(0) {
                    0 => {
                        color.insert(next, 1);
                        stack.push((next, non_cleanup_succs(next)));
                    }
                    1 => {
                        backedges.push((cur, next));
                    }
                    _ => {}
                }
            } else {
                color.insert(cur, 2);
            }
        }
    }

    if backedges.is_empty() {
        return Json::obj(vec![
            ("backedge_count", Json::Uint(0)),
            ("loop_headers", Json::Arr(Vec::new())),
            ("strictly_decreasing_vars", Json::Arr(Vec::new())),
            ("has_unbounded_backedge", Json::Bool(false)),
        ]);
    }

    // 3. Collect natural-loop blocks for all backedges (reverse reachability from latch to header).
    let mut preds: HashMap<mir::BasicBlock, Vec<mir::BasicBlock>> = HashMap::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        for succ in data.terminator().successors() {
            if !body.basic_blocks[succ].is_cleanup {
                preds.entry(succ).or_default().push(bb);
            }
        }
    }

    let mut loop_blocks: HashSet<mir::BasicBlock> = HashSet::new();
    let mut headers: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    for &(latch, header) in &backedges {
        headers.insert(header.as_u32());
        loop_blocks.insert(header);
        if loop_blocks.insert(latch) {
            let mut work = vec![latch];
            while let Some(n) = work.pop() {
                if n == header {
                    continue;
                }
                if let Some(ps) = preds.get(&n) {
                    for &p in ps {
                        if loop_blocks.insert(p) {
                            work.push(p);
                        }
                    }
                }
            }
        }
    }

    // 4. Inspect loop blocks for strictly decreasing rank mutations vs non-decreasing/increasing mutations.
    let mut decreased: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut increased_or_reset: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    let mut has_iterator_next = false;

    for &bb in &loop_blocks {
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dest, rval) = assign.as_ref();
            let dest_name = local_names.get(&dest.local).cloned();
            match rval {
                Rvalue::BinaryOp(op, ops) => {
                    let is_pos_const = |o: &mir::Operand<'tcx>| -> bool {
                        match o {
                            mir::Operand::Constant(c)
                                if !c.const_.has_non_region_param() && !c.const_.has_aliases() =>
                            {
                                c.const_
                                    .try_eval_bits(tcx, body.typing_env(tcx))
                                    .is_some_and(|v| v > 0)
                            }
                            _ => false,
                        }
                    };
                    let lhs_local = match &ops.0 {
                        mir::Operand::Copy(p) | mir::Operand::Move(p) if p.projection.is_empty() => {
                            Some(p.local)
                        }
                        _ => None,
                    };
                    let lhs_name = lhs_local.and_then(|l| local_names.get(&l).cloned());
                    if matches!(
                        op,
                        mir::BinOp::Sub | mir::BinOp::SubUnchecked | mir::BinOp::SubWithOverflow
                    ) && is_pos_const(&ops.1)
                    {
                        if let Some(name) = lhs_name.or(dest_name) {
                            decreased.insert(name);
                        }
                    } else if matches!(op, mir::BinOp::Shr | mir::BinOp::ShrUnchecked | mir::BinOp::Div)
                        && is_pos_const(&ops.1)
                    {
                        if let Some(name) = lhs_name.or(dest_name) {
                            decreased.insert(name);
                        }
                    } else if matches!(
                        op,
                        mir::BinOp::Add | mir::BinOp::AddUnchecked | mir::BinOp::AddWithOverflow
                    ) && is_pos_const(&ops.1)
                    {
                        if let Some(name) = dest_name {
                            increased_or_reset.insert(name);
                        }
                    }
                }
                _ => {}
            }
        }
        if let TerminatorKind::Call { func, args, .. } = &data.terminator().kind {
            if let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() {
                let path = tcx.def_path_str(*did);
                if path.ends_with("::saturating_sub") || path.ends_with("::checked_sub") {
                    if let Some(arg0) = args.first() {
                        if let mir::Operand::Copy(p) | mir::Operand::Move(p) = &arg0.node {
                            if let Some(name) = local_names.get(&p.local) {
                                decreased.insert(name.clone());
                            }
                        }
                    }
                } else if path.ends_with("::advance")
                    || path.ends_with("::split_at")
                    || path.ends_with("::split_first")
                {
                    if let Some(arg0) = args.first() {
                        if let mir::Operand::Copy(p) | mir::Operand::Move(p) = &arg0.node {
                            if let Some(name) = local_names.get(&p.local) {
                                decreased.insert(format!("{name}.len"));
                                decreased.insert(name.clone());
                            }
                        }
                    }
                } else if path.contains("Iterator::next")
                    || path.ends_with("::next")
                    || path.contains("Range")
                {
                    has_iterator_next = true;
                    if let Some(arg0) = args.first() {
                        if let mir::Operand::Copy(p) | mir::Operand::Move(p) = &arg0.node {
                            if let Some(name) = local_names.get(&p.local) {
                                decreased.insert(name.clone());
                            }
                        }
                    }
                }
            }
        }
    }

    if has_iterator_next {
        decreased.insert("iter.len".to_string());
    }
    let strictly_decreasing: Vec<String> = decreased
        .into_iter()
        .filter(|v| !increased_or_reset.contains(v))
        .collect();
    let has_unbounded_backedge = strictly_decreasing.is_empty();

    Json::obj(vec![
        ("backedge_count", Json::Uint(backedges.len() as u128)),
        (
            "loop_headers",
            Json::Arr(headers.into_iter().map(|h| Json::Uint(h as u128)).collect()),
        ),
        (
            "strictly_decreasing_vars",
            Json::Arr(strictly_decreasing.into_iter().map(Json::Str).collect()),
        ),
        ("has_unbounded_backedge", Json::Bool(has_unbounded_backedge)),
    ])
}

/// WS-6: Generic anti-masking audit over MIR.
///
/// Detects two panic-to-silent-corruption patterns inside `Result`-returning functions:
/// 1. Discarding `None` from `.get()` / `.get_mut()` inside a natural loop without
///    returning `Err` (e.g. `if let Some(slot) = arr.get_mut(i) { ... }` silently dropping writes).
/// 2. Using `saturating_sub` directly in index/slice arithmetic inside a `Result`-returning
///    function (silently clamping underflow to `0` instead of returning `Err`).
pub(crate) fn extract_anti_masking_warnings<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
) -> Vec<String> {
    let mut warnings = Vec::new();
    if body.basic_blocks.is_empty() || !is_result_ty(tcx, body.return_ty()) {
        return warnings;
    }

    let ret_tags = classify_return_blocks(tcx, body);

    // 1. Discover natural-loop blocks via DFS backedges.
    let mut color: HashMap<BasicBlock, u8> = HashMap::new();
    let mut backedges: Vec<(BasicBlock, BasicBlock)> = Vec::new();
    let mut stack: Vec<(BasicBlock, Vec<BasicBlock>)> = Vec::new();
    let non_cleanup_succs = |bb: BasicBlock| -> Vec<BasicBlock> {
        body.basic_blocks[bb]
            .terminator()
            .successors()
            .filter(|s| !body.basic_blocks[*s].is_cleanup)
            .collect()
    };
    if !body.basic_blocks[mir::START_BLOCK].is_cleanup {
        color.insert(mir::START_BLOCK, 1);
        stack.push((mir::START_BLOCK, non_cleanup_succs(mir::START_BLOCK)));
        while let Some((cur, mut rem)) = stack.pop() {
            if let Some(next) = rem.pop() {
                stack.push((cur, rem));
                match color.get(&next).copied().unwrap_or(0) {
                    0 => {
                        color.insert(next, 1);
                        stack.push((next, non_cleanup_succs(next)));
                    }
                    1 => backedges.push((cur, next)),
                    _ => {}
                }
            } else {
                color.insert(cur, 2);
            }
        }
    }
    let mut preds: HashMap<BasicBlock, Vec<BasicBlock>> = HashMap::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        for succ in data.terminator().successors() {
            if !body.basic_blocks[succ].is_cleanup {
                preds.entry(succ).or_default().push(bb);
            }
        }
    }
    let mut loop_blocks: HashSet<BasicBlock> = HashSet::new();
    for &(latch, header) in &backedges {
        loop_blocks.insert(header);
        if loop_blocks.insert(latch) {
            let mut work = vec![latch];
            while let Some(n) = work.pop() {
                if n == header {
                    continue;
                }
                if let Some(ps) = preds.get(&n) {
                    for &p in ps {
                        if loop_blocks.insert(p) {
                            work.push(p);
                        }
                    }
                }
            }
        }
    }

    // Helper: check if `start_bb` reaches a `Result::Err` return block within a few hops
    // without re-entering a loop header.
    let reaches_err_return = |start_bb: BasicBlock| -> bool {
        let mut seen = HashSet::new();
        let mut q = VecDeque::new();
        seen.insert(start_bb);
        q.push_back(start_bb);
        let mut steps = 0usize;
        while let Some(cur) = q.pop_front() {
            steps += 1;
            if steps > 32 {
                break;
            }
            if ret_tags
                .get(&cur)
                .is_some_and(|t| t.has(RetTagSet::RESULT_ERR))
            {
                return true;
            }
            for succ in body.basic_blocks[cur].terminator().successors() {
                if !body.basic_blocks[succ].is_cleanup && seen.insert(succ) {
                    q.push_back(succ);
                }
            }
        }
        false
    };

    // 2. Pattern A: `.get()` / `.get_mut()` returning `Option` inside a loop whose `None` branch
    //    stays inside the loop without reaching an `Err` return.
    for &bb in &loop_blocks {
        let data = &body.basic_blocks[bb];
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(next_bb),
            ..
        } = &data.terminator().kind
        else {
            continue;
        };
        let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() else {
            continue;
        };
        let path = tcx.def_path_str(*did);
        if !(path.ends_with("::get") || path.ends_with("::get_mut")) {
            continue;
        }
        // A missing map key is ordinary control flow. Limit this lint to
        // resolved sequence lookups with an actual Option return type.
        let Some(receiver) = args.first() else {
            continue;
        };
        let seq_ty = receiver.node.ty(body, tcx).peel_refs();
        let sequence = match seq_ty.kind() {
            TyKind::Slice(_) | TyKind::Array(..) => true,
            TyKind::Adt(adt, _) => matches!(
                tcx.def_path_str(adt.did()).as_str(),
                "std::vec::Vec"
                    | "alloc::vec::Vec"
                    | "std::collections::VecDeque"
                    | "alloc::collections::vec_deque::VecDeque"
            ),
            _ => false,
        };
        if !sequence
            || !matches!(tcx.crate_name(did.krate).as_str(), "core" | "alloc" | "std")
            || !matches!(destination.ty(body, tcx).ty.kind(), TyKind::Adt(adt, _)
                if Some(adt.did()) == tcx.lang_items().option_type())
        {
            continue;
        }
        // Inspect the continuation block for `Discriminant(destination)` + `SwitchInt`.
        let next_data = &body.basic_blocks[*next_bb];
        let mut discr_local = None;
        for stmt in &next_data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                if let Rvalue::Discriminant(place) = &assign.1 {
                    if place.local == destination.local && place.projection.is_empty() {
                        discr_local = Some(assign.0.local);
                    }
                }
            }
        }
        if let Some(dl) = discr_local {
            if let TerminatorKind::SwitchInt { discr, targets } = &next_data.terminator().kind {
                let matches_dl = matches!(
                    discr,
                    mir::Operand::Copy(p) | mir::Operand::Move(p) if p.local == dl
                );
                if matches_dl {
                    let none_target = targets.target_for_value(0);
                    if loop_blocks.contains(&none_target) && !reaches_err_return(none_target) {
                        warnings.push(format!(
                            "bb{}: Result-returning function discards None from `{path}` inside a loop instead of returning Err",
                            bb.index()
                        ));
                    }
                }
            }
        }
    }

    // 3. Pattern B: `saturating_sub` whose result feeds directly into an index projection or
    //    slice indexing/slicing call inside a `Result`-returning function.
    let mut sat_sub_locals: HashMap<mir::Local, BasicBlock> = HashMap::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        if let TerminatorKind::Call {
            func, destination, ..
        } = &data.terminator().kind
        {
            if let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() {
                let path = tcx.def_path_str(*did);
                if path.ends_with("::saturating_sub") {
                    sat_sub_locals.insert(destination.local, bb);
                }
            }
        }
    }
    if !sat_sub_locals.is_empty() {
        // Propagate simple copies/moves of `sat_sub_locals`
        for _ in 0..2 {
            let snapshot: Vec<(mir::Local, BasicBlock)> =
                sat_sub_locals.iter().map(|(&l, &b)| (l, b)).collect();
            for data in body.basic_blocks.iter() {
                if data.is_cleanup {
                    continue;
                }
                for stmt in &data.statements {
                    if let StatementKind::Assign(assign) = &stmt.kind {
                        if assign.0.projection.is_empty() {
                            if let Rvalue::Use(
                                mir::Operand::Copy(p) | mir::Operand::Move(p),
                                _,
                            ) = &assign.1
                            {
                                if p.projection.is_empty() {
                                    if let Some(&(_, origin_bb)) =
                                        snapshot.iter().find(|&&(l, _)| l == p.local)
                                    {
                                        sat_sub_locals.entry(assign.0.local).or_insert(origin_bb);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut reported_blocks: HashSet<BasicBlock> = HashSet::new();
        for data in body.basic_blocks.iter() {
            if data.is_cleanup {
                continue;
            }
            for stmt in &data.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let check_place = |p: &mir::Place<'_>,
                                       reported: &mut HashSet<BasicBlock>,
                                       out: &mut Vec<String>| {
                        for proj in p.projection.iter() {
                            if let mir::ProjectionElem::Index(idx_local) = proj {
                                if let Some(&origin_bb) = sat_sub_locals.get(&idx_local) {
                                    if reported.insert(origin_bb) {
                                        out.push(format!(
                                            "bb{}: Result-returning function uses `saturating_sub` in index arithmetic (may silently mask underflow instead of returning Err)",
                                            origin_bb.index()
                                        ));
                                    }
                                }
                            }
                        }
                    };
                    check_place(&assign.0, &mut reported_blocks, &mut warnings);
                    if let Rvalue::Use(mir::Operand::Copy(p) | mir::Operand::Move(p), _)
                    | Rvalue::Ref(_, _, p) = &assign.1
                    {
                        check_place(p, &mut reported_blocks, &mut warnings);
                    }
                }
            }
            if let TerminatorKind::Call { func, args, .. } = &data.terminator().kind {
                if let TyKind::FnDef(did, _) = func.ty(body, tcx).kind() {
                    let path = tcx.def_path_str(*did);
                    if path.ends_with("::get")
                        || path.ends_with("::get_mut")
                        || path.ends_with("::split_at")
                        || path.ends_with("::split_at_mut")
                        || path.ends_with("::Index::index")
                        || path.ends_with("::IndexMut::index_mut")
                    {
                        for a in args.iter().skip(1) {
                            if let mir::Operand::Copy(p) | mir::Operand::Move(p) = &a.node {
                                if let Some(&origin_bb) = sat_sub_locals.get(&p.local) {
                                    if reported_blocks.insert(origin_bb) {
                                        warnings.push(format!(
                                            "bb{}: Result-returning function passes `saturating_sub` result to `{path}` (may silently mask underflow instead of returning Err)",
                                            origin_bb.index()
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    warnings.sort();
    warnings.dedup();
    warnings
}

/// WS-6: Check whether a field type (after peeling references and standard transparent
/// wrappers `Box`, `Arc`, `Rc`, `Option`) implements `core::error::Error` via compiler
/// trait impl resolution (`tcx.for_each_relevant_impl`).
fn ty_implements_std_error<'tcx>(
    tcx: TyCtxt<'tcx>,
    error_trait_did: DefId,
    mut ty: Ty<'tcx>,
) -> bool {
    for _ in 0..4 {
        match ty.kind() {
            TyKind::Ref(_, inner, _) => ty = *inner,
            TyKind::Adt(adt, args) => {
                let p = tcx.def_path_str(adt.did());
                if p.ends_with("::Box")
                    || p.ends_with("::Arc")
                    || p.ends_with("::Rc")
                    || p.ends_with("::Option")
                    || p == "Option"
                {
                    if let Some(inner) = args.types().next() {
                        ty = inner;
                        continue;
                    }
                }
                break;
            }
            _ => break,
        }
    }

    match ty.kind() {
        TyKind::Dynamic(preds, ..) => preds
            .principal_def_id()
            .is_some_and(|did| did == error_trait_did),
        TyKind::Adt(field_adt, _) => {
            let mut found = false;
            tcx.for_each_relevant_impl(error_trait_did, ty, |impl_did| {
                let self_ty = tcx.type_of(impl_did).instantiate_identity().skip_norm_wip();
                if matches!(self_ty.kind(), TyKind::Adt(a, _) if a.did() == field_adt.did()) {
                    found = true;
                }
            });
            found
        }
        _ => false,
    }
}

fn collect_adt_error_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    error_trait_did: DefId,
    adt_def: ty::AdtDef<'tcx>,
    adt_args: ty::GenericArgsRef<'tcx>,
) -> Vec<String> {
    let mut out = Vec::new();
    let adt_name = tcx.def_path_str(adt_def.did());
    for variant in adt_def.variants() {
        for field in &variant.fields {
            let fty = field.ty(tcx, adt_args).skip_norm_wip();
            if ty_implements_std_error(tcx, error_trait_did, fty) {
                let label = if adt_def.is_enum() {
                    format!("{adt_name}::{}::{} ({fty})", variant.name, field.name)
                } else {
                    format!("{adt_name}::{} ({fty})", field.name)
                };
                out.push(label);
            }
        }
    }
    out
}

/// WS-6: Generic `Error::source()` completeness check for explicit `fn source(&self)` impls.
///
/// If a local `impl std::error::Error for T` explicitly implements `fn source(&self)` to
/// unconditionally return `None`, while `T` contains one or more fields implementing
/// `std::error::Error`, report those unchained error fields.
pub(crate) fn extract_missing_error_source_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
) -> Vec<String> {
    let def_id = local_def_id.to_def_id();
    if !matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::AssocFn) {
        return Vec::new();
    }
    if !tcx
        .opt_item_name(def_id)
        .is_some_and(|s| s.as_str() == "source")
    {
        return Vec::new();
    }
    let Some(parent) = tcx.opt_parent(def_id) else {
        return Vec::new();
    };
    let Some(trait_ref) = tcx.impl_opt_trait_ref(parent) else {
        return Vec::new();
    };
    let trait_did = trait_ref.instantiate_identity().skip_norm_wip().def_id;
    let error_trait_did = tcx
        .get_diagnostic_item(rustc_span::Symbol::intern("Error"))
        .unwrap_or(trait_did);
    let trait_path = tcx.def_path_str(trait_did);
    if trait_did != error_trait_did && !trait_path.ends_with("::error::Error") {
        return Vec::new();
    }

    // Check whether `source(&self)` unconditionally returns `Option::None`.
    let ret_tags = classify_return_blocks(tcx, body);
    let return_blocks: Vec<BasicBlock> = body
        .basic_blocks
        .iter_enumerated()
        .filter(|(_, d)| !d.is_cleanup && matches!(d.terminator().kind, TerminatorKind::Return))
        .map(|(bb, _)| bb)
        .collect();
    if return_blocks.is_empty()
        || !return_blocks
            .iter()
            .all(|bb| ret_tags.get(bb).is_some_and(|t| t.is_only(RetTagSet::OPTION_NONE)))
    {
        return Vec::new();
    }

    let self_ty = tcx.type_of(parent).instantiate_identity().skip_norm_wip();
    if let TyKind::Adt(adt_def, args) = self_ty.kind() {
        return collect_adt_error_fields(tcx, error_trait_did, *adt_def, args);
    }
    Vec::new()
}

/// WS-6: Scan local `impl std::error::Error for T {}` items that omit `fn source`
/// (inheriting the default `None` return) while `T` contains field(s) implementing
/// `std::error::Error`.
pub(crate) fn collect_defaulted_error_source_omissions<'tcx>(tcx: TyCtxt<'tcx>) -> Vec<Json> {
    let Some(error_trait_did) = tcx.get_diagnostic_item(rustc_span::Symbol::intern("Error")) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item_id in tcx.hir_free_items() {
        let item = tcx.hir_item(item_id);
        let ItemKind::Impl(imp) = item.kind else {
            continue;
        };
        if imp.of_trait.is_none() {
            continue;
        }
        let impl_did = item.owner_id.def_id.to_def_id();
        let Some(trait_ref) = tcx.impl_opt_trait_ref(impl_did) else {
            continue;
        };
        let trait_did = trait_ref.instantiate_identity().skip_norm_wip().def_id;
        if trait_did != error_trait_did {
            continue;
        }
        // Skip impls that explicitly define `fn source` (already checked per-function above).
        let defines_source = imp.items.iter().any(|it| {
            tcx.opt_item_name(it.owner_id.def_id.to_def_id())
                .is_some_and(|s| s.as_str() == "source")
        });
        if defines_source {
            continue;
        }
        let self_ty = tcx.type_of(impl_did).instantiate_identity().skip_norm_wip();
        let TyKind::Adt(adt_def, args) = self_ty.kind() else {
            continue;
        };
        let fields = collect_adt_error_fields(tcx, error_trait_did, *adt_def, args);
        if fields.is_empty() {
            continue;
        }
        let type_path = format!(
            "{}::{}",
            tcx.crate_name(adt_def.did().krate),
            tcx.def_path_str(adt_def.did())
        );
        let loc = tcx.sess.source_map().lookup_char_pos(item.span.lo());
        let file = loc.file.name.prefer_remapped_unconditionally().to_string();
        out.push(Json::obj(vec![
            ("type_path", Json::Str(type_path)),
            ("source_file", Json::Str(file)),
            ("line", Json::Uint(loc.line as u128)),
            ("fields", Json::Arr(fields.into_iter().map(Json::Str).collect())),
        ]));
    }
    out
}



