//! LLVM 22 `DataLayout` parser and ABI type layout / GEP offset calculator (#201).
//!
//! Implements the LLVM Language Reference data layout specification for scalars,
//! opaque/address-space pointers, arrays, standard and packed structs, named
//! type resolution with cycle detection, and constant/symbolic GEP byte offset
//! calculation.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;

/// Alignment specification in bits (ABI and preferred).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AlignmentSpec {
    pub abi_bits: u32,
    pub pref_bits: u32,
}

impl AlignmentSpec {
    pub const fn abi_bytes(self) -> usize {
        let bytes = (self.abi_bits as usize).div_ceil(8);
        if bytes == 0 { 1 } else { bytes }
    }

    pub const fn pref_bytes(self) -> usize {
        let bytes = (self.pref_bits as usize).div_ceil(8);
        if bytes == 0 { 1 } else { bytes }
    }
}

/// Pointer layout specification for an LLVM address space.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PointerLayout {
    pub address_space: u32,
    pub size_bits: u32,
    pub abi_bits: u32,
    pub pref_bits: u32,
    pub index_bits: u32,
}

impl PointerLayout {
    pub const fn size_bytes(self) -> usize {
        (self.size_bits as usize).div_ceil(8)
    }

    pub const fn abi_bytes(self) -> usize {
        let bytes = (self.abi_bits as usize).div_ceil(8);
        if bytes == 0 { 1 } else { bytes }
    }
}

/// Endianness specified in LLVM `target datalayout`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Endianness {
    Little,
    Big,
}

const DEFAULT_POINTER: PointerLayout = PointerLayout {
    address_space: 0,
    size_bits: 64,
    abi_bits: 64,
    pref_bits: 64,
    index_bits: 64,
};

fn default_int_alignments() -> BTreeMap<u32, AlignmentSpec> {
    BTreeMap::from([
        (1, AlignmentSpec { abi_bits: 8, pref_bits: 8 }),
        (8, AlignmentSpec { abi_bits: 8, pref_bits: 8 }),
        (16, AlignmentSpec { abi_bits: 16, pref_bits: 16 }),
        (32, AlignmentSpec { abi_bits: 32, pref_bits: 32 }),
        (64, AlignmentSpec { abi_bits: 32, pref_bits: 64 }),
    ])
}

fn default_float_alignments() -> BTreeMap<u32, AlignmentSpec> {
    BTreeMap::from([
        (16, AlignmentSpec { abi_bits: 16, pref_bits: 16 }),
        (32, AlignmentSpec { abi_bits: 32, pref_bits: 32 }),
        (64, AlignmentSpec { abi_bits: 64, pref_bits: 64 }),
        (80, AlignmentSpec { abi_bits: 128, pref_bits: 128 }),
        (128, AlignmentSpec { abi_bits: 128, pref_bits: 128 }),
    ])
}

/// Parsed LLVM `target datalayout` specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DataLayout {
    pub raw: String,
    pub endianness: Endianness,
    pub mangling: Option<String>,
    pub pointers: BTreeMap<u32, PointerLayout>,
    pub int_alignments: BTreeMap<u32, AlignmentSpec>,
    pub float_alignments: BTreeMap<u32, AlignmentSpec>,
    pub aggregate_alignment: AlignmentSpec,
    pub stack_align_bits: Option<u32>,
    pub native_int_widths: Vec<u32>,
}

impl DataLayout {
    /// Parse an LLVM `target datalayout` string fail-closed on malformed or unknown tokens.
    pub fn parse(spec: &str) -> Result<Self, ExecError> {
        let trimmed = spec.trim();
        if trimmed.is_empty() {
            return Err(ExecError::DataLayout(
                "target datalayout must be a non-empty string".to_string(),
            ));
        }

        let mut endianness = Endianness::Big; // LLVM default unless `e` appears
        let mut mangling: Option<String> = None;
        let mut pointers: BTreeMap<u32, PointerLayout> = BTreeMap::new();
        let mut int_alignments: BTreeMap<u32, AlignmentSpec> = BTreeMap::new();
        let mut float_alignments: BTreeMap<u32, AlignmentSpec> = BTreeMap::new();
        let mut aggregate_alignment = AlignmentSpec {
            abi_bits: 0,
            pref_bits: 64,
        };
        let mut stack_align_bits: Option<u32> = None;
        let mut native_int_widths: Vec<u32> = Vec::new();

        for token in trimmed.split('-') {
            if token.is_empty() {
                continue;
            }
            if token == "e" {
                endianness = Endianness::Little;
            } else if token == "E" {
                endianness = Endianness::Big;
            } else if let Some(m) = token.strip_prefix("m:") {
                if m.is_empty() {
                    return Err(ExecError::DataLayout(format!(
                        "malformed mangling token `{token}`"
                    )));
                }
                mangling = Some(m.to_string());
            } else if let Some(rest) = token.strip_prefix('p') {
                // p[n]:size:abi[:pref[:idx]]
                let parts: Vec<&str> = rest.split(':').collect();
                if parts.len() < 3 || parts.len() > 5 {
                    return Err(ExecError::DataLayout(format!(
                        "malformed pointer layout token `{token}`"
                    )));
                }
                let addr_space = if parts[0].is_empty() {
                    0
                } else {
                    parts[0].parse::<u32>().map_err(|_| {
                        ExecError::DataLayout(format!("invalid pointer addrspace in `{token}`"))
                    })?
                };
                let size_bits = parse_pos_u32(parts[1], token)?;
                let abi_bits = parse_pos_u32(parts[2], token)?;
                let pref_bits = if parts.len() >= 4 {
                    parse_pos_u32(parts[3], token)?
                } else {
                    abi_bits
                };
                let index_bits = if parts.len() == 5 {
                    parse_pos_u32(parts[4], token)?
                } else {
                    size_bits
                };
                pointers.insert(
                    addr_space,
                    PointerLayout {
                        address_space: addr_space,
                        size_bits,
                        abi_bits,
                        pref_bits,
                        index_bits,
                    },
                );
            } else if let Some(rest) = token.strip_prefix('i') {
                let parts: Vec<&str> = rest.split(':').collect();
                if parts.len() < 2 || parts.len() > 3 {
                    return Err(ExecError::DataLayout(format!(
                        "malformed integer layout token `{token}`"
                    )));
                }
                let width = parse_pos_u32(parts[0], token)?;
                let abi_bits = parse_pos_u32(parts[1], token)?;
                let pref_bits = if parts.len() == 3 {
                    parse_pos_u32(parts[2], token)?
                } else {
                    abi_bits
                };
                int_alignments.insert(width, AlignmentSpec { abi_bits, pref_bits });
            } else if let Some(rest) = token.strip_prefix('f') {
                let parts: Vec<&str> = rest.split(':').collect();
                if parts.len() < 2 || parts.len() > 3 {
                    return Err(ExecError::DataLayout(format!(
                        "malformed float layout token `{token}`"
                    )));
                }
                let width = parse_pos_u32(parts[0], token)?;
                let abi_bits = parse_pos_u32(parts[1], token)?;
                let pref_bits = if parts.len() == 3 {
                    parse_pos_u32(parts[2], token)?
                } else {
                    abi_bits
                };
                float_alignments.insert(width, AlignmentSpec { abi_bits, pref_bits });
            } else if let Some(rest) = token.strip_prefix("a:") {
                let parts: Vec<&str> = rest.split(':').collect();
                if parts.is_empty() || parts.len() > 2 {
                    return Err(ExecError::DataLayout(format!(
                        "malformed aggregate alignment token `{token}`"
                    )));
                }
                let abi_bits = parts[0].parse::<u32>().map_err(|_| {
                    ExecError::DataLayout(format!("malformed aggregate abi bits in `{token}`"))
                })?;
                let pref_bits = if parts.len() == 2 {
                    parts[1].parse::<u32>().map_err(|_| {
                        ExecError::DataLayout(format!("malformed aggregate pref bits in `{token}`"))
                    })?
                } else {
                    abi_bits
                };
                aggregate_alignment = AlignmentSpec { abi_bits, pref_bits };
            } else if let Some(rest) = token.strip_prefix('S') {
                let bits = parse_pos_u32(rest, token)?;
                stack_align_bits = Some(bits);
            } else if let Some(rest) = token.strip_prefix("ni:") {
                if rest.is_empty() {
                    return Err(ExecError::DataLayout(format!(
                        "malformed non-integral address space token `{token}`"
                    )));
                }
                for p in rest.split(':') {
                    let _ = p.parse::<u32>().map_err(|_| {
                        ExecError::DataLayout(format!("malformed ni token `{token}`"))
                    })?;
                }
            } else if let Some(rest) = token.strip_prefix('n') {
                let mut widths = Vec::new();
                for p in rest.split(':') {
                    widths.push(parse_pos_u32(p, token)?);
                }
                native_int_widths = widths;
            } else if token.starts_with('v')
                || token.starts_with('F')
                || token.starts_with('P')
                || token.starts_with('G')
                || token.starts_with('A')
            {
                // Recognized LLVM secondary layout attributes (vector align, function ptr, globals, alloca AS).
                continue;
            } else {
                return Err(ExecError::DataLayout(format!(
                    "unrecognized LLVM datalayout token `{token}`"
                )));
            }
        }

        pointers.entry(0).or_insert(DEFAULT_POINTER);

        Ok(Self {
            raw: trimmed.to_string(),
            endianness,
            mangling,
            pointers,
            int_alignments,
            float_alignments,
            aggregate_alignment,
            stack_align_bits,
            native_int_widths,
        })
    }

    pub fn pointer_layout(&self, address_space: u32) -> PointerLayout {
        if let Some(p) = self.pointers.get(&address_space) {
            return *p;
        }
        let p0 = self.pointers.get(&0).copied().unwrap_or(DEFAULT_POINTER);
        PointerLayout {
            address_space,
            ..p0
        }
    }

    pub fn pointer_width_bits(&self) -> u32 {
        self.pointer_layout(0).size_bits
    }

    pub fn pointer_align_bytes(&self) -> usize {
        self.pointer_layout(0).abi_bytes()
    }

    pub fn int_align_bytes(&self, bits: u32) -> Result<usize, ExecError> {
        if bits == 0 {
            return Err(ExecError::DataLayout(
                "invalid integer bit width 0".to_string(),
            ));
        }
        let mut table = default_int_alignments();
        for (&k, &v) in &self.int_alignments {
            table.insert(k, v);
        }
        if let Some(spec) = table.get(&bits) {
            return Ok(spec.abi_bytes());
        }
        if let Some((_, spec)) = table.range(bits..).next() {
            return Ok(spec.abi_bytes());
        }
        let (_, spec) = table
            .iter()
            .next_back()
            .ok_or_else(|| ExecError::DataLayout("empty integer alignment table".to_string()))?;
        Ok(spec.abi_bytes())
    }

    pub fn float_align_bytes(&self, bits: u32) -> Result<usize, ExecError> {
        let mut table = default_float_alignments();
        for (&k, &v) in &self.float_alignments {
            table.insert(k, v);
        }
        table
            .get(&bits)
            .map(|s| s.abi_bytes())
            .ok_or_else(|| ExecError::DataLayout(format!("unsupported float bit width {bits}")))
    }
}

fn parse_pos_u32(s: &str, token: &str) -> Result<u32, ExecError> {
    let v = s
        .parse::<u32>()
        .map_err(|_| ExecError::DataLayout(format!("malformed numeric value in `{token}`")))?;
    if v == 0 {
        return Err(ExecError::DataLayout(format!(
            "zero width/alignment forbidden in `{token}`"
        )));
    }
    Ok(v)
}

/// Structured LLVM IR type AST.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LlvmType {
    Void,
    Int(u32),
    Ptr(u32),
    Float(u32),
    Array {
        count: usize,
        element: Box<LlvmType>,
    },
    Struct {
        fields: Vec<LlvmType>,
        packed: bool,
    },
    Named(String),
    Opaque(String),
}

impl LlvmType {
    /// Format back into canonical LLVM IR textual syntax.
    pub fn format(&self) -> String {
        match self {
            Self::Void => "void".to_string(),
            Self::Int(b) => format!("i{b}"),
            Self::Ptr(0) => "ptr".to_string(),
            Self::Ptr(aspace) => format!("ptr addrspace({aspace})"),
            Self::Float(16) => "half".to_string(),
            Self::Float(32) => "float".to_string(),
            Self::Float(64) => "double".to_string(),
            Self::Float(80) => "x86_fp80".to_string(),
            Self::Float(128) => "fp128".to_string(),
            Self::Float(b) => format!("f{b}"),
            Self::Array { count, element } => format!("[{count} x {}]", element.format()),
            Self::Struct { fields, packed } => {
                let inner = fields
                    .iter()
                    .map(Self::format)
                    .collect::<Vec<_>>()
                    .join(", ");
                if *packed {
                    format!("<{{ {inner} }}>")
                } else {
                    format!("{{ {inner} }}")
                }
            }
            Self::Named(n) => n.clone(),
            Self::Opaque(raw) => {
                if raw.is_empty() {
                    "opaque".to_string()
                } else {
                    raw.clone()
                }
            }
        }
    }

    pub fn is_ptr(&self) -> bool {
        matches!(self, Self::Ptr(_))
    }

    pub fn int_bits(&self) -> Option<u32> {
        match self {
            Self::Int(b) => Some(*b),
            _ => None,
        }
    }
}

/// Split `text` on top-level `sep` characters, respecting balanced delimiters and quotes.
pub(crate) fn split_top_level(text: &str, sep: char) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut depth: i32 = 0;
    let mut in_quotes = false;
    let mut prev_escape = false;
    for ch in text.chars() {
        if ch == '"' && !prev_escape {
            in_quotes = !in_quotes;
            cur.push(ch);
            prev_escape = false;
            continue;
        }
        prev_escape = in_quotes && ch == '\\' && !prev_escape;
        if !in_quotes {
            match ch {
                '(' | '[' | '{' | '<' => {
                    depth += 1;
                    cur.push(ch);
                }
                ')' | ']' | '}' | '>' => {
                    depth -= 1;
                    cur.push(ch);
                }
                c if c == sep && depth == 0 => {
                    let trimmed = cur.trim();
                    if !trimmed.is_empty() {
                        parts.push(trimmed.to_string());
                    }
                    cur.clear();
                }
                _ => cur.push(ch),
            }
        } else {
            cur.push(ch);
        }
    }
    let tail = cur.trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    parts
}

/// Parse an LLVM IR type expression.
pub fn parse_llvm_type(text: &str) -> Result<LlvmType, ExecError> {
    let s = text.trim();
    if s.is_empty() {
        return Err(ExecError::DataLayout("empty LLVM type".to_string()));
    }
    match s {
        "void" => return Ok(LlvmType::Void),
        "opaque" => return Ok(LlvmType::Opaque("opaque".to_string())),
        "ptr" => return Ok(LlvmType::Ptr(0)),
        "half" | "bfloat" => return Ok(LlvmType::Float(16)),
        "float" => return Ok(LlvmType::Float(32)),
        "double" => return Ok(LlvmType::Float(64)),
        "x86_fp80" => return Ok(LlvmType::Float(80)),
        "fp128" => return Ok(LlvmType::Float(128)),
        _ => {}
    }

    if let Some(rest) = s.strip_prefix("ptr") {
        let rest = rest.trim();
        if let Some(inner) = rest
            .strip_prefix("addrspace(")
            .and_then(|x| x.strip_suffix(')'))
        {
            let aspace = inner.trim().parse::<u32>().map_err(|_| {
                ExecError::DataLayout(format!("malformed pointer addrspace type `{s}`"))
            })?;
            return Ok(LlvmType::Ptr(aspace));
        }
    }

    if let Some(digits) = s.strip_prefix('i') {
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            let bits = digits
                .parse::<u32>()
                .map_err(|_| ExecError::DataLayout(format!("invalid integer type `{s}`")))?;
            if bits == 0 {
                return Err(ExecError::DataLayout(format!(
                    "zero-bit integer type `{s}` is invalid"
                )));
            }
            return Ok(LlvmType::Int(bits));
        }
    }

    if s.starts_with('%') {
        return Ok(LlvmType::Named(s.to_string()));
    }

    if let Some(inner) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
        let inner = inner.trim();
        if let Some((cnt_str, elem_str)) = inner.split_once(" x ") {
            let count = cnt_str.trim().parse::<usize>().map_err(|_| {
                ExecError::DataLayout(format!("malformed array count in `{s}`"))
            })?;
            let element = parse_llvm_type(elem_str)?;
            return Ok(LlvmType::Array {
                count,
                element: Box::new(element),
            });
        }
        return Err(ExecError::DataLayout(format!(
            "malformed LLVM array type `{s}`"
        )));
    }

    if let Some(inner) = s.strip_prefix("<{").and_then(|x| x.strip_suffix("}>")) {
        let inner = inner.trim();
        let fields = if inner.is_empty() {
            Vec::new()
        } else {
            split_top_level(inner, ',')
                .into_iter()
                .map(|p| parse_llvm_type(&p))
                .collect::<Result<Vec<_>, _>>()?
        };
        return Ok(LlvmType::Struct {
            fields,
            packed: true,
        });
    }

    if let Some(inner) = s.strip_prefix('{').and_then(|x| x.strip_suffix('}')) {
        let inner = inner.trim();
        let fields = if inner.is_empty() {
            Vec::new()
        } else {
            split_top_level(inner, ',')
                .into_iter()
                .map(|p| parse_llvm_type(&p))
                .collect::<Result<Vec<_>, _>>()?
        };
        return Ok(LlvmType::Struct {
            fields,
            packed: false,
        });
    }

    if s.ends_with('*') {
        return Ok(LlvmType::Ptr(0));
    }

    Err(ExecError::DataLayout(format!("unsupported LLVM type `{s}`")))
}

/// Computed ABI layout for a resolved LLVM type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypeLayout {
    pub size_bytes: usize,
    pub abi_align_bytes: usize,
    pub field_offsets: Vec<usize>,
}

/// Round `offset` up to the nearest multiple of `alignment`.
pub const fn align_up(offset: usize, alignment: usize) -> usize {
    if alignment <= 1 {
        return offset;
    }
    let rem = offset % alignment;
    if rem == 0 {
        offset
    } else {
        offset + (alignment - rem)
    }
}

/// Return `true` iff `value` is a positive power of two.
pub const fn is_power_of_two(value: usize) -> bool {
    value > 0 && (value & (value - 1)) == 0
}

/// Return `true` iff `required_align` is a positive power of two that does not exceed
/// and divides `guaranteed_align`.
pub const fn alignment_divides(guaranteed_align: usize, required_align: usize) -> bool {
    if required_align == 0 || guaranteed_align == 0 || !is_power_of_two(required_align) {
        return false;
    }
    required_align <= guaranteed_align && guaranteed_align.is_multiple_of(required_align)
}

/// Resolve named LLVM types with explicit cycle detection.
pub fn resolve_type<'a>(
    ty: &'a LlvmType,
    named_types: &'a BTreeMap<String, LlvmType>,
) -> Result<&'a LlvmType, ExecError> {
    let mut seen = BTreeSet::new();
    let mut cur = ty;
    while let LlvmType::Named(name) = cur {
        if !seen.insert(name.as_str()) {
            return Err(ExecError::DataLayout(format!(
                "cyclic named LLVM type `{name}`"
            )));
        }
        cur = named_types.get(name).ok_or_else(|| {
            ExecError::DataLayout(format!("unresolved named LLVM type `{name}`"))
        })?;
    }
    Ok(cur)
}

/// Compute exact ABI size, alignment, padding, and field offsets under `datalayout`.
pub fn compute_type_layout(
    ty: &LlvmType,
    datalayout: &DataLayout,
    named_types: &BTreeMap<String, LlvmType>,
) -> Result<TypeLayout, ExecError> {
    let resolved = resolve_type(ty, named_types)?;
    match resolved {
        LlvmType::Void => Ok(TypeLayout {
            size_bytes: 0,
            abi_align_bytes: 1,
            field_offsets: Vec::new(),
        }),
        LlvmType::Opaque(raw) => Err(ExecError::DataLayout(format!(
            "cannot compute layout of opaque LLVM type `{raw}`"
        ))),
        LlvmType::Int(bits) => {
            let store_bytes = (*bits as usize).div_ceil(8).max(1);
            let align_b = datalayout.int_align_bytes(*bits)?;
            let alloc_size = if *bits >= 8 {
                align_up(store_bytes, align_b)
            } else {
                store_bytes
            };
            Ok(TypeLayout {
                size_bytes: alloc_size,
                abi_align_bytes: align_b,
                field_offsets: Vec::new(),
            })
        }
        LlvmType::Ptr(aspace) => {
            let ptr = datalayout.pointer_layout(*aspace);
            Ok(TypeLayout {
                size_bytes: ptr.size_bytes(),
                abi_align_bytes: ptr.abi_bytes(),
                field_offsets: Vec::new(),
            })
        }
        LlvmType::Float(bits) => {
            let align_b = datalayout.float_align_bytes(*bits)?;
            let size_b = align_up((*bits as usize).div_ceil(8), align_b);
            Ok(TypeLayout {
                size_bytes: size_b,
                abi_align_bytes: align_b,
                field_offsets: Vec::new(),
            })
        }
        LlvmType::Array { count, element } => {
            let elem_layout = compute_type_layout(element, datalayout, named_types)?;
            let stride = align_up(elem_layout.size_bytes, elem_layout.abi_align_bytes);
            let total = stride.checked_mul(*count).ok_or_else(|| {
                ExecError::DataLayout("array layout size overflow".to_string())
            })?;
            Ok(TypeLayout {
                size_bytes: total,
                abi_align_bytes: elem_layout.abi_align_bytes,
                field_offsets: Vec::new(),
            })
        }
        LlvmType::Struct { fields, packed } => {
            let mut offset = 0usize;
            let mut max_align = if *packed {
                1
            } else {
                datalayout.aggregate_alignment.abi_bytes().max(1)
            };
            let mut offsets = Vec::with_capacity(fields.len());
            for f in fields {
                let fl = compute_type_layout(f, datalayout, named_types)?;
                let field_align = if *packed { 1 } else { fl.abi_align_bytes };
                offset = align_up(offset, field_align);
                offsets.push(offset);
                offset = offset.checked_add(fl.size_bytes).ok_or_else(|| {
                    ExecError::DataLayout("struct layout size overflow".to_string())
                })?;
                if !*packed && fl.abi_align_bytes > max_align {
                    max_align = fl.abi_align_bytes;
                }
            }
            let total_size = if *packed {
                offset
            } else {
                align_up(offset, max_align)
            };
            Ok(TypeLayout {
                size_bytes: total_size,
                abi_align_bytes: max_align,
                field_offsets: offsets,
            })
        }
        LlvmType::Named(_) => unreachable!("resolved above"),
    }
}

/// Dynamic stride term in a GEP byte offset: `(operand_name, index_bits, stride_bytes)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DynamicGepTerm {
    pub operand: String,
    pub index_bits: u32,
    pub stride_bytes: usize,
}

/// Result of computing byte offset for an LLVM `getelementptr` instruction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GepOffsetResult {
    pub const_offset_bytes: i128,
    pub dynamic_terms: Vec<DynamicGepTerm>,
    pub result_element_type: LlvmType,
}

impl GepOffsetResult {
    pub fn is_constant(&self) -> bool {
        self.dynamic_terms.is_empty()
    }
}

fn parse_signed_int_literal(token: &str, bits: u32) -> Option<i128> {
    let val = token.trim().parse::<i128>().ok()?;
    if bits == 0 || bits >= 128 {
        return Some(val);
    }
    let mask = (1i128 << bits) - 1;
    let u = val & mask;
    let sign = 1i128 << (bits - 1);
    if (u & sign) != 0 {
        Some(u - (1i128 << bits))
    } else {
        Some(u)
    }
}

/// Compute exact constant + dynamic stride byte offsets of an LLVM `getelementptr`.
pub fn compute_gep_offset(
    base_type: &LlvmType,
    indices: &[(LlvmType, String)],
    datalayout: &DataLayout,
    named_types: &BTreeMap<String, LlvmType>,
) -> Result<GepOffsetResult, ExecError> {
    if indices.is_empty() {
        return Err(ExecError::DataLayout(
            "GEP requires at least one index".to_string(),
        ));
    }

    let mut const_offset: i128 = 0;
    let mut dynamic_terms = Vec::new();

    // First index steps over `base_type` elements.
    let (first_ty, first_tok) = &indices[0];
    let first_bits = first_ty.int_bits().ok_or_else(|| {
        ExecError::DataLayout(format!(
            "GEP index must have integer type, got `{}`",
            first_ty.format()
        ))
    })?;
    let first_layout = compute_type_layout(base_type, datalayout, named_types)?;
    let first_stride = align_up(first_layout.size_bytes, first_layout.abi_align_bytes);
    if let Some(first_val) = parse_signed_int_literal(first_tok, first_bits) {
        let delta = first_val
            .checked_mul(first_stride as i128)
            .ok_or_else(|| ExecError::DataLayout("GEP first-index byte offset overflow".to_string()))?;
        const_offset = const_offset
            .checked_add(delta)
            .ok_or_else(|| ExecError::DataLayout("GEP constant offset overflow".to_string()))?;
    } else {
        dynamic_terms.push(DynamicGepTerm {
            operand: first_tok.trim().to_string(),
            index_bits: first_bits,
            stride_bytes: first_stride,
        });
    }

    let mut current_ty = resolve_type(base_type, named_types)?.clone();
    for (idx_ty, idx_tok) in &indices[1..] {
        let idx_bits = idx_ty.int_bits().ok_or_else(|| {
            ExecError::DataLayout(format!(
                "GEP index must have integer type, got `{}`",
                idx_ty.format()
            ))
        })?;
        let idx_val = parse_signed_int_literal(idx_tok, idx_bits);
        match &current_ty {
            LlvmType::Struct { fields, .. } => {
                let Some(field_idx_i) = idx_val else {
                    return Err(ExecError::DataLayout(format!(
                        "struct GEP requires constant field index, got `{idx_tok}`"
                    )));
                };
                if field_idx_i < 0 || (field_idx_i as usize) >= fields.len() {
                    return Err(ExecError::DataLayout(format!(
                        "struct GEP field index {field_idx_i} out of bounds (len={})",
                        fields.len()
                    )));
                }
                let field_idx = field_idx_i as usize;
                let layout = compute_type_layout(&current_ty, datalayout, named_types)?;
                const_offset = const_offset
                    .checked_add(layout.field_offsets[field_idx] as i128)
                    .ok_or_else(|| ExecError::DataLayout("GEP struct offset overflow".to_string()))?;
                current_ty = resolve_type(&fields[field_idx], named_types)?.clone();
            }
            LlvmType::Array { element, .. } => {
                let elem_layout = compute_type_layout(element, datalayout, named_types)?;
                let stride = align_up(elem_layout.size_bytes, elem_layout.abi_align_bytes);
                if let Some(v) = idx_val {
                    let delta = v
                        .checked_mul(stride as i128)
                        .ok_or_else(|| ExecError::DataLayout("GEP array stride overflow".to_string()))?;
                    const_offset = const_offset
                        .checked_add(delta)
                        .ok_or_else(|| ExecError::DataLayout("GEP array offset overflow".to_string()))?;
                } else {
                    dynamic_terms.push(DynamicGepTerm {
                        operand: idx_tok.trim().to_string(),
                        index_bits: idx_bits,
                        stride_bytes: stride,
                    });
                }
                current_ty = resolve_type(element, named_types)?.clone();
            }
            other => {
                return Err(ExecError::DataLayout(format!(
                    "cannot index further into non-aggregate LLVM type `{}`",
                    other.format()
                )));
            }
        }
    }

    Ok(GepOffsetResult {
        const_offset_bytes: const_offset,
        dynamic_terms,
        result_element_type: current_ty,
    })
}
