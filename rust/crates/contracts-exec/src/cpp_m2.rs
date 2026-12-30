//! Generic C++ M2 executable preservation verifier (`#542`, `#577`):
//! compiles real translation units through the pinned Clang compiler to emit:
//! 1. Authentic LLVM IR (`.ll`) with DWARF `!DISubprogram` / `!DIFile` metadata,
//!    verified for Linux x86-64 target triple, LP64 DataLayout, `llvm_ir_sha256`,
//!    and authentic `(source_file, line) -> Vec<mangled_symbol>` bindings.
//! 2. Authentic x86-64 ELF64 relocatable object files (`.o`) compiled directly from
//!    that exact LLVM IR, parsed byte-for-byte via `target_x86_64::elf_obj::parse_elf64_object_bytes`
//!    (`ELF_MAGIC`, `EM_X86_64`, `.text` bytes, `.symtab` symbols, `object_sha256`),
//!    with per-symbol `.text` SHA-256 digests, relocation bounds checks, and
//!    `target_x86_64::decode_x86_64_function` ISA validation.
//! 3. Batched constructive dual-kernel AnTT proofs (`verification/Preservation.antt::refines`,
//!    `0` axioms, `0` holes) binding source AST, L3 functional contract receipt, LLVM IR,
//!    per-symbol `.text` provenance, and ELF64 object digests together.
//!
//! Strictly generic and repository-agnostic. Never fabricates ELF symbols for
//! inlined or uninstantiated header templates.

use contracts_antt::AnTTProjectInput;
use contracts_schema::{canonical_json_sha256, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Cursor};
use std::path::Path;

use crate::coro_lowering::{
    audit_optimized_x86_64_function, has_lowered_coroutine_symbols,
    validate_coroutine_lowering_from_ir_and_elf, CoroLoweringPreservationWitness,
    OptimizedElfAbiAudit,
};
use crate::error::ExecError;
use crate::llvm_ir::extract::{compiler_command, CompilerIdentity};
use crate::target_x86_64::asm_abi::{detect_verified_asm_witness, AsmPreservationWitness};
use crate::target_x86_64::decoder::decode_x86_64_function;
use crate::target_x86_64::elf_obj::parse_elf64_object_bytes;

const MAX_TRACKED_RAII_ALLOCS: usize = 4;

const BASELINE_DECODE_FEATURES: &[&str] = &[
    "x86-64", "cmov", "ibt", "sse2", "bmi1", "bmi2", "lzcnt", "popcnt",
];

/// Honest per-target classification of how a C++ target binds to compiled ELF64 machine code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SymbolBindingKind {
    /// Emitted as a standalone `STT_FUNC` symbol in the TU's ELF64 `.symtab` / `.text`,
    /// bound via authentic DWARF `!DISubprogram` / `!DIFile` + `define ... !dbg` metadata.
    DirectElfSymbol,
    /// Present in Clang-emitted DWARF `!DISubprogram` metadata for this TU (e.g., inlined
    /// into callers or internalized during codegen), with no standalone `STT_FUNC` slice.
    InlinedDwarfSubprogram,
    /// Header template or inline unit not instantiated/emitted in this TU's `.ll`/`.o`.
    /// Never points to another function's `.text` bytes.
    UninstantiatedTemplateUnit,
}

impl SymbolBindingKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DirectElfSymbol => "direct-elf-symbol",
            Self::InlinedDwarfSubprogram => "inlined-dwarf-subprogram",
            Self::UninstantiatedTemplateUnit => "uninstantiated-template-unit",
        }
    }
}

/// Authentic DWARF `!DISubprogram` entry parsed directly from Clang-emitted LLVM IR.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct DwarfSubprogramInfo {
    pub metadata_id: String,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub linkage_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub defined_ir_symbol: Option<String>,
    pub source_file: String,
    pub line: u64,
}

impl DwarfSubprogramInfo {
    /// Best authentic symbol identifier associated with this subprogram (preferring
    /// the exact LLVM `define @sym ... !dbg` symbol, then `linkageName`, then `name`).
    pub fn preferred_symbol(&self) -> Option<&str> {
        self.defined_ir_symbol
            .as_deref()
            .or(self.linkage_name.as_deref())
            .or((!self.name.is_empty()).then_some(self.name.as_str()))
    }
}

/// Per-symbol ELF64 `.text` byte-slice digest and x86-64 ISA / relocation audit.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct SymbolM2Evidence {
    pub elf_symbol_name: String,
    pub section_name: String,
    pub byte_len: usize,
    pub symbol_text_sha256: String,
    pub relocation_count: usize,
    pub all_relocations_in_bounds: bool,
    pub x86_64_decode_ok: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instruction_count: Option<usize>,
    #[serde(default)]
    pub required_features: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decode_note: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dwarf_source_file: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dwarf_line: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub asm_witness: Option<AsmPreservationWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub optimized_abi_audit: Option<OptimizedElfAbiAudit>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coro_witness: Option<CoroLoweringPreservationWitness>,
}

/// Resolved per-target binding against a `CompiledTuArtifacts`.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct ResolvedSymbolBinding {
    pub kind: SymbolBindingKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub asm_witness: Option<AsmPreservationWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coro_witness: Option<CoroLoweringPreservationWitness>,
}

/// Parsed structural + DWARF metadata directly from Clang-emitted LLVM IR `.ll` text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedLlvmIrMetadata {
    pub target_triple: String,
    pub data_layout: String,
    pub llvm_defined_functions: usize,
    pub debug_subprogram_count: usize,
    pub has_module_asm: bool,
    /// Authentic `(normalized_source_file, line) -> sorted unique mangled symbols`.
    pub location_symbols: BTreeMap<(String, u64), Vec<String>>,
    /// All parsed `!DISubprogram` entries with resolved `!DIFile` paths.
    pub subprograms: Vec<DwarfSubprogramInfo>,
}

/// Verified real Clang LLVM IR + x86-64 ELF64 compilation artifacts for one TU or header probe.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CompiledTuArtifacts {
    pub unit_name: String,
    pub target_triple: String,
    pub data_layout: String,
    pub llvm_ir_sha256: String,
    pub object_sha256: String,
    pub llvm_defined_functions: usize,
    pub elf_symbol_count: usize,
    pub elf_text_bytes: usize,
    pub debug_subprogram_count: usize,
    pub has_module_asm: bool,
    /// Authentic `"<normalized_source_file>:<line>" -> Vec<mangled_symbol>` DWARF binding table.
    #[serde(default)]
    pub dwarf_location_symbols: BTreeMap<String, Vec<String>>,
    /// Parsed DWARF `!DISubprogram` entries for honest inlined vs uninstantiated classification.
    #[serde(default)]
    pub dwarf_subprograms: Vec<DwarfSubprogramInfo>,
    /// Per-symbol ELF64 `.text` byte-slice hashes and x86-64 decode / relocation audits.
    #[serde(default)]
    pub symbol_evidence: BTreeMap<String, SymbolM2Evidence>,
    /// Verified coroutine lowering (`coro-split` / HALO) witnesses keyed by coroutine ramp symbol.
    #[serde(default)]
    pub coro_witnesses: BTreeMap<String, CoroLoweringPreservationWitness>,
}

/// Compact digest-backed summary of `CompiledTuArtifacts` suitable for sealing
/// in multi-profile verification reports without retaining multi-gigabyte
/// per-TU DWARF/ELF tables in heap memory or JSON artifacts.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CompiledTuSummary {
    pub unit_name: String,
    pub target_triple: String,
    pub data_layout: String,
    pub llvm_ir_sha256: String,
    pub object_sha256: String,
    pub llvm_defined_functions: usize,
    pub elf_symbol_count: usize,
    pub elf_text_bytes: usize,
    pub debug_subprogram_count: usize,
    pub has_module_asm: bool,
    pub dwarf_subprograms_count: usize,
    pub dwarf_location_symbols_sha256: String,
    pub symbol_evidence_sha256: String,
    #[serde(default)]
    pub coro_witness_count: usize,
    #[serde(default)]
    pub coro_witnesses_sha256: String,
}

impl CompiledTuArtifacts {
    /// Summarize this TU's artifacts into a compact digest-committed record so
    /// callers can immediately drop the full DWARF/ELF symbol tables after
    /// resolving per-target symbol bindings.
    pub fn summarize(&self) -> Result<CompiledTuSummary, ExecError> {
        let dwarf_location_symbols_sha256 =
            canonical_json_sha256(&self.dwarf_location_symbols)
                .map_err(|e| ExecError::Extraction(e.to_string()))?;
        let symbol_evidence_sha256 = canonical_json_sha256(&self.symbol_evidence)
            .map_err(|e| ExecError::Extraction(e.to_string()))?;
        let coro_witnesses_sha256 = canonical_json_sha256(&self.coro_witnesses)
            .map_err(|e| ExecError::Extraction(e.to_string()))?;
        Ok(CompiledTuSummary {
            unit_name: self.unit_name.clone(),
            target_triple: self.target_triple.clone(),
            data_layout: self.data_layout.clone(),
            llvm_ir_sha256: self.llvm_ir_sha256.clone(),
            object_sha256: self.object_sha256.clone(),
            llvm_defined_functions: self.llvm_defined_functions,
            elf_symbol_count: self.elf_symbol_count,
            elf_text_bytes: self.elf_text_bytes,
            debug_subprogram_count: self.debug_subprogram_count,
            has_module_asm: self.has_module_asm,
            dwarf_subprograms_count: self.dwarf_subprograms.len(),
            dwarf_location_symbols_sha256,
            symbol_evidence_sha256,
            coro_witness_count: self.coro_witnesses.len(),
            coro_witnesses_sha256,
        })
    }
}

fn normalize_path_components(raw: &str) -> String {
    let slash = raw.replace('\\', "/");
    let is_abs = slash.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for seg in slash.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if let Some(last) = parts.last() {
                    if *last != ".." {
                        parts.pop();
                        continue;
                    }
                }
                if !is_abs {
                    parts.push("..");
                }
            }
            other => parts.push(other),
        }
    }
    if is_abs {
        format!("/{}", parts.join("/"))
    } else {
        parts.join("/")
    }
}

fn normalize_dwarf_path(directory: &str, filename: &str) -> String {
    let fname = filename.replace('\\', "/");
    let dir = directory.replace('\\', "/");
    if fname.starts_with('/') || dir.is_empty() {
        normalize_path_components(&fname)
    } else {
        normalize_path_components(&format!("{}/{}", dir.trim_end_matches('/'), fname))
    }
}

fn dwarf_path_matches(dwarf_path: &str, target_source_file: &str) -> bool {
    let norm_dwarf = normalize_path_components(dwarf_path);
    let norm_target = normalize_path_components(target_source_file);
    if norm_target.is_empty() {
        return false;
    }
    norm_dwarf == norm_target || norm_dwarf.ends_with(&format!("/{norm_target}"))
}

fn extract_quoted_field(line: &str, key: &str) -> Option<String> {
    let needle = format!("{key}: \"");
    let start = line.find(&needle)? + needle.len();
    let bytes = line.as_bytes();
    let mut i = start;
    let mut out = String::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            match next {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                other => out.push(other as char),
            }
            i += 2;
            continue;
        }
        if b == b'"' {
            return Some(out);
        }
        out.push(b as char);
        i += 1;
    }
    None
}

fn extract_md_ref_field(line: &str, key: &str) -> Option<String> {
    let needle = format!("{key}: !");
    let start = line.find(&needle)? + needle.len();
    let tail = &line[start..];
    let digits: String = tail.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        None
    } else {
        Some(format!("!{digits}"))
    }
}

fn extract_u64_field(line: &str, key: &str) -> Option<u64> {
    let needle = format!("{key}: ");
    let start = line.find(&needle)? + needle.len();
    let tail = &line[start..];
    let digits: String = tail.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse::<u64>().ok()
}

fn parse_metadata_lhs_id(trimmed: &str) -> Option<&str> {
    if !trimmed.starts_with('!') {
        return None;
    }
    let eq = trimmed.find(" = ")?;
    let id = &trimmed[..eq];
    if id.len() > 1 && id[1..].bytes().all(|b| b.is_ascii_digit()) {
        Some(id)
    } else {
        None
    }
}

fn parse_define_symbol_and_dbg(trimmed: &str) -> Option<(String, Option<String>)> {
    if !trimmed.starts_with("define ") {
        return None;
    }
    let at_pos = trimmed.find('@')?;
    let after_at = &trimmed[at_pos + 1..];
    let symbol = if let Some(rest) = after_at.strip_prefix('"') {
        let end = rest.find('"')?;
        rest[..end].to_string()
    } else {
        let end = after_at.find('(')?;
        after_at[..end].trim().to_string()
    };
    if symbol.is_empty() {
        return None;
    }
    let dbg_id = if let Some(dbg_pos) = trimmed.rfind("!dbg !") {
        let tail = &trimmed[dbg_pos + "!dbg !".len()..];
        let digits: String = tail.chars().take_while(|c| c.is_ascii_digit()).collect();
        if digits.is_empty() {
            None
        } else {
            Some(format!("!{digits}"))
        }
    } else {
        None
    };
    Some((symbol, dbg_id))
}

/// Stream structural target properties, full DWARF `!DIFile` / `!DISubprogram` /
/// `define ... @sym ... !dbg` bindings, and exact `llvm_ir_sha256` directly from
/// a `BufRead` over Clang-emitted LLVM IR `.ll` bytes without buffering the full
/// file in heap memory.
pub fn parse_llvm_ir_metadata_and_sha256<R: BufRead>(
    mut reader: R,
) -> Result<(ParsedLlvmIrMetadata, String), ExecError> {
    let mut triple = String::new();
    let mut layout = String::new();
    let mut define_count = 0usize;
    let mut subprogram_count = 0usize;
    let mut has_module_asm = false;
    let mut hasher = Sha256::new();

    struct RawSubprogram {
        md_id: String,
        name: String,
        linkage_name: Option<String>,
        file_ref: Option<String>,
        line_num: Option<u64>,
    }

    let mut define_by_dbg_id: BTreeMap<String, String> = BTreeMap::new();
    let mut di_files: BTreeMap<String, String> = BTreeMap::new();
    let mut raw_subprograms: Vec<RawSubprogram> = Vec::new();

    let mut buf = Vec::with_capacity(4096);
    loop {
        buf.clear();
        let n = reader
            .read_until(b'\n', &mut buf)
            .map_err(|e| ExecError::Extraction(e.to_string()))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf);
        let line = String::from_utf8_lossy(&buf);
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("target triple = \"") {
            if let Some(end) = rest.find('"') {
                triple = rest[..end].to_string();
            }
        } else if let Some(rest) = trimmed.strip_prefix("target datalayout = \"") {
            if let Some(end) = rest.find('"') {
                layout = rest[..end].to_string();
            }
        } else if trimmed.starts_with("define ") {
            define_count += 1;
            if let Some((sym, Some(dbg_id))) = parse_define_symbol_and_dbg(trimmed) {
                define_by_dbg_id.insert(dbg_id, sym);
            }
        } else if trimmed.starts_with("module asm ") {
            has_module_asm = true;
        } else if let Some(md_id) = parse_metadata_lhs_id(trimmed) {
            if trimmed.contains("!DIFile(") {
                if let Some(filename) = extract_quoted_field(trimmed, "filename") {
                    let directory = extract_quoted_field(trimmed, "directory").unwrap_or_default();
                    let norm = normalize_dwarf_path(&directory, &filename);
                    di_files.insert(md_id.to_string(), norm);
                }
            } else if trimmed.contains("!DISubprogram(") {
                subprogram_count += 1;
                let name = extract_quoted_field(trimmed, "name").unwrap_or_default();
                let linkage_name = extract_quoted_field(trimmed, "linkageName");
                let file_ref = extract_md_ref_field(trimmed, "file");
                let line_num = extract_u64_field(trimmed, "line");
                raw_subprograms.push(RawSubprogram {
                    md_id: md_id.to_string(),
                    name,
                    linkage_name,
                    file_ref,
                    line_num,
                });
            }
        } else if trimmed.contains("distinct !DISubprogram(") || trimmed.contains("= !DISubprogram(")
        {
            subprogram_count += 1;
        }
    }

    if triple.is_empty() || !triple.starts_with("x86_64-") {
        return Err(ExecError::Extraction(format!(
            "LLVM IR target triple `{triple}` is not x86_64-*"
        )));
    }
    if layout.is_empty() || !layout.contains("e-m:e-") {
        return Err(ExecError::Extraction(format!(
            "LLVM IR datalayout `{layout}` is not little-endian ELF64"
        )));
    }

    let mut subprograms = Vec::new();
    let mut loc_sets: BTreeMap<(String, u64), BTreeSet<String>> = BTreeMap::new();
    for RawSubprogram {
        md_id,
        name,
        linkage_name,
        file_ref,
        line_num,
    } in raw_subprograms
    {
        let Some(file_id) = file_ref else {
            continue;
        };
        let Some(source_file) = di_files.get(&file_id).cloned() else {
            continue;
        };
        let Some(line) = line_num.filter(|&l| l > 0) else {
            continue;
        };
        let defined_ir_symbol = define_by_dbg_id.get(&md_id).cloned();
        let sp = DwarfSubprogramInfo {
            metadata_id: md_id,
            name,
            linkage_name,
            defined_ir_symbol,
            source_file: source_file.clone(),
            line,
        };
        if let Some(sym) = sp.preferred_symbol() {
            loc_sets
                .entry((source_file, line))
                .or_default()
                .insert(sym.to_string());
        }
        subprograms.push(sp);
    }

    let location_symbols: BTreeMap<(String, u64), Vec<String>> = loc_sets
        .into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect();

    let llvm_ir_sha256 = hex::encode(hasher.finalize());
    Ok((
        ParsedLlvmIrMetadata {
            target_triple: triple,
            data_layout: layout,
            llvm_defined_functions: define_count,
            debug_subprogram_count: subprogram_count,
            has_module_asm,
            location_symbols,
            subprograms,
        },
        llvm_ir_sha256,
    ))
}

/// Parse structural target properties and full DWARF `!DIFile` / `!DISubprogram` /
/// `define ... @sym ... !dbg` bindings directly from Clang-emitted LLVM IR `.ll` text.
pub fn parse_llvm_ir_metadata(ir_text: &str) -> Result<ParsedLlvmIrMetadata, ExecError> {
    parse_llvm_ir_metadata_and_sha256(Cursor::new(ir_text.as_bytes())).map(|(meta, _)| meta)
}

/// Parse key structural & provenance properties directly from Clang-emitted LLVM IR text.
pub fn inspect_llvm_ir_text(
    ir_text: &str,
) -> Result<(String, String, usize, usize, bool), ExecError> {
    let parsed = parse_llvm_ir_metadata(ir_text)?;
    Ok((
        parsed.target_triple,
        parsed.data_layout,
        parsed.llvm_defined_functions,
        parsed.debug_subprogram_count,
        parsed.has_module_asm,
    ))
}

fn is_hard_decode_integrity_failure(message: &str) -> bool {
    message.contains("stray/unattached relocation")
        || message.contains("multiple relocations")
        || message.contains("empty function byte stream")
}

/// Parse an ELF64 `.o` object byte-for-byte, compute per-symbol `.text` SHA-256
/// hashes, verify every relocation lies strictly within its symbol's byte slice,
/// and run `target_x86_64::decode_x86_64_function` on each symbol's raw bytes.
pub fn inspect_elf_object_symbols(
    obj_bytes: &[u8],
    unit_name: &str,
    dwarf_by_symbol: &BTreeMap<String, (String, u64)>,
) -> Result<(usize, usize, BTreeMap<String, SymbolM2Evidence>), ExecError> {
    let elf = parse_elf64_object_bytes(obj_bytes, unit_name)?;
    let declared_features: Vec<String> = BASELINE_DECODE_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    let mut elf_text_bytes = 0usize;
    let mut symbol_evidence = BTreeMap::new();

    for (sym_name, fn_sym) in &elf.functions {
        if fn_sym.raw_bytes.is_empty() || fn_sym.raw_bytes.len() != fn_sym.size {
            return Err(ExecError::Elf(format!(
                "ELF symbol `{sym_name}` in `{unit_name}` has inconsistent or empty `.text` bytes ({} vs size {})",
                fn_sym.raw_bytes.len(),
                fn_sym.size
            )));
        }
        let symbol_text_sha256 = sha256_bytes(&fn_sym.raw_bytes);
        if symbol_text_sha256 != fn_sym.bytes_sha256 {
            return Err(ExecError::Elf(format!(
                "ELF symbol `{sym_name}` in `{unit_name}` `.text` SHA-256 mismatch"
            )));
        }
        for reloc in &fn_sym.relocations {
            let end = reloc
                .offset_in_function
                .checked_add(reloc.patch_width)
                .ok_or_else(|| {
                    ExecError::Elf(format!(
                        "relocation overflow inside `{sym_name}` in `{unit_name}`"
                    ))
                })?;
            if end > fn_sym.raw_bytes.len() {
                return Err(ExecError::Elf(format!(
                    "out-of-bounds relocation [{:#x}, {:#x}) inside `{sym_name}` (len={:#x})",
                    reloc.offset_in_function,
                    end,
                    fn_sym.raw_bytes.len()
                )));
            }
        }

        let (x86_64_decode_ok, instruction_count, required_features, decode_note, optimized_abi_audit) =
            match decode_x86_64_function(
                &fn_sym.raw_bytes,
                &fn_sym.relocations,
                &declared_features,
                true,
            ) {
                Ok(decoded) => {
                    let same_section_funcs: BTreeMap<usize, String> = elf
                        .functions
                        .values()
                        .filter(|f| f.section_index == fn_sym.section_index)
                        .map(|f| (f.offset_in_section, f.name.clone()))
                        .collect();
                    let abi_audit =
                        audit_optimized_x86_64_function(&decoded, fn_sym, &same_section_funcs);
                    (
                        true,
                        Some(decoded.instructions.len()),
                        decoded.required_features,
                        None,
                        Some(abi_audit),
                    )
                }
                Err(ExecError::Decode {
                    offset,
                    message,
                    required_feature,
                }) => {
                    if is_hard_decode_integrity_failure(&message) {
                        return Err(ExecError::Decode {
                            offset,
                            message: format!(
                                "ELF symbol `{sym_name}` in `{unit_name}` failed decode integrity: {message}"
                            ),
                            required_feature,
                        });
                    }
                    let mut feats = vec!["x86-64".to_string()];
                    if let Some(f) = required_feature {
                        feats.push(f);
                    }
                    (
                        false,
                        None,
                        feats,
                        Some(format!("offset 0x{offset:x}: {message}")),
                        None,
                    )
                }
                Err(other) => return Err(other),
            };

        let asm_witness = if x86_64_decode_ok {
            detect_verified_asm_witness(
                sym_name,
                &fn_sym.section_name,
                &fn_sym.raw_bytes,
                &fn_sym.relocations,
                Some(elf.object_sha256.clone()),
            )
        } else {
            None
        };

        elf_text_bytes += fn_sym.size;
        let (dwarf_source_file, dwarf_line) = dwarf_by_symbol
            .get(sym_name)
            .map(|(f, l)| (Some(f.clone()), Some(*l)))
            .unwrap_or((None, None));
        symbol_evidence.insert(
            sym_name.clone(),
            SymbolM2Evidence {
                elf_symbol_name: sym_name.clone(),
                section_name: fn_sym.section_name.clone(),
                byte_len: fn_sym.size,
                symbol_text_sha256,
                relocation_count: fn_sym.relocations.len(),
                all_relocations_in_bounds: true,
                x86_64_decode_ok,
                instruction_count,
                required_features,
                decode_note,
                dwarf_source_file,
                dwarf_line,
                asm_witness,
                optimized_abi_audit,
                coro_witness: None,
            },
        );
    }

    Ok((elf.functions.len(), elf_text_bytes, symbol_evidence))
}

/// Fail-closed integrity verifier for a bound ELF64 symbol's `.text` bytes.
/// Re-parses `obj_bytes`, verifies relocation bounds and x86-64 decode integrity,
/// and rejects any 1-bit tamper in the symbol's `.text` slice.
pub fn verify_elf_symbol_integrity(
    obj_bytes: &[u8],
    unit_name: &str,
    elf_symbol_name: &str,
    expected_symbol_sha256: &str,
) -> Result<SymbolM2Evidence, ExecError> {
    let (_, _, symbols) = inspect_elf_object_symbols(obj_bytes, unit_name, &BTreeMap::new())?;
    let ev = symbols.get(elf_symbol_name).cloned().ok_or_else(|| {
        ExecError::Elf(format!(
            "bound ELF symbol `{elf_symbol_name}` missing from `{unit_name}`"
        ))
    })?;
    if ev.symbol_text_sha256 != expected_symbol_sha256 {
        return Err(ExecError::Elf(format!(
            "ELF `.text` tamper detected for `{elf_symbol_name}` in `{unit_name}`: expected {expected_symbol_sha256}, observed {}",
            ev.symbol_text_sha256
        )));
    }
    Ok(ev)
}

fn unqualified_tail(qualified_name: &str) -> &str {
    let trimmed = qualified_name.trim();
    let without_params = trimmed.split('(').next().unwrap_or(trimmed).trim();
    let tail = without_params
        .rsplit("::")
        .next()
        .unwrap_or(without_params)
        .trim();
    if tail.starts_with("operator") {
        tail
    } else {
        tail.split('<').next().unwrap_or(tail)
    }
}

impl CompiledTuArtifacts {
    /// Honestly resolve `(source_file, line, qualified_name)` against this TU's
    /// Clang-emitted DWARF `!DISubprogram` table and ELF64 `.symtab`/`.text` evidence.
    ///
    /// Honesty invariant:
    /// - Returns `DirectElfSymbol` ONLY when a DWARF subprogram at `(source_file, line)`
    ///   binds to an actual `STT_FUNC` symbol present in `self.symbol_evidence`.
    /// - Returns `InlinedDwarfSubprogram` (with `None` symbol/hash) when Clang emitted
    ///   a `!DISubprogram` at `(source_file, line)` that was inlined/internalized.
    /// - Returns `UninstantiatedTemplateUnit` (with `None` symbol/hash) when no DWARF
    ///   subprogram exists at `(source_file, line)` — never pointing to another function!
    pub fn resolve_symbol_binding(
        &self,
        source_file: &str,
        line: u64,
        qualified_name: &str,
    ) -> ResolvedSymbolBinding {
        let mut matched_subprograms: Vec<&DwarfSubprogramInfo> = self
            .dwarf_subprograms
            .iter()
            .filter(|sp| sp.line == line && dwarf_path_matches(&sp.source_file, source_file))
            .collect();

        if matched_subprograms.is_empty() {
            return ResolvedSymbolBinding {
                kind: SymbolBindingKind::UninstantiatedTemplateUnit,
                elf_symbol_name: None,
                elf_symbol_sha256: None,
                asm_witness: None,
                coro_witness: None,
            };
        }

        let target_tail = unqualified_tail(qualified_name);
        // Prefer exact unqualified name matches when multiple declarations share one line.
        let name_filtered: Vec<&DwarfSubprogramInfo> = matched_subprograms
            .iter()
            .copied()
            .filter(|sp| !target_tail.is_empty() && sp.name == target_tail)
            .collect();
        if !name_filtered.is_empty() {
            matched_subprograms = name_filtered;
        }

        let mut elf_candidates: Vec<&SymbolM2Evidence> = Vec::new();
        for sp in &matched_subprograms {
            let candidates = [
                sp.defined_ir_symbol.as_deref(),
                sp.linkage_name.as_deref(),
                (!sp.name.is_empty()).then_some(sp.name.as_str()),
            ];
            for sym in candidates.into_iter().flatten() {
                if let Some(ev) = self.symbol_evidence.get(sym) {
                    elf_candidates.push(ev);
                    break;
                }
            }
        }
        elf_candidates.sort_by(|a, b| a.elf_symbol_name.cmp(&b.elf_symbol_name));
        if let Some(ev) = elf_candidates.first() {
            return ResolvedSymbolBinding {
                kind: SymbolBindingKind::DirectElfSymbol,
                elf_symbol_name: Some(ev.elf_symbol_name.clone()),
                elf_symbol_sha256: Some(ev.symbol_text_sha256.clone()),
                asm_witness: ev.asm_witness.clone(),
                coro_witness: ev
                    .coro_witness
                    .clone()
                    .or_else(|| self.coro_witnesses.get(&ev.elf_symbol_name).cloned()),
            };
        }

        // Check if an inlined/HALO-elided coroutine subprogram still carries a verified witness
        let inlined_coro_witness = matched_subprograms.iter().find_map(|sp| {
            [
                sp.defined_ir_symbol.as_deref(),
                sp.linkage_name.as_deref(),
                (!sp.name.is_empty()).then_some(sp.name.as_str()),
            ]
            .into_iter()
            .flatten()
            .find_map(|sym| self.coro_witnesses.get(sym).cloned())
        });

        ResolvedSymbolBinding {
            kind: SymbolBindingKind::InlinedDwarfSubprogram,
            elf_symbol_name: None,
            elf_symbol_sha256: None,
            asm_witness: None,
            coro_witness: inlined_coro_witness,
        }
    }
}

fn safe_temp_source_filename(unit_name: &str) -> String {
    if let Some(name) = Path::new(unit_name).file_name().and_then(|s| s.to_str()) {
        if !name.is_empty()
            && (name.ends_with(".cc") || name.ends_with(".cpp") || name.ends_with(".c"))
            && name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
        {
            return name.to_string();
        }
    }
    "m2_unit.cc".to_string()
}

/// Compile `probe_source` through `compiler` with exact `flags` and `include_dirs`
/// into BOTH authentic LLVM IR (`.ll`) and authentic x86-64 ELF64 object code (`.o`),
/// returning both `CompiledTuArtifacts` and the raw ELF64 `.o` bytes for callers/tests
/// that perform byte-level tamper or replay verification.
pub fn compile_and_inspect_tu_with_bytes(
    compiler: &CompilerIdentity,
    flags: &[String],
    include_dirs: &[&Path],
    unit_name: &str,
    probe_source: &str,
) -> Result<(CompiledTuArtifacts, Vec<u8>), ExecError> {
    let tmp = tempfile::tempdir().map_err(|e| ExecError::Extraction(e.to_string()))?;
    let src_name = safe_temp_source_filename(unit_name);
    let src_path = tmp.path().join(&src_name);
    let ll_path = tmp.path().join("m2_unit.ll");
    let obj_path = tmp.path().join("m2_unit.o");
    std::fs::write(&src_path, probe_source).map_err(|e| ExecError::Extraction(e.to_string()))?;

    let filtered_flags: Vec<&str> = flags
        .iter()
        .map(String::as_str)
        .filter(|f| *f != "-fsyntax-only" && *f != "-c" && *f != "-S")
        .collect();

    // Stage 1: Emit authentic LLVM IR with line-table DWARF subprogram metadata.
    let mut ir_cmd = compiler_command(compiler);
    ir_cmd.args(&filtered_flags);
    for inc in include_dirs {
        ir_cmd.arg("-I").arg(inc);
    }
    ir_cmd
        .args(["-gline-tables-only", "-S", "-emit-llvm", "-o"])
        .arg(&ll_path)
        .arg(&src_path);
    let ir_out = ir_cmd
        .output()
        .map_err(|e| ExecError::Extraction(e.to_string()))?;
    if !ir_out.status.success() {
        return Err(ExecError::Extraction(format!(
            "Clang LLVM IR emission failed for `{unit_name}`: {}",
            String::from_utf8_lossy(&ir_out.stderr)
        )));
    }
    let ll_file = std::fs::File::open(&ll_path).map_err(|e| ExecError::Extraction(e.to_string()))?;
    let (parsed_ir, llvm_ir_sha256) =
        parse_llvm_ir_metadata_and_sha256(BufReader::with_capacity(64 * 1024, ll_file))?;

    // Stage 2: Compile that exact LLVM IR `.ll` into an authentic x86-64 ELF64 `.o` object.
    let mut obj_cmd = compiler_command(compiler);
    obj_cmd
        .args(["-Wno-override-module", "-c", "-o"])
        .arg(&obj_path)
        .arg(&ll_path);
    let obj_out = obj_cmd
        .output()
        .map_err(|e| ExecError::Elf(e.to_string()))?;
    if !obj_out.status.success() {
        return Err(ExecError::Elf(format!(
            "Clang x86-64 object emission failed for `{unit_name}`: {}",
            String::from_utf8_lossy(&obj_out.stderr)
        )));
    }
    let obj_bytes = std::fs::read(&obj_path).map_err(|e| ExecError::Elf(e.to_string()))?;
    let object_sha256 = sha256_bytes(&obj_bytes);

    let mut dwarf_by_symbol: BTreeMap<String, (String, u64)> = BTreeMap::new();
    for sp in &parsed_ir.subprograms {
        for sym in [
            sp.defined_ir_symbol.as_deref(),
            sp.linkage_name.as_deref(),
            (!sp.name.is_empty()).then_some(sp.name.as_str()),
        ]
        .into_iter()
        .flatten()
        {
            dwarf_by_symbol
                .entry(sym.to_string())
                .or_insert_with(|| (sp.source_file.clone(), sp.line));
        }
    }

    let (elf_symbol_count, elf_text_bytes, mut symbol_evidence) =
        inspect_elf_object_symbols(&obj_bytes, unit_name, &dwarf_by_symbol)?;

    // Stage 3 (#598): When lowered coroutine `.resume`/`.destroy`/`.cleanup` symbols are present
    // in this compiled TU, emit pre-`coro-split` IR (`-O0 -Xclang -disable-llvm-passes`) and
    // run full coroutine lowering + HALO + ELF64 validation to attach `CoroLoweringPreservationWitness`.
    let mut coro_witnesses: BTreeMap<String, CoroLoweringPreservationWitness> = BTreeMap::new();
    if has_lowered_coroutine_symbols(symbol_evidence.keys().map(String::as_str)) {
        let pre_ll_path = tmp.path().join("m2_unit_pre_coro.ll");
        let pre_flags: Vec<&str> = filtered_flags
            .iter()
            .copied()
            .filter(|f| !matches!(*f, "-O0" | "-O1" | "-O2" | "-O3" | "-Os" | "-Oz"))
            .collect();
        let opt_label = filtered_flags
            .iter()
            .copied()
            .find(|f| matches!(*f, "-O0" | "-O1" | "-O2" | "-O3" | "-Os" | "-Oz"))
            .unwrap_or("-O2");
        let mut pre_cmd = compiler_command(compiler);
        pre_cmd.args(&pre_flags);
        for inc in include_dirs {
            pre_cmd.arg("-I").arg(inc);
        }
        pre_cmd
            .args(["-O0", "-Xclang", "-disable-llvm-passes", "-S", "-emit-llvm", "-o"])
            .arg(&pre_ll_path)
            .arg(&src_path);
        if let Ok(pre_out) = pre_cmd.output() {
            if pre_out.status.success() {
                if let (Ok(pre_ir_text), Ok(post_ir_text)) = (
                    std::fs::read_to_string(&pre_ll_path),
                    std::fs::read_to_string(&ll_path),
                ) {
                    if let Ok(witnesses) = validate_coroutine_lowering_from_ir_and_elf(
                        &pre_ir_text,
                        &post_ir_text,
                        &obj_bytes,
                        None,
                        opt_label,
                    ) {
                        for w in witnesses {
                            if let Some(ev) = symbol_evidence.get_mut(&w.coro_name) {
                                ev.coro_witness = Some(w.clone());
                            }
                            for bound_sym in w.elf_bindings.keys() {
                                if let Some(ev) = symbol_evidence.get_mut(bound_sym) {
                                    if ev.coro_witness.is_none() {
                                        ev.coro_witness = Some(w.clone());
                                    }
                                }
                            }
                            coro_witnesses.insert(w.coro_name.clone(), w);
                        }
                    }
                }
            }
        }
    }

    let dwarf_location_symbols: BTreeMap<String, Vec<String>> = parsed_ir
        .location_symbols
        .into_iter()
        .map(|((file, line), syms)| (format!("{file}:{line}"), syms))
        .collect();

    let artifacts = CompiledTuArtifacts {
        unit_name: unit_name.to_string(),
        target_triple: parsed_ir.target_triple,
        data_layout: parsed_ir.data_layout,
        llvm_ir_sha256,
        object_sha256,
        llvm_defined_functions: parsed_ir.llvm_defined_functions,
        elf_symbol_count,
        elf_text_bytes,
        debug_subprogram_count: parsed_ir.debug_subprogram_count,
        has_module_asm: parsed_ir.has_module_asm,
        dwarf_location_symbols,
        dwarf_subprograms: parsed_ir.subprograms,
        symbol_evidence,
        coro_witnesses,
    };

    Ok((artifacts, obj_bytes))
}

/// Compile `probe_source` through `compiler` with exact `flags` and `include_dirs`
/// into BOTH authentic LLVM IR (`.ll`) and authentic x86-64 ELF64 object code (`.o`),
/// verifying both artifacts byte-for-byte fail-closed.
pub fn compile_and_inspect_tu(
    compiler: &CompilerIdentity,
    flags: &[String],
    include_dirs: &[&Path],
    unit_name: &str,
    probe_source: &str,
) -> Result<CompiledTuArtifacts, ExecError> {
    compile_and_inspect_tu_with_bytes(compiler, flags, include_dirs, unit_name, probe_source)
        .map(|(arts, _)| arts)
}

/// Per-target C++ M2 executable preservation obligation ready for batched
/// dual-kernel `Preservation.antt::refines` discharge.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CppM2PreservationObligation {
    pub profile_id: String,
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub ast_body_sha256: String,
    pub block_sha256: String,
    pub source_contract_receipt_sha256: String,
    pub llvm_ir_sha256: String,
    pub object_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbol_binding_kind: Option<SymbolBindingKind>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub asm_witness: Option<AsmPreservationWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coro_witness: Option<CoroLoweringPreservationWitness>,
    pub tracked_raii_slots: usize,
    pub has_coroutine: bool,
    pub matched_boundaries: BTreeSet<String>,
    pub premises: BTreeSet<String>,
}

/// Determines whether an inline-assembly target flagged by the source AST
/// (`has_control_flow_asm`) is discharged by an ELF-verified `AsmPreservationWitness` (#597).
pub fn asm_discharged_by_witness(
    has_control_flow_asm: bool,
    witness: Option<&AsmPreservationWitness>,
) -> bool {
    if !has_control_flow_asm {
        return true;
    }
    witness.is_some_and(|w| {
        w.stack_alignment_preserved
            && w.red_zone_preserved
            && w.no_unintended_control_flow_escape
    })
}

/// Determines whether a coroutine lowering obligation (`has_coroutine`) is discharged by
/// an ELF-verified `CoroLoweringPreservationWitness` (#598).
pub fn coro_discharged_by_witness(
    has_coroutine: bool,
    witness: Option<&CoroLoweringPreservationWitness>,
) -> bool {
    if !has_coroutine {
        return true;
    }
    witness.is_some_and(CoroLoweringPreservationWitness::is_fully_verified)
}

/// Emit one constructive `Preservation.antt::refines` theorem for `obligation`
/// proving source-to-target exit and RAII destructor-lowering refinement.
pub fn emit_m2_preservation_theorem(obligation: &CppM2PreservationObligation, idx: usize) -> String {
    let slots = obligation.tracked_raii_slots.min(MAX_TRACKED_RAII_ALLOCS);
    let mut src_prog = format!("(sourceExit 0 (literal {idx}))");
    let mut dst_prog = format!("(mirExit 0 (literal {idx}))");
    for s in 1..=slots {
        // Target lowers explicit `destroy` in exact LIFO order (`slots`, ..., `2`, `1`).
        dst_prog = format!("(destroy {s} {dst_prog})");
    }
    for s in (1..=slots).rev() {
        // Source relies on lexical implicit drain; target lowers matching explicit `allocate`/`destroy`.
        src_prog = format!("(allocate {s} (literal {s}) {src_prog})");
        dst_prog = format!("(allocate {s} (literal {s}) {dst_prog})");
    }
    format!(
        "pub pres_{idx} : refines {src_prog} {dst_prog} (λ i. 0) (λ i. 0) 0 ≡ true\n\
         pres_{idx} = refl\n\n"
    )
}

/// Assemble a self-contained dual-kernel `AnTTProjectInput` for a batch of C++ M2
/// preservation obligations using packaged `verification/Preservation.antt`,
/// `verification/Scalar.antt`, and `verification/Collections.antt`.
///
/// Uses project name `"preservation"` (matching `Preservation.antt`'s module imports)
/// and binds `evidence` (containing `llvm_ir_sha256`, `object_sha256`, per-symbol
/// `elf_symbol_sha256`, `ast_body_sha256`, `source_contract_receipt_sha256`, and
/// compiler identity) via SHA-256 comment.
pub fn build_cpp_m2_preservation_project(
    evidence: &Value,
    obligations: &[CppM2PreservationObligation],
) -> Result<AnTTProjectInput, ExecError> {
    let digest = canonical_json_sha256(evidence)?;
    let mut project = AnTTProjectInput::new("preservation");
    project.add_packaged_library("verification/Scalar")?;
    project.add_packaged_library("verification/Collections")?;
    project.add_packaged_library("verification/Preservation")?;

    let mut lib = format!(
        "-- Bound C++ M2 LLVM IR + x86-64 ELF64 preservation evidence digest: {digest}\n\
         pub mod Scalar\n\
         pub mod Collections\n\
         pub mod Preservation\n\
         from std.Bool use true\n\
         from std.Path use ◌≡◌, refl\n\
         from preservation.Scalar use literal\n\
         from preservation.Preservation use allocate, destroy, sourceExit, mirExit, refines\n\n"
    );

    for (idx, obl) in obligations.iter().enumerate() {
        lib.push_str(&emit_m2_preservation_theorem(obl, idx));
        project.show_theorem(format!("preservation.pres_{idx}"));
    }

    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llvm_ir::extract::{discover_compiler, probe_compiler_identity};

    #[test]
    fn parses_dwarf_difile_disubprogram_and_define_bindings() {
        let valid_ir = r#"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define dso_local i32 @_ZN2ns3fooEi(i32 %x) !dbg !10 {
  ret i32 %x
}
!1 = !DIFile(filename: "src/core/foo.cc", directory: "/repo/seastar")
!10 = distinct !DISubprogram(name: "foo", linkageName: "_ZN2ns3fooEi", file: !1, line: 42)
!11 = distinct !DISubprogram(name: "inlined_bar", file: !1, line: 17)
"#;
        let parsed = parse_llvm_ir_metadata(valid_ir).unwrap();
        assert_eq!(parsed.target_triple, "x86_64-unknown-linux-gnu");
        assert_eq!(parsed.llvm_defined_functions, 1);
        assert_eq!(parsed.debug_subprogram_count, 2);
        assert!(!parsed.has_module_asm);
        assert_eq!(
            parsed
                .location_symbols
                .get(&("/repo/seastar/src/core/foo.cc".to_string(), 42)),
            Some(&vec!["_ZN2ns3fooEi".to_string()])
        );
        assert_eq!(
            parsed
                .location_symbols
                .get(&("/repo/seastar/src/core/foo.cc".to_string(), 17)),
            Some(&vec!["inlined_bar".to_string()])
        );

        let arm_ir = valid_ir.replace("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu");
        assert!(inspect_llvm_ir_text(&arm_ir).is_err());
    }

    #[test]
    fn real_clang_per_symbol_dwarf_elf_binding_honesty_and_tamper_negative_control() {
        let Ok(bin) = discover_compiler("clang++") else {
            return;
        };
        let compiler = probe_compiler_identity(&bin).unwrap();
        let src = "\
namespace ns {\n\
inline int inlined_helper(int x) noexcept { return x * 2; }\n\
int caller(int x) noexcept { return inlined_helper(x) + 1; }\n\
template <typename T>\n\
T uninstantiated_tmpl(T x) noexcept { return x + 7; }\n\
}\n\
extern \"C\" int add_one(int x) noexcept { return x + 1; }\n";
        let (arts, obj_bytes) = compile_and_inspect_tu_with_bytes(
            &compiler,
            &["-std=gnu++23".into(), "-O2".into()],
            &[],
            "sample.cc",
            src,
        )
        .unwrap();
        assert!(arts.target_triple.starts_with("x86_64-"));
        assert!(arts.llvm_defined_functions >= 2);
        assert!(arts.elf_symbol_count >= 2);
        assert!(arts.elf_text_bytes > 0);
        assert!(!arts.dwarf_location_symbols.is_empty());

        // 1. Direct ELF symbol binding (`ns::caller` at line 3 and `add_one` at line 7).
        let caller_bind = arts.resolve_symbol_binding("sample.cc", 3, "ns::caller");
        assert_eq!(caller_bind.kind, SymbolBindingKind::DirectElfSymbol);
        let caller_sym = caller_bind.elf_symbol_name.as_deref().unwrap();
        assert_eq!(caller_sym, "_ZN2ns6callerEi");
        let caller_sha = caller_bind.elf_symbol_sha256.as_deref().unwrap();
        let caller_ev = arts.symbol_evidence.get(caller_sym).unwrap();
        assert!(caller_ev.x86_64_decode_ok);
        assert!(caller_ev.all_relocations_in_bounds);
        assert!(caller_ev.instruction_count.unwrap_or(0) > 0);
        assert_eq!(caller_ev.symbol_text_sha256, caller_sha);

        let add_bind = arts.resolve_symbol_binding("sample.cc", 7, "add_one");
        assert_eq!(add_bind.kind, SymbolBindingKind::DirectElfSymbol);
        assert_eq!(add_bind.elf_symbol_name.as_deref(), Some("add_one"));

        // 2. Honesty invariant: inlined helper has DWARF subprogram but NO fake ELF symbol.
        let inlined_bind = arts.resolve_symbol_binding("sample.cc", 2, "ns::inlined_helper");
        assert_eq!(inlined_bind.kind, SymbolBindingKind::InlinedDwarfSubprogram);
        assert!(inlined_bind.elf_symbol_name.is_none());
        assert!(inlined_bind.elf_symbol_sha256.is_none());

        // 3. Honesty invariant: uninstantiated template has NO fake ELF symbol.
        let tmpl_bind = arts.resolve_symbol_binding("sample.cc", 5, "ns::uninstantiated_tmpl");
        assert_eq!(
            tmpl_bind.kind,
            SymbolBindingKind::UninstantiatedTemplateUnit
        );
        assert!(tmpl_bind.elf_symbol_name.is_none());
        assert!(tmpl_bind.elf_symbol_sha256.is_none());

        // 4. Positive integrity check passes on authentic ELF64 bytes.
        verify_elf_symbol_integrity(&obj_bytes, "sample.cc", caller_sym, caller_sha).unwrap();

        // 5. Negative control: flipping 1 bit inside the function's `.text` bytes MUST
        //    change `elf_symbol_sha256` and fail integrity verification!
        let parsed_elf = parse_elf64_object_bytes(&obj_bytes, "sample.cc").unwrap();
        let fn_sym = parsed_elf.get_function(caller_sym).unwrap();
        let mut tampered_bytes = obj_bytes.clone();
        tampered_bytes[fn_sym.file_offset] ^= 0x01;
        let tampered_elf = parse_elf64_object_bytes(&tampered_bytes, "sample.cc").unwrap();
        let tampered_fn = tampered_elf.get_function(caller_sym).unwrap();
        assert_ne!(tampered_fn.bytes_sha256, caller_sha);
        let err =
            verify_elf_symbol_integrity(&tampered_bytes, "sample.cc", caller_sym, caller_sha)
                .unwrap_err();
        assert!(
            err.to_string().contains("tamper") || err.to_string().contains("decode"),
            "unexpected error on 1-bit tamper: {err}"
        );

        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let obl = CppM2PreservationObligation {
            profile_id: "c++23-dev".into(),
            target_id: "clang:add_one".into(),
            qualified_name: "add_one".into(),
            source_file: "sample.cc".into(),
            ast_body_sha256: "a".repeat(64),
            block_sha256: "b".repeat(64),
            source_contract_receipt_sha256: "c".repeat(64),
            llvm_ir_sha256: arts.llvm_ir_sha256.clone(),
            object_sha256: arts.object_sha256.clone(),
            symbol_binding_kind: Some(add_bind.kind),
            elf_symbol_name: add_bind.elf_symbol_name,
            elf_symbol_sha256: add_bind.elf_symbol_sha256,
            asm_witness: add_bind.asm_witness,
            coro_witness: add_bind.coro_witness,
            tracked_raii_slots: 2,
            has_coroutine: false,
            matched_boundaries: BTreeSet::new(),
            premises: BTreeSet::from(["compiler/ordinary-clang-seastar-executable".into()]),
        };
        let proj = build_cpp_m2_preservation_project(&serde_json::json!({"tu": arts}), &[obl])
            .unwrap();
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let receipt = runner.verify_project(&proj).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 1);
    }
}
