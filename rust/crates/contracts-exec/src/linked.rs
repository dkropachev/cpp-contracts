//! Check a closed set of reviewed object functions against a file-backed
//! executable mapping in a PIE. The only permitted patches are direct calls
//! to another checked member. Loading and external entry remain premises.
use crate::rust_m2::{inspect_elf64_envelope, linkage::parse_linked_with_owners};
use crate::target_x86_64::elf_obj::{ElfObjectArtifact, ET_DYN, PF_X, PT_LOAD};
use crate::ExecError;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub use crate::deployment::{
    inspect_linked_elf64_binary, inspect_shared_library_elf64, parse_scoped_linked_evidence,
    verify_binary_deployment_certificate, verify_binary_deployment_certificate_fingerprint,
    verify_linked_binary_deployment, AuditedBinarySummary, AuditedDynamicLibrary,
    AuditedStaticArchive, BinaryDeploymentCertificate, BinaryDeploymentVerifyOptions,
    LinkedElf64BinaryInspection, LinkedTargetBinding, SharedLibraryInspection,
};

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Body {
    pub symbol: String,
    pub code: String,
    /// Offset of the rel32 operand (after E8) and its intended callee.
    pub calls: BTreeMap<usize, String>,
}

fn mismatch(name: &str) -> ExecError {
    ExecError::Linkage(format!("body or direct call mismatch for {name}"))
}

impl Body {
    pub fn leaf(symbol: &str, code: &[u8]) -> Self {
        Self {
            symbol: symbol.into(),
            code: hex::encode(code),
            calls: BTreeMap::new(),
        }
    }

    pub fn check_object(&self, object: &ElfObjectArtifact) -> Result<(), ExecError> {
        let symbol = object.get_function(&self.symbol)?;
        let mut pending = self.calls.clone();
        if hex::encode(&symbol.raw_bytes) != self.code || symbol.raw_bytes.is_empty() {
            return Err(mismatch(&self.symbol));
        }
        for r in &symbol.relocations {
            if r.r_type != 4
                || r.addend != -4
                || r.patch_width != 4
                || r.is_undefined
                || pending.remove(&r.offset_in_function).as_ref() != Some(&r.symbol_name)
            {
                return Err(mismatch(&self.symbol));
            }
        }
        if !pending.is_empty() {
            return Err(mismatch(&self.symbol));
        }
        Ok(())
    }

    fn relocated(
        &self,
        address: u64,
        symbols: &BTreeMap<String, (u64, u64)>,
        members: &BTreeSet<&str>,
    ) -> Result<Vec<u8>, ExecError> {
        let bad = || mismatch(&self.symbol);
        let mut bytes = hex::decode(&self.code).map_err(|_| bad())?;
        let mut last = 0;
        for (&offset, name) in &self.calls {
            if !members.contains(name.as_str())
                || offset <= last
                || bytes.get(offset - 1) != Some(&0xe8)
            {
                return Err(bad());
            }
            let target = symbols.get(name).ok_or_else(bad)?.0;
            let patch = bytes
                .get_mut(offset..)
                .and_then(|s| s.get_mut(..4))
                .ok_or_else(bad)?;
            if patch != [0; 4] {
                return Err(bad());
            }
            last = offset + 4;
            let displacement = i32::try_from(target as i128 - address as i128 - last as i128)
                .map_err(|_| bad())?;
            patch.copy_from_slice(&displacement.to_le_bytes());
        }
        Ok(bytes)
    }
}

pub fn check_pie(data: &[u8], digest: &str, bodies: &[Body]) -> Result<Value, ExecError> {
    check_image_type(data, digest, bodies, ET_DYN, &BTreeMap::new())
}

/// Production C++ targets may be linked as fixed-address executables.
/// Keep the stricter PIE requirement for callers that request it.
pub fn check_executable(data: &[u8], digest: &str, bodies: &[Body]) -> Result<Value, ExecError> {
    check_owned_executable(data, digest, bodies, &BTreeMap::new())
}

pub(crate) fn check_owned_executable(
    data: &[u8],
    digest: &str,
    bodies: &[Body],
    owners: &BTreeMap<&str, &str>,
) -> Result<Value, ExecError> {
    let file_type = inspect_elf64_envelope(data)?.file_type;
    if !matches!(file_type, ET_DYN | crate::target_x86_64::elf_obj::ET_EXEC) {
        return Err(ExecError::Linkage("expected executable or PIE".into()));
    }
    check_image_type(data, digest, bodies, file_type, owners)
}

/// Locate one complete, unambiguously mapped function. Callers must
/// separately validate the bytes for the behavior they claim.
pub(crate) fn mapped_function<'a>(
    data: &'a [u8],
    envelope: &crate::rust_m2::linkage::Elf64Envelope,
    tables: &crate::rust_m2::linkage::LinkedElfTables,
    symbol: &str,
) -> Result<(usize, usize, &'a [u8]), ExecError> {
    let &(address, size) = tables.text_symbols.get(symbol).ok_or_else(|| mismatch(symbol))?;
    let end = address.checked_add(size).ok_or_else(|| mismatch(symbol))?;
    if tables.text_relocs.range(address..end).next().is_some() {
        return Err(mismatch(symbol));
    }
    mapped_code(data, envelope, tables, symbol)
}

/// Return a file-backed RX extent. Callers must account for all relocations.
pub(crate) fn mapped_code<'a>(
    data: &'a [u8],
    envelope: &crate::rust_m2::linkage::Elf64Envelope,
    tables: &crate::rust_m2::linkage::LinkedElfTables,
    symbol: &str,
) -> Result<(usize, usize, &'a [u8]), ExecError> {
    let bad = || mismatch(symbol);
    let &(address, size) = tables.text_symbols.get(symbol).ok_or_else(bad)?;
    let end = address.checked_add(size).ok_or_else(bad)?;
    let relative = address.checked_sub(tables.text_addr).ok_or_else(bad)?;
    if size == 0
        || relative
            .checked_add(size)
            .is_none_or(|n| n > tables.text_size as u64)
    {
        return Err(bad());
    }
    let offset = tables
        .text_offset
        .checked_add(relative as usize)
        .ok_or_else(bad)?;
    let mut mappings = envelope.segments.iter().filter(|s| {
        s.p_type == PT_LOAD
            && s.virtual_address < end
            && s.virtual_address.saturating_add(s.memory_size) > address
    });
    let segment = mappings.next().ok_or_else(bad)?;
    let delta = address
        .checked_sub(segment.virtual_address)
        .ok_or_else(bad)?;
    if mappings.next().is_some()
        || segment.flags != (4 | PF_X)
        || delta
            .checked_add(size)
            .is_none_or(|n| n > segment.file_size.min(segment.memory_size))
        || segment.offset.checked_add(delta) != Some(offset as u64)
    {
        return Err(bad());
    }

    let bytes = data
        .get(offset..)
        .and_then(|s| s.get(..size as usize))
        .ok_or_else(bad)?;
    Ok((offset, segment.index, bytes))
}

fn check_image_type(
    data: &[u8],
    digest: &str,
    bodies: &[Body],
    file_type: u16,
    owners: &BTreeMap<&str, &str>,
) -> Result<Value, ExecError> {
    let envelope = inspect_elf64_envelope(data)?;
    let members: BTreeSet<_> = bodies.iter().map(|b| b.symbol.as_str()).collect();
    if bodies.is_empty()
        || members.len() != bodies.len()
        || envelope.sha256 != digest
        || envelope.file_type != file_type
    {
        return Err(ExecError::Linkage(
            "missing or duplicate functions or changed PIE".into(),
        ));
    }
    let tables = parse_linked_with_owners(data, owners)?;
    let mut locations = Vec::new();
    for body in bodies {
        let bad = || mismatch(&body.symbol);
        let &(address, size) = tables.text_symbols.get(&body.symbol).ok_or_else(bad)?;
        let code = body.relocated(address, &tables.text_symbols, &members)?;
        let (offset, segment, bytes) = mapped_function(data, &envelope, &tables, &body.symbol)?;
        if code != bytes {
            return Err(bad());
        }
        let mut location = json!({
            "symbol":body.symbol,"address":address,"file_offset":offset,"size":size,
            "segment":segment,"calls":body.calls,
        });
        if let Some(file) = owners.get(body.symbol.as_str()) {
            location["local_file"] = json!(file);
        }
        locations.push(location);
    }
    Ok(json!({"sha256":digest,"locations":locations}))
}

/// Compare whole LLVM functions and their required declarations in a
/// compiler-emitted module. The trusted spec has one header paragraph
/// followed by one or more definitions separated by blank lines.
pub fn check_ir(ir: &str, expected: &str) -> Result<(), ExecError> {
    let (layout, definitions) = expected
        .split_once("\n\n")
        .ok_or_else(|| ExecError::LlvmParse("missing expected layout".into()))?;
    for declaration in layout.lines() {
        if !ir.lines().any(|line| line == declaration) {
            return Err(ExecError::LlvmParse(format!(
                "LLVM layout drift: {declaration}"
            )));
        }
    }
    // Blank lines inside a definition separate basic blocks.
    for body in definitions.trim().split("\n}\n\n") {
        let body = body.strip_suffix("\n}").unwrap_or(body);
        let complete = format!("\n{body}\n}}\n");
        if ir.matches(&complete).count() != 1 {
            return Err(ExecError::LlvmParse(format!(
                "LLVM definition drift: {}",
                body.lines().next().unwrap_or("")
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn relative_calls_must_be_in_range_and_in_the_checked_set() {
        let mut b = Body::leaf("caller", &[0xe8, 0, 0, 0, 0, 0xc3]);
        b.calls.insert(1, "callee".into());
        let mut s = BTreeMap::from([("callee".into(), (100, 1))]);
        let group = BTreeSet::from(["caller", "callee"]);
        assert_eq!(
            b.relocated(100, &s, &group).unwrap(),
            [0xe8, 251, 255, 255, 255, 0xc3]
        );
        assert!(b.relocated(100, &s, &BTreeSet::new()).is_err());
        s.get_mut("callee").unwrap().0 = u64::MAX;
        assert!(b.relocated(100, &s, &group).is_err());
        b.calls.insert(usize::MAX, "caller".into());
        assert!(b.relocated(0, &s, &group).is_err());
    }
}
