//! Match each object body to the symbol and file-backed executable mapping
//! in the linked PIE. Loading, interposition and call routing remain open.
use super::{patterns, Result};
use crate::SeastarError;
use contracts_exec::rust_m2::{inspect_elf64_envelope, parse_linked_elf_tables};
use contracts_exec::target_x86_64::elf_obj::{ET_DYN, PF_X, PT_LOAD};
use serde_json::{json, Value};

const PF_R: u32 = 4;

pub(super) fn check(data: &[u8], digest: &str, release: bool) -> Result<Value> {
    let envelope = inspect_elf64_envelope(data)?;
    if envelope.sha256 != digest || envelope.file_type != ET_DYN {
        return Err(SeastarError::Pilot("alignment PIE changed".into()));
    }
    let tables = parse_linked_elf_tables(data)?;
    let mut locations = Vec::new();
    for shape in patterns(release) {
        let mismatch = || {
            SeastarError::Pilot(format!(
                "linked alignment body mismatch for {}",
                shape.symbol
            ))
        };
        let &(address, size) = tables.text_symbols.get(shape.symbol).ok_or_else(mismatch)?;
        let end = address.checked_add(size).ok_or_else(mismatch)?;
        let relative = address.checked_sub(tables.text_addr).ok_or_else(mismatch)?;
        if size != shape.code.len() as u64
            || relative + size > tables.text_size as u64
            || tables.text_relocs.range(address..end).next().is_some()
        {
            return Err(mismatch());
        }
        let offset = tables
            .text_offset
            .checked_add(relative as usize)
            .ok_or_else(mismatch)?;
        let mut mappings = envelope.segments.iter().filter(|s| {
            s.p_type == PT_LOAD
                && s.virtual_address < end
                && s.virtual_address.saturating_add(s.memory_size) > address
        });
        let segment = mappings.next().ok_or_else(mismatch)?;
        let delta = address
            .checked_sub(segment.virtual_address)
            .ok_or_else(mismatch)?;
        if mappings.next().is_some()
            || segment.flags != (PF_R | PF_X)
            || delta + size > segment.file_size.min(segment.memory_size)
            || segment.offset.checked_add(delta) != Some(offset as u64)
            || data.get(offset..).and_then(|s| s.get(..shape.code.len()))
                != Some(shape.code.as_slice())
        {
            return Err(mismatch());
        }
        locations.push(
            json!({"symbol":shape.symbol, "address":address, "file_offset":offset,
            "size":size, "segment":segment.index}),
        );
    }
    Ok(json!({"sha256":digest,"locations":locations}))
}
