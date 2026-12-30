//! Clang encodes an out-of-line diagnostic as MOVABS with a writable
//! descriptor followed by a direct call to the named runtime function.
use super::{bad, Result};
use crate::rust_m2::linkage::Elf64Envelope;
use crate::target_x86_64::elf_obj::{ElfObjectArtifact, ElfRelocation, PT_LOAD};

pub(super) fn relocations(
    obj: &ElfObjectArtifact,
    location: &ElfRelocation,
    runtime: &ElfRelocation,
    data: usize,
    call: usize,
    handler: &str,
) -> Result<()> {
    if location.r_type != 1
        || location.patch_width != 8
        || location.offset_in_function != data
        || location.is_undefined
        || location.symbol_name != ".data"
        || location.symbol_type != "SECTION"
        || location.addend < 0
        || !obj.sections.iter().any(|s| {
            s.name == ".data"
                && s.is_writable()
                && !s.is_executable()
                && (location.addend as usize) < s.sh_size
        })
    {
        return Err(bad());
    }
    runtime_call(runtime, call, handler)
}

pub(super) fn runtime_call(runtime: &ElfRelocation, call: usize, handler: &str) -> Result<()> {
    if runtime.r_type != 4
        || runtime.offset_in_function != call
        || runtime.patch_width != 4
        || runtime.symbol_name != handler
        || !runtime.is_undefined
        || runtime.addend != -4
    {
        return Err(bad());
    }
    Ok(())
}

pub(super) fn descriptor(elf: &Elf64Envelope, linked: &[u8], data: usize) -> Result<u64> {
    let descriptor = u64::from_le_bytes(
        linked
            .get(data..data + 8)
            .ok_or_else(bad)?
            .try_into()
            .unwrap(),
    );
    let mut mappings = elf.segments.iter().filter(|s| {
        s.p_type == PT_LOAD
            && descriptor
                .checked_sub(s.virtual_address)
                .is_some_and(|d| d < s.memory_size)
    });
    let s = mappings.next().ok_or_else(bad)?;
    if mappings.next().is_some() || s.flags != 6 || descriptor - s.virtual_address >= s.file_size {
        return Err(bad());
    }
    Ok(descriptor)
}
