use std::mem::MaybeUninit;

/// Return the length of the initialized prefix, or -1 after a partial write.
///
/// # Safety
/// The caller lends a live, exclusive, writable buffer of `len` bytes until
/// return. Even for an empty buffer the pointer is non-null and aligned.
#[inline(never)]
pub unsafe extern "C" fn fill(ptr: *mut MaybeUninit<u8>, len: usize) -> isize {
    if len == 0 {
        return 0;
    }
    // SAFETY: The contract supplies the first byte for any nonempty buffer.
    unsafe { ptr.write(MaybeUninit::new(42)) };
    if len == 2 { -1 } else { 1 }
}
