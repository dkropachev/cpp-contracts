use std::mem::MaybeUninit;

pub fn receive(buf: &mut [MaybeUninit<u8>]) -> isize {
    let len = buf.len();
    // SAFETY: The unique slice provides the exact extent for the whole call.
    unsafe { mock_fill::fill(buf.as_mut_ptr(), len) }
}

pub fn forward(buf: &mut [MaybeUninit<u8>]) -> isize {
    receive(buf)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty() {
        assert_eq!(forward(&mut []), 0);
    }

    #[test]
    fn exposes_only_the_reported_prefix() {
        let mut buffer = Vec::<u8>::with_capacity(4);
        let status = receive(buffer.spare_capacity_mut());
        assert_eq!(status, 1);
        // SAFETY: The provider initializes exactly the reported prefix.
        unsafe { buffer.set_len(status as usize) };
        assert_eq!(buffer, [42]);
    }

    #[test]
    fn failed_write_keeps_the_original_length_and_owner() {
        let mut buffer = vec![7u8; 3];
        buffer.truncate(1);
        assert_eq!(forward(&mut buffer.spare_capacity_mut()[..2]), -1);
        assert_eq!(buffer, [7]);
        buffer.push(9);
        assert_eq!(buffer, [7, 9]);
    }
}
