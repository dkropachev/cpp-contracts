pub fn add(x: u8) -> u8 {
    x + 1
}

pub fn checked(x: u8) -> u8 {
    x.checked_add(1).unwrap()
}

pub fn saturate(x: u128) -> u128 {
    x.saturating_add(1)
}

pub fn wrap(x: i8) -> i8 {
    x.wrapping_sub(1)
}

pub fn widen(x: i8) -> i128 {
    x as i128
}

#[allow(
    clippy::manual_checked_ops,
    reason = "exercise the MIR zero-divisor assertion"
)]
pub fn divide(x: u16, d: u16) -> u16 {
    if d == 0 {
        0
    } else {
        x / d
    }
}

pub fn lookup(index: usize) -> u8 {
    if index >= 2 {
        return 0;
    }
    [10, 20][index]
}

pub fn decode(index: usize, len: usize, complete: bool) -> Result<u8, u8> {
    let mut prefix = Vec::<u8>::new();
    if prefix.try_reserve_exact(len).is_err() {
        return Err(1);
    }
    if len == 0 {
        return Err(3);
    }
    prefix.push(7);
    let _suffix = Vec::<u8>::new();
    if !complete {
        return Err(2);
    }
    assert!(index < 2);
    Ok([10, 20][index])
}

pub fn boxed(x: u8) -> u8 {
    let _byte = Box::new(x);
    x
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extrema() {
        assert_eq!(add(254), u8::MAX);
        assert_eq!(checked(254), u8::MAX);
        assert!(std::panic::catch_unwind(|| checked(u8::MAX)).is_err());
        assert_eq!(saturate(u128::MAX), u128::MAX);
        assert_eq!(saturate(u128::MIN), 1);
        assert_eq!(wrap(i8::MIN), i8::MAX);
        assert_eq!(widen(i8::MIN), -128);
        assert_eq!(widen(i8::MAX), 127);
        assert_eq!(divide(u16::MAX, 0), 0);
        assert_eq!(divide(u16::MAX, 2), 32767);
        assert_eq!(lookup(1), 20);
        assert_eq!(lookup(2), 0);
        assert_eq!(lookup(usize::MAX), 0);
    }

    #[test]
    fn partially_initialized() {
        assert_eq!(decode(0, usize::MAX, true), Err(1));
        assert_eq!(decode(0, 0, true), Err(3));
        assert_eq!(decode(0, 1, false), Err(2));
        assert_eq!(decode(1, 2, true), Ok(20));
        assert!(std::panic::catch_unwind(|| decode(2, 2, true)).is_err());
        assert_eq!(boxed(7), 7);
    }
}
