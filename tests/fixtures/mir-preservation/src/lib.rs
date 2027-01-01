//! Function pointers require distinct codegen instances even with optimizations.

pub fn exchange<T: Copy>(cell: &mut T, value: T, keep: bool) -> T {
    let old = *cell;
    *cell = value;
    if keep {
        return old;
    }
    *cell = old;
    value
}

pub static BYTE: fn(&mut u8, u8, bool) -> u8 = exchange;
pub static WIDE: fn(&mut u16, u16, bool) -> u16 = exchange;

#[cfg(feature = "cleanup")]
pub fn guarded<T: Copy, D>(_owner: D, cell: &mut T, value: T, keep: bool) -> T {
    let old = *cell;
    *cell = value;
    if keep {
        return old;
    }
    *cell = old;
    value
}

#[cfg(feature = "cleanup")]
pub static GUARDED: fn(Box<u8>, &mut u8, u8, bool) -> u8 = guarded;
#[cfg(feature = "cleanup")]
pub static GUARDED_WIDE: fn(Box<u16>, &mut u16, u16, bool) -> u16 = guarded;

#[cfg(feature = "unmatched")]
#[allow(dead_code)]
fn unused<T>(value: T) -> T {
    value
}

#[cfg(feature = "unmatched")]
#[inline(always)]
fn helper(x: u8) -> u8 {
    x ^ 1
}

#[cfg(feature = "unmatched")]
pub fn call(x: u8) -> u8 {
    helper(x)
}

#[cfg(feature = "unmatched")]
pub static CALL: fn(u8) -> u8 = call;
