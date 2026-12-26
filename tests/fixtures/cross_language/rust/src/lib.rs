use cpp_contracts_macros::contract;

#[contract(
    requires(true),
    ensures(result <= a && result <= b && (result == a || result == b))
)]
pub fn min_u32(a: u32, b: u32) -> u32 {
    if a <= b {
        a
    } else {
        b
    }
}

#[contract(
    requires(true),
    ensures(result == a.wrapping_add(b))
)]
pub fn wrap_add_u32(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

#[contract(
    requires(true),
    ensures(result <= a && result <= b && (result == a || result == b))
)]
pub fn bad_min_u32(a: u32, b: u32) -> u32 {
    if a >= b {
        a
    } else {
        b
    }
}

#[contract(
    requires(true),
    ensures(result == a.wrapping_add(b))
)]
pub fn bad_wrap_add_u32(a: u32, b: u32) -> u32 {
    a.wrapping_add(b).wrapping_add(1)
}

#[contract(
    requires(true),
    ensures(result == a.wrapping_add(b))
)]
pub fn checked_add_u32(a: u32, b: u32) -> u32 {
    a + b
}
