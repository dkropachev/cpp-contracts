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
    ensures(result == a.wrapping_add(b))
)]
pub fn checked_add_u32(a: u32, b: u32) -> u32 {
    a + b
}

#[contract(
    requires(true),
    ensures(result == a)
)]
pub unsafe fn unsafe_id(a: u32) -> u32 {
    a
}

#[contract(
    requires(true),
    ensures(result == a)
)]
pub fn unsafe_block_id(a: u32) -> u32 {
    unsafe { a }
}

fn helper(x: u32) -> u32 {
    x.wrapping_add(1)
}

#[contract(
    requires(true),
    ensures(result == x.wrapping_add(1))
)]
pub fn calls_helper(x: u32) -> u32 {
    helper(x)
}

#[contract(
    requires(true),
    ensures(result == 0)
)]
pub fn countdown_loop(mut n: u32) -> u32 {
    while n > 0 {
        n = n.wrapping_sub(1);
    }
    n
}

pub mod alpha {
    use cpp_contracts_macros::contract;

    #[contract(requires(true), ensures(result == a))]
    pub fn pick(a: u32, _b: u32) -> u32 {
        a
    }
}

pub mod beta {
    use cpp_contracts_macros::contract;

    #[contract(requires(true), ensures(result == b))]
    pub fn pick(_a: u32, b: u32) -> u32 {
        b
    }
}

#[cfg(not(feature = "alt_impl"))]
#[contract(requires(true), ensures(result == a.wrapping_add(1)))]
pub fn feature_selected(a: u32) -> u32 {
    a.wrapping_add(1)
}

#[cfg(feature = "alt_impl")]
#[contract(requires(true), ensures(result == a.wrapping_add(2)))]
pub fn feature_selected(a: u32) -> u32 {
    a.wrapping_add(2)
}
