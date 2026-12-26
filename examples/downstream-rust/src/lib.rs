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
    requires(x < 4294967295),
    ensures(result == x + 1)
)]
pub fn checked_inc_u32(x: u32) -> u32 {
    x.wrapping_add(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordinary_stable_unit_tests_work_without_proof_tools() {
        assert_eq!(min_u32(10, 4), 4);
        assert_eq!(wrap_add_u32(u32::MAX, 5), 4);
        assert_eq!(checked_inc_u32(41), 42);
    }
}
