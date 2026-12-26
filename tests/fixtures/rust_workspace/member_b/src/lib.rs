use cpp_contracts_macros::contract;

#[contract(requires(true), ensures(result == x.wrapping_mul(2)))]
pub fn double_u32(x: u32) -> u32 {
    x.wrapping_mul(2)
}
