// Event codes are split = 0, release = 1, wait = 2.
#[no_mangle]
pub extern "C" fn initial() -> u32 {
    0
}

#[no_mangle]
pub extern "C" fn advance(state: u32, event: u32) -> u32 {
    match (state, event) {
        (0, 0) => 1,
        (1, 1) => 2,
        (0 | 2, 1) => 3,
        (1 | 2, 2) => state,
        _ => u32::MAX,
    }
}
