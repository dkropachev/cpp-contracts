//! Native Rust `xtask` automation binary for CI, toolchain verification,
//! proof-resource preflight, and downstream CI telemetry (zero Python).

fn main() {
    let code = xtask::run_cli(std::env::args_os());
    std::process::exit(code.as_i32());
}
