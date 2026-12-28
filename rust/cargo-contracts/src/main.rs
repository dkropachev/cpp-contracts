//! Native Cargo subcommand (`cargo contracts ...`) invoking `contracts-cli`
//! directly in Rust with zero Python dependency.

fn main() {
    let code = contracts_cli::run_cargo_subcommand(std::env::args_os());
    std::process::exit(code.as_i32());
}
