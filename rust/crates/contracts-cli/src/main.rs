fn main() {
    let code = contracts_cli::run_cli(std::env::args_os());
    std::process::exit(code.as_i32());
}
