# Rust MIR and Contract Extraction (`cpp_contracts.rust_frontend` + `rust/driver`)

The Rust verification frontend extracts inline `#[contract(...)]` metadata and
typed MIR for the exact Cargo-selected function definition without requiring
Clang or any C++ tooling.

## Pinned Toolchain and Selected MIR Stage

- Pinned toolchain (`rust/driver/rust-toolchain.toml`): `nightly-2026-08-20`
  with components `rustc-dev`, `llvm-tools-preview`, and `rust-src`.
- Selected MIR stage: `mir_drops_elaborated_and_const_checked`.
  At this stage, checked arithmetic in debug/overflow-checked profiles appears
  explicitly as `*WithOverflow` + `Assert(AssertKind::Overflow(..))`, while
  explicit `u32`/`u64::wrapping_{add,sub,mul}` calls resolve to canonical
  `core::num::<impl u32|u64>::wrapping_*` `DefId`s.

## Cargo Integration and Warm-Cache Safety

`cpp-contracts-rustc-driver` runs as Cargo's `RUSTC_WRAPPER`:

- Probe invocations (`-vV`, `--print`), build scripts, proc-macro crates, and
  non-target dependency crates pass straight through to `rustc`.
- The selected primary target crate runs `rustc_driver::run_compiler` with
  `ExtractCallbacks::after_analysis`, reading `#[doc = "cpp-contracts:v1:..."]`
  attributes from HIR and lowering each function's typed MIR to JSON bound to a
  per-invocation nonce.
- Extraction requires explicit `manifest_path`, `package`, and `profile`
  (`dev` or `release`). By default (`force_rebuild=True`), the selected package
  is cleaned before `cargo check` while keeping dependencies warm. If a warm
  Cargo run skips invoking the wrapper (`force_rebuild=False` on an already
  compiled target dir), missing or nonce-mismatched output fails closed with
  `RustExtractionError`.

## Supported Subset and Explicit Refusals

- Supported for shared scalar proofs: `u32`/`u64`/`bool` parameters and results,
  comparisons, boolean logic, branches (`SwitchInt`), returns, unsigned
  `IntToInt` conversions, and explicit `wrapping_add` / `wrapping_sub` /
  `wrapping_mul` (plus release-mode unsigned wrapping arithmetic when
  `overflow_checks == false`).
- Explicitly preserved and refused by the wrapping scalar prover: plain `+`,
  `-`, `*` under `overflow_checks == true` (`overflow: "panic-on-overflow"`,
  `outcomes: ["normal", "panic"]`, `requires: ["no-unsigned-overflow"]`).
- Explicitly reported `unsupported`: `unsafe fn`, `unsafe { ... }` blocks,
  `async fn`, generics, non-scalar/reference/struct types, loops (CFG cycles),
  and function calls (recording callees in `dependencies` with
  `used_as_axiom: false`).
