# Rust executable evidence across builds

Use [linked Cargo binaries](rust-linkage.md) to check the actual consumer
of a library in each configured profile. Configure `linked_bins` in
`rust_artifacts`, run `contracts exec rust` and supply the resulting
receipt to `contracts scorecard --matrix` with the workspace verification
report. The scorecard rebuilds every configured entry. Each inlined copy,
discarded section, loaded instance and runtime premise has a distinct
scope. The per-binary evidence leaves whole-program execution unproved.

## Separate enum predicate matrix

The library API `contracts_exec::rust_m2::evaluate_rust_executable_matrix`
checks a supplied matrix of loaded enum predicate receipts. Each
`RustExecutableCellInput` retains a profile, feature request, cold and
primed semantic digests, runtime inventory, loaded predicate receipt
and compiler root records. The caller must obtain the evidence from
fresh builds. Matching digests alone cannot establish preservation.

The matrix requires matching cold and primed digests and binds each
conditional result to the same executable, profile and definition.
The selected root must identify exactly one emitted and linked instance.
The remaining roots, runtime obligations and omitted requests stay open.
The checker does not transfer a result to a different build or use entry
safety to discharge progress.

`verify_loaded_tag_entry` handles a restricted fieldless enum predicate
on a shared reference. Its assumptions include the observed register
convention, valid shared input, stack, red zone and return address and
immutable executable mapping. It cannot establish that every caller
satisfies these conditions. The ordinary Cargo binary check has a
different contract and reconstructs compiler and linker evidence itself.

Run the library regression tests in the pinned proof environment.

```sh
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-exec
```
