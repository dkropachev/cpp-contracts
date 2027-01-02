# Checking a linked Cargo binary

A proof for an object function can miss a changed linker selection or
runtime provider. To check a Linux x86-64 Cargo binary, list its workspace
package and binary target under the library that it consumes.

```toml
[rust_artifacts.words]
linked_bins = ["tools/inspect"]
```

Use `words/words` for a binary named `words` in the same package. Run the
following commands with the pinned compiler wrapper and proof image.
The example assumes one library artifact policy and a fresh workspace
verification report for each of the two configured profiles. Supply the
same Cargo target directory used to collect the workspace reports.

```sh
contracts --root "$repo" exec rust --manifest-path "$repo/Cargo.toml" \
  --package words --profiles rust-dev,rust-release --json >matrix.json
contracts --root "$repo" scorecard --verify "$dev_report" --verify "$release_report" \
  --rust-target-dir "$cargo_target" --matrix matrix.json --format json
```

Each declared binary requires both kernels. Use a trusted workspace and
the pinned toolchain. Cargo can execute build scripts. The verifier runs
the system glibc loader in trace mode on the newly linked binary. The
loader can run resolvers, although it stops before application startup.

## Build and replay

For each profile, the verifier builds the library with [compiler
extraction](rust-lowering.md). In that same private Cargo directory it
builds each binary with the requested features and configuration. It
retains temporary objects for inspection and asks rust-lld for its input
list, section map, removed sections and relocation records.

The linker must consume the exact checked archive. For a binary in the
same package rustc must also import that archive directly. A dependency
that Cargo rebuilds with a different feature graph or profile cannot
borrow the proof of the library measured in isolation. A changed or
absent archive fails the check.

The report lists each binary in `profiles[].linked_images`. It records
the compiler and executable digests, ELF entry, actual Rust entry from
rustc, its object digest and linked code, compiler-reported inlining
origins in that entry, every binary codegen item, linker map and removal
digests, and a load manifest. The scorecard reconstructs the configured
set from source, compares the complete reports and checks the fresh
kernel certificates. A receipt with fewer binaries fails even if its
remaining proofs check. Fresh builds use private directories and disable
rustc incremental compilation.

## What each row establishes

The library inventory keeps a row for every codegen unit, definition
and symbol, including shims and multiple copies. A row can have three
outcomes.

- `open` leaves an obligation outstanding. Examples include unsupported
  [machine operations](rust-machine.md), unresolved dispatch, an
  unselected archive member and an absent symbol without removal evidence.
- `discarded` identifies the exact archive, member and section that
  rust-lld reported as removed. The section must have no retained
  placement or symbol, recorded text reference or direct entry reference.
  This records linker removal only. An inlined copy can still be live.
- `conditional` requires an independent object proof. The whole function
  must occupy its own unpatched section at the address and extent
  reported by both the symbol table and the input-section map. Its text
  must equal the bytes in a unique file-backed, read-only executable
  segment. Both kernels check the mapping equation, bounds and exact
  bytes in `linked_*`. For [pointwise source proofs](rust-lowering.md),
  the verifier also decodes the image bytes and checks the result
  against the original source in `source_image_*`.

An incoming call requires a matching compiler dependency, caller object
relocation, linked relocation, opcode and signed displacement. A direct
call uses the target address. A GOT call requires an aligned slot in the
RELRO region with a relative relocation to the exact function. The
kernels check the address equations. When `from_entry` is present,
the verifier decodes a straight-line path from the Rust entry to the
call and the kernels check its instruction lengths against the call
position. This assumes that earlier instructions complete and calls
return normally. Otherwise the claim starts at the call instruction.
Branching paths, unsupported calls and general reachability remain open.

## Loader assumptions

The pinned glibc interpreter maps the image with an empty inherited
environment and eager binding enabled. For each file-backed provider
the verifier records the canonical path and content digest. Direct
providers and the interpreter must occur in the link inputs. The loaded
SONAME, machine and exported symbols must agree with the versioned
bindings that glibc reports for the binary. Unresolved strong GOT and
PLT imports fail the check. Other unresolved global and weak symbols
remain visible, including symbols with no active dynamic relocation
after relaxation. The verifier reads the selected files again after
both kernels finish.

This result assumes faithful compiler, linker, ELF and instruction
observations, ordinary System V entry conditions and immutable mappings.
Deployment must use the same provider files, versions and relocation
behavior without interposition or later rebinding. The verifier reads
file-backed bytes. It does not attest a running deployment's memory or
prove the loader, providers, startup, allocation, unwinding, scheduling,
termination or kernel behavior. Independent review of these premises
remains a separate requirement. The whole executable stays `unproved`
and the executable denominator is unchanged.

## Controls

```sh
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-cli \
  --lib changes_to_optimized_mir_link -- --ignored --nocapture
```

The test builds a real Cargo binary twice with both profiles. It covers
an inlined helper, a discarded function, a linked operation and dynamic
bindings. Independent controls change a call displacement together with
the recorded patch, substitute another ELF file at a private provider
path, omit the required entry and rebuild a changed binary. Replaying the scorecard rejects an
altered manifest even after both kernels check a new certificate for it.

## Other library APIs

`contracts_exec::rust_m2::verify_static_link_image` checks a separate
fixed-address entry with one request, a success or error reply and
cancellation by EOF. It inspects supplied startup and provider bytes.
The dynamic inventory and enum predicate APIs have their own inputs
and [matrix checks](rust-executable-matrix.md). These APIs do not
supply the fresh binary evidence required by `exec rust`.
