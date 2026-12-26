# Unsafe Rust and external contracts

A [workspace inventory](rust-coverage.md) records unsafe blocks and trait
implementations after expansion. Each definition also carries its individual
pre-inlining calls, ABI and safety, and raw pointer places with their MIR
contexts. The body number distinguishes promoted and coroutine-drop bodies.
Two calls to the same item in different blocks remain separate.

```python
from collections import Counter
from cpp_contracts.rust_frontend.boundaries import BoundaryInventory
from cpp_contracts.rust_frontend.coverage import inventory_workspace

report = inventory_workspace("Cargo.toml", packages=["api"])
index = BoundaryInventory(report, "dev")
counts = Counter(b["kind"] for b in index.reachable(index.graph.roots))
```

Pass a subset of public definition IDs to inspect one caller's transitive
obligations. The graph includes known trait overrides and emitted instances.
Each site identifies its immediate owner. The reverse edges in
`index.callers` allow tracing back to the public entry. Marker traits can
affect generic code without a method call. All unsafe impls in the selection
therefore remain potential obligations of every root. A `raw-address` record
captures pointer formation, even from a safe reference. A `raw-place` records
a projection through a raw pointer and its MIR context. Both can occur at
one location. Taking an address alone does not read or write the pointee.

A direct call or function item retains its target ID, ABI and safety. Its
provider is the unique Cargo package ID for its crate, including the version,
or the recorded rustc version for the standard library. Taking a function
pointer leaves the target of any later indirect call open.
A foreign declaration alone does not identify the linked library. Unknown or
ambiguous providers, indirect calls and missing summaries stay unresolved.
The inventory cannot approve a claim.

## Borrowed fill contract

`verify_fill` checks selected public functions taking
`&mut [MaybeUninit<u8>]` and returning `isize`. It accepts a chain of safe
local forwarders ending in a wrapper with the following entire body.

```rust
let len = buffer.len();
unsafe { provider::fill(buffer.as_mut_ptr(), len) }
```

The function names can vary. The checker follows typed MIR locals from the
same unique slice, requires the length borrow to precede the pointer borrow,
checks the exact nonvariadic signature and requires an unchanged result. It
rejects additional control flow, raw accesses, unsupported dependencies,
unresolved unsafe impls, recursive wrappers and ABI mismatches.

| Provider | Condition |
| --- | --- |
| Caller, identified by package, version and definition | Lend live exclusive storage on the current thread through return. The reference supplies provenance, a non-null address even when empty, byte alignment and an extent that fits `isize`. |
| Pinned compiler and core library | The slice length is exact. Its mutable pointer points at the first byte with the slice's provenance. |
| Reviewed Cargo dependency | An unsafe `extern "C" fn(*mut MaybeUninit<u8>, usize) -> isize` writes a sequential prefix without reading the buffer. It may write zero bytes. It never transfers, retains, frees, accesses from another thread or unwinds. It returns the written length or -1 after any number of stores. |
| Owner consuming the result | Expose only the reported prefix on success. On error keep the old length. There is no destructor for the unpublished bytes. |

Supply a `FillContract` per profile with the reviewed package ID, function
path and SHA-256 of the imported rlib. Cargo may pass only metadata to rustc.
The checker binds that import to the rlib from the same artifact event. A
different build path or toolchain can require a fresh review. Automatically
trusting every observed hash would defeat the pin. The library's behavior
remains an explicit premise.

`verify_fill` performs fresh locked dev and release builds. It records
source correspondence and per-root assumptions in `source.json` and binds
this file to the separate `Boundary.antt` replay. Both kernels check the
prefix bounds, original length on error and return of ownership, plus
negative controls. The verifier repeats both compiler runs after the proof.
`report.json` records conditional success, unsupported selections or
summaries, tool errors such as compiler failure or replay mismatch, or
unproved results.
The conclusion depends on the premises above. It does not establish
termination or temporal progress. The separate `check_fill` function checks
a finite store trace against a [buffer snapshot](rust-collections.md),
including allocation generation, numeric address, target width and alignment.
It cannot certify the provider.

## Reproduction

```sh
fixture=tests/fixtures/boundaries/Cargo.toml
cargo +stable test --locked --manifest-path "$fixture"
cargo +nightly-2026-08-20 miri test --locked --manifest-path "$fixture"
python3 -m unittest tests.test_rust_boundaries -v
```

Run the Python suite in the pinned proof image for the kernel test. The
fixture lends real vector spare capacity to an external C ABI mock and
exercises empty, partially initialized and failed writes. Its tests also
mutate the implementation under the same version and check that the old
contract no longer authorizes the caller.

## Inventory experiment

Using the [four-package reference checkout](rust-coverage.md#driver-inventory-for-154)
and then adding `scylla/openssl-010` gave these counts over all public roots.
They include generated code. Counts for separate kinds can overlap.

| Features | Profile | Unsafe blocks | Unsafe calls | Opaque safe calls | Raw places | Unsafe impls |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Default | dev | 1,043 | 1,033 | 28,240 | 78 | 56 |
| Default | release | 1,057 | 1,047 | 35,556 | 81 | 57 |
| With TLS provider | dev | 1,050 | 1,040 | 28,430 | 78 | 56 |
| With TLS provider | release | 1,064 | 1,054 | 35,746 | 81 | 57 |

The buffer wrapper's marker obligations resolve to `stable_deref_trait`
1.2.1 and `yoke` 0.8.4. The optional session call resolves to `openssl`
0.10.83. Those obligations remain open. None has the borrowed fill signature.
