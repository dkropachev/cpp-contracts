# Roadmap (Future / C4-3): Whole-Crate Machine-Code Preservation for Rust

Tracks [dkropachev/cpp-contracts#506](https://github.com/dkropachev/cpp-contracts/issues/506)
and extends [route.md](route.md) and [rust-executable-matrix.md](../rust-executable-matrix.md)
beyond C-4 (`contracts exec rust` acyclic-leaf M2 translation validation).

## Current M2 Boundary (C-4 / `#505` / `#341`)

`contracts exec rust` provides real source-linked M2 evidence across both `rust-dev` and
`rust-release`:
- Post-optimization LLVM IR partition observation (`CPP_CONTRACTS_RUST_LLVM=1` + `rust_m2::llvm`)
- `.rlib` archive and ELF64 object inspection + x86-64 leaf decoding (`rust_m2::linkage` + `rust_m2::machine`)
- Coroutine frame, LSDA unwind table, and atomic fence / coherence event extraction (`rust_m2::events`)

The `rust-m2-artifact-accounting-receipt` records an upper bound on the
number of candidates to inspect. The bound is the smaller of the eligible
MIR count and the larger of the LLVM and machine function counts. These
observations provide no mapping between definitions and emitted instructions.
The accounting certificate checks the totals. Every MIR entry remains
`executable=unproved` under #341. The scorecard tracks the sum of each
package’s minimum profile bound in `rust_m2_candidate_ceiling_per_profile_min`.
This metric has a separate regression check and contributes zero to
`l4_source_and_preservation`.

## Why Whole-Crate Preservation Cannot Be Done with Simple Leaf TV

In optimized `--release` Rust builds:
1. **Cross-crate inlining** merges callers and callees from `core`, `alloc`, and dependencies
   into single large machine functions without 1-to-1 symbol correspondence.
2. **Loop transformations** (unrolling, vectorization into SSE2/AVX, bounds-check hoisting)
   require relational loop-invariant translation validation.
3. **Heap, aliasing, and DWARF unwinding** require a full x86-64 memory + allocator + ABI +
   unwinder model.
4. **Dynamic applications** link against `libc`, `libgcc_s`, async runtimes, and C shared
   libraries outside any closed static executable theorem.

## Two Complementary Paths for C4-3

### Path 1 — Rattle Verified-Backend Compilation for Pure Rust Cores
Inspired by Rattle's `IsBuiltFrom` / `executable_meets_claim` architecture ([route.md](route.md)):
1. Extend Rust MIR → Rattle MIR lowering beyond the initial scalar fragment with checked
   `Preservation.antt` correspondence proofs covering loops, byte slices, and pure structs.
2. Compile verified pure Rust subsystems (e.g., wire codecs, hash/token rings, deterministic
   routing/retry state machines) through Rattle's verified backend into formally proved
   standalone x86-64 static binaries (or future verified-ABI components).
3. Retain explicit machine/OS launch assumptions (x86-64-v3, Linux syscall model, resource
   aborts) without ever claiming FFI-bridged foreign code is covered by the backend theorem.

### Path 2 — Expanded `rustc`/LLVM/x86-64 Translation Validation
Incrementally widen `contracts_exec::rust_m2::{llvm, machine}` on ordinary production `rustc`
artifacts:
1. **Bounded loops**: Relational loop-invariant TV between MIR loops and optimized LLVM/x86-64.
2. **Structured memory & slices**: Extend `LlvmCorrespondence.antt` and `TargetX86_64.antt`
   from scalar registers to slice/struct memory footprints.
3. **Inlined regions**: Expand `verify_rust_inline_machine_site` across cross-crate inlined
   call regions in `rust-release` builds.
