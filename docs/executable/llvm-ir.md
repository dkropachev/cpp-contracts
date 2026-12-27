# LLVM IR correspondence for verified Rust and C++ functions (#201)

This document describes the reusable M2 LLVM IR correspondence layer in
[`cpp_contracts/executable/llvm_ir/`](../../cpp_contracts/executable/llvm_ir/).
It establishes a checked, fail-closed refinement relation between verified
source/MIR semantics—serving both lowered Rust MIR (#197) and C++/Seastar
verified functions (#15, #187)—and authentic textual LLVM IR (`.ll`) emitted by
Clang (`clang++ -std=c++23 -S -emit-llvm`) and `rustc` (`rustc --emit=llvm-ir`)
across unoptimized (`dev`, `-O0`) and optimized (`release`, `-O2` / `-O3`)
profiles, before native code generation.

## Preservation boundary and stage separation

LLVM IR correspondence is **one** explicit semantic edge in the executable
assurance chain defined in [`docs/executable/route.md`](./route.md):

```text
actual C++/Rust source ──(source_correspondence)──> verified MIR / SourceFunctionSpec
                                                              │
                                                     (llvm_refinement)
                                                              │
                                                              ↓
                                            emitted LLVM IR (.ll, dev / O2 / O3)
                                                              │
                                                    (dual_kernel_replay)
                                                              ↓
                                      AnTT obligations replayed by `antt-core --kernel both`
                                                              │
                                        [OUTSIDE THIS EDGE: LLVM backend codegen & linking]
```

Every `CorrespondenceResult` tracks three independent verdicts and preserves the
six public outcomes (`proved`, `conditional`, `violated`, `unproved`,
`unsupported`, `tool-error`):

| Field | Meaning |
| --- | --- |
| `source_correspondence` | Upstream proof status of source/AST/MIR extraction (`unproved` unless bound to a checked upstream receipt; never promoted by LLVM IR checks). |
| `llvm_refinement` | Result of checking target triple, data layout, struct/enum layouts, calling convention, ABI attributes, GEP field offsets, memory alignments, poison/overflow flags, intrinsics/calls, inlining/splitting, and boundary semantics against the parsed `.ll`. |
| `dual_kernel_replay` | Result of replaying the generated concrete AnTT obligations through `antt check src` and `antt-core --kernel both --allow-native-ext nat` with **zero** `--allow-axioms` and **zero** `--allow-holes`. |
| `overall_outcome` | Fail-closed composition: `violated` / `unsupported` / `tool-error` dominate; `unproved` if `dual_kernel_replay != "proved"`; `conditional` when `llvm_refinement == "proved"` and `dual_kernel_replay == "proved"` while `source_correspondence != "proved"`; `proved` only when all three edges are `proved`. |

Compilation success, `.ll` SHA-256 digests, differential runs, and disassembly
alone **never** establish preservation. `validate_preservation_evidence(...)`
explicitly rejects `llvm-ir-extraction-only`, `compilation-only`, `hash-only`,
`differential-run-only`, and `disassembly-only` evidence, as well as any record
lacking `dual_kernel_replay == "proved"`, `kernel_mode == "both"`, and
`axioms_none == True`.

## Architecture and modules

| Module | Responsibility |
| --- | --- |
| `datalayout.py` | Parses LLVM `target datalayout` (endianness, mangling, address-space pointer sizes/alignments, integer/float/aggregate/stack alignments), resolves named/packed/standard structs, computes exact byte sizes/ABI alignments/field offsets, and computes typed constant & symbolic GEP byte offsets (preserving index width & signedness) so `-O0` struct GEPs and `-O2`/`-O3` byte GEPs resolve identically. |
| `parser.py` | Parses real textual LLVM IR (`.ll`) from Clang 22.1.8 and `rustc` 1.99, preserving signatures, variadic markers (`...`), calling conventions, parameter/return attributes (`align`, `noundef`, `nopoison`, `nonnull`, `noalias`, `dereferenceable`, `dereferenceable_or_null`, `readonly`, `writable`, `captures`, `range`, `dead_on_return`, `dead_on_unwind`, `initializes`), instruction flags (`nuw`, `nsw`, `exact`, `inbounds`, `nusw`, `disjoint`, `samesign`, `nneg`, `volatile`, `atomic`), metadata (`!dbg`, `!tbaa`, `!noundef`, `!range`, `!nonnull`, `!align`, `!dereferenceable`, `!alias.scope`, `!noalias`), balanced-paren call arguments & operand bundles, `module asm`, globals/aliases, debug inlining (`!DISubprogram` / `!DILocation(inlinedAt: ...)`), and split fragments (`.cold`, `.part.*`, `.llvm.*`). Unrecognized instructions and unmodeled types are retained fail-closed. |
| `symbolic.py` | Path-complete symbolic CFG explorer over the acyclic LLVM IR subset: rejects loops/cyclic control flow as `unsupported`, explores every reachable branch to `ret`/`unreachable`/panic helpers, simplifies `-O0` stack allocas and `-O2`/`-O3` SSA into canonical `SymExpr` trees, proves Rust `-O0` debug panic guards unreachable on admitted paths, lowers `cpp_contracts.shared.schema` v1 bodies, and serializes IR-bound `SExpr`/`CmpPred` terms for AnTT. |
| `source_spec.py` | Unified cross-language specification (`BuildProfile`, `StructLayoutSpec`, `DiscriminantSpec`, `ParameterContract`, `ArithmeticRule`, `GepRule`, `SourceFunctionSpec`) plus `spec_from_shared_unit(...)` adapting validated `cpp_contracts.shared.schema` v1 units (both `cpp` and `rust`) and canonical M2 validation specs. |
| `correspondence.py` | Checked refinement relation (`check_correspondence`), full static UB/attribute/metadata/provenance/alignment audit across all blocks (including untaken branches), path-complete symbolic CFG verification, extraction receipt compiler/flag verification, and strict allowlist + cryptographic-binding `validate_preservation_evidence`. |
| `LlvmCorrespondence.antt` | Formal AnTT theory defining power-of-two `align_ok`, role-bound `field_offset_ok`, `ptr_width_ok`, `no_uwrap_add`, `inbounds_byte_ok`, IR-bound `SExpr`/`eval_sexpr`, predicate-parameterized `llvm_slice_from_ir` and 6-field `BufResult` `llvm_buf_from_ir`, and universal refinement & poison-discharge theorems. |
| `proof.py` | Generates concrete per-function AnTT projects directly bound to actual extracted LLVM IR semantics (every observed alignment, role-bound struct offsets, extracted `SExpr`/`CmpPred`/increment op, forbidden-flag bits), replays via `antt check src` + `antt-core --kernel both` in a fresh private cache, and cryptographically binds `DualKernelReceipt` to `(function_name, spec_fingerprint, llvm_ir_sha256, correspondence_fingerprint)`. |
| `extract.py` | Runs real `clang++ -std=c++23 -S -emit-llvm` and `rustc --crate-type=lib --emit=llvm-ir` for `dev` (`-O0`), `release` (`-O2`), and `release-o3` (`-O3`), recording exact compiler version, command, source/IR SHA-256 digests, target triple, and data layout. |

## Supported LLVM IR subset

The checked correspondence relation explicitly supports:

- **Target & layout**: Explicit `target triple` and `target datalayout` (exact match required), little/big-endian scalar types (`i1`..`i128`, opaque `ptr`), arrays, standard and packed structs, named struct types, and enum discriminant tag offset/width encodings.
- **Calling conventions & ABI**: Exact calling convention match (`ccc`, etc.), return and parameter types, and UB-introducing attributes (`align N`, `nonnull`, `noalias`, `dereferenceable(N)`, `noundef`, `readonly`) each checked against proven source preconditions.
- **Poison / UB & overflow flags**:
  - `add`, `sub`, `mul`, `and`, `or`, `xor`, `trunc`
  - Every `nuw`, `nsw`, `exact`, and `disjoint` flag MUST be justified by an explicit `ArithmeticRule` with a source precondition AND verified at its execution site under active path conditions (e.g., `len < cap` justifying `add nuw i64 %len, 1`). Any unjustified flag fails closed as `violated`.
  - Immediate-UB division/remainder (`udiv`, `sdiv`, `urem`, `srem`) and poison-on-overshift opcodes (`shl`, `lshr`, `ashr`) are excluded and fail closed as `unsupported`.
- **GEP, memory, alignment & provenance**:
  - `alloca`, `load`, `store`, `getelementptr` (`inbounds`, `nuw`, `nusw`), `icmp`, `zext`, `sext`, `trunc`, `bitcast`, `select`, `phi`, `br`, `switch`, `extractvalue`, `insertvalue`, `ret`, `unreachable`
  - Every load/store and parameter `align N` must be a positive power of two dividing the source-guaranteed alignment; every `struct_ptr`/`stack_slot` load/store must lie within `alloc_size`; every `buffer_data` load/store/GEP must be dominated by the required bounds guard.
  - Full-pointer-width `ptrtoint` for debug null-pointer assertions (`icmp eq/ne i<ptr_width> (ptrtoint p), 0`) is tracked; `inttoptr` provenance laundering is rejected (`unsupported`).
- **Modeled LLVM intrinsics**: `llvm.lifetime.start.*`, `llvm.lifetime.end.*`, `llvm.expect.*`, `llvm.uadd.with.overflow.*`, `llvm.usub.with.overflow.*` (each additionally gated by `SourceFunctionSpec.allowed_intrinsics`). Signed `llvm.sadd.with.overflow.*` and `llvm.ssub.with.overflow.*` fail closed as `unsupported`.
- **Debug panic helpers**: Rust `-O0` panicking helpers (`core::panicking::panic*`) are permitted *only* when proven unreachable on all admitted states; reaching a panic on any admitted state is `violated`.
- **Inlined & split functions**: Inlined callees (`!DILocation(..., inlinedAt: ...)`) and outlined/cold split fragments (`.cold`, `.part.*`, `.llvm.*`, `.resume`, `.destroy`) are extracted and checked against explicit `allowed_inlined_callees` / `allowed_split_fragments`; untracked inlining or splitting fails closed as `unsupported`.

## Explicit trust boundary and stop conditions

### Trust boundary (explicit assumptions)

1. Fidelity of `parser.py` and `datalayout.py` to LLVM 22 LangRef textual IR and DataLayout rules.
2. Upstream source/AST/MIR extraction fidelity (tracked independently in `source_correspondence`).
3. AnTT elaborator, dual kernels (`antt-core --kernel both`), and native `nat` extension inside the pinned toolchain container (`ghcr.io/dkropachev/cpp-contracts-toolchain`).
4. **Out of scope of this edge**: LLVM Instruction Selection, register allocation, machine-code optimization, assembly, linking, and target CPU/OS execution remain outside this LLVM IR correspondence relation and must be discharged by downstream native/machine-code edges rather than assumed from `-O2`/`-O3` compilation (#219).

### Stop conditions (fail-closed)

Verification MUST stop and report `violated` or `unsupported` (never `proved`) whenever:

- Any LLVM intrinsic outside the explicitly modeled allowlist appears (e.g., `llvm.bswap.*`, `llvm.fshl.*`, unmodeled `llvm.memcpy.*`, vector intrinsics).
- Any unmodeled external `call`/`invoke`, call operand bundle, `module asm`, inline `asm`, variadic `...` signature, alias/ifunc, mutable global, or vector/unmodeled type appears (internal or external callees are NEVER silently converted into axioms).
- Any loop / cyclic CFG, `volatile`/`atomic` memory operation, dynamic `alloca`, unmodeled instruction opcode (`atomicrmw`, `cmpxchg`, `fence`, `inttoptr`, `indirectbr`, vector ops), unknown pointer provenance, or unmodeled `behavior_kind` appears.
- Any static `undef`/`poison` operand (even on untaken branches), unjustified `nuw`/`nsw`/`exact`/`disjoint`/`samesign`/`nneg`/`inbounds`, unjustified UB parameter/return attribute (`range`, `noalias`, `nonnull`, `noundef`, `nopoison`, `dereferenceable`, `writable`, `dead_on_return`, `initializes`, over-aligned or non-power-of-two `align N`), or unjustified load/store metadata (`!range`, `!nonnull`, `!align`, `!dereferenceable`, `!noalias`, `!alias.scope`, `!invariant.load`) appears.
- Any role-bound struct field offset, enum discriminant tag offset/width, target datalayout, target triple, compiler identity/flags, or build profile (`dev` vs `release` / `-O0` vs `-O2`/`-O3`) mismatches or drifts, or a dual-kernel receipt is replayed across functions/specs/modules.
- Any untracked inlined callee or split function fragment is emitted.
- `antt check src` or `antt-core --kernel both` refuses any generated IR-bound obligation, reports any axiom (`axioms: none` absent), or reports any hole (`0 with holes` absent).

## Validation scenarios and verification commands

All three M2 validation scenarios are tested across both C++23 (`clang++`) and
Rust (`rustc`), across `dev` (`-O0`), `release` (`-O2`), and `release-o3`
(`-O3`), including empty and maximum/boundary inputs:

1. **`scalar_convert_add`**: wrapping `u32 + u32` widened to `u64` (`0`, `u32::MAX + 0`, `u32::MAX + 1`, `u32::MAX + u32::MAX`); rejects injected `nuw`/`nsw`/`exact`.
2. **`slice_lookup`**: bounds-checked byte lookup on `{ ptr, len }` returning `i32` (`-1` out-of-bounds), covering empty slice (`len = 0`), last element (`idx = len - 1`), `idx = len`, and `idx = u64::MAX`; rejects off-by-one bounds, unjustified `nonnull`, and over-aligned loads.
3. **`buf_append`**: stateful `ByteBuf { ptr@0, len@8, cap@16 }` append covering empty zero-cap, empty nonzero-cap, last slot (`len = cap - 1`, byte `0xFF`), full buffer (`len = cap`), and `u64::MAX` full buffer; proves `len < cap` justifies `rustc -O2`'s `add nuw i64 %len, 1` in both AnTT kernels; rejects altered field offsets, altered struct layouts, altered alignments, and unjustified `noalias`.

Run the full test suite (host invoking the pinned toolchain container, or directly inside the pinned toolchain container):

```bash
# Host execution (auto-uses pinned podman toolchain image 7702c5d1fda9)
python3 -m unittest tests/test_llvm_ir_correspondence.py -v

# Direct execution inside the pinned Clang 22.1.8 + rustc + AnTT container
podman run --rm --userns=keep-id -v "$(pwd):$(pwd):rw" -w "$(pwd)" \
  7702c5d1fda9 python3 -m unittest tests/test_llvm_ir_correspondence.py -v
```
