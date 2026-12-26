# Shared Contract and Scalar Verification Interface

This document specifies version `1` of the shared frontend-to-backend interface
(`cpp-contracts.shared-scalar.v1`), introduced for issue #43 and epic #42.

## Purpose and Boundaries

Both the Clang-based C++ frontend and the Cargo/`rustc_driver` Rust frontend
lower supported scalar functions into a common, versioned
`shared-verification-input` bundle. Each function becomes a validated
`VerificationUnit` carrying:

- Compiler-selected canonical identity (`clang:<sha256>` or `rustc:<sha256>`),
  qualified name, language, and profile ID.
- Typed parameter and result descriptors for the selected target. The
  interface can retain unsupported types for diagnostics.
- Exact source spans (`begin`/`end` with `file`, `line`, `column`, `offset`).
- Explicit dependency lists with `used_as_axiom: false` enforced by schema
  validation. Internal unproved callees never become axioms.
- Typed contract terms (`requires`, `ensures`, `old()` entry snapshots,
  explicit `throws`/`panics` outcome contracts, and `modifies` footprints).
- Explicit build profile configuration and seven freshness digests covering
  source, dependencies, IR, contract, profile input, compiler, and frontend.
- Language-specific `source_receipt` provenance (e.g., C++ canonical signature
  and adjacent sidecar path; Rust crate name, `DefPath`, MIR stage, target
  triple, Cargo profile, features, and macro version).

## Mathematical vs. Machine Arithmetic and Overflow Visibility

Contract expressions distinguish specification mathematics from machine
arithmetic explicitly:

- Mathematical arithmetic uses `domain: "mathematical"`, `type: {"kind": "mathematical-integer"}`,
  and explicit `to-math` embeddings from machine integers.
- Machine arithmetic in both source IR and contracts uses `domain: "machine"`
  with an explicit `overflow` mode:
  - `modulo-2^bits`: unsigned wrapping arithmetic (`outcomes: ["normal"]`,
    `requires: []`). Supported by the shared scalar proof backend.
  - `panic-on-overflow` / `trap` / `undefined`: non-wrapping arithmetic. The
    schema requires an explicit abnormal outcome (`panic`, `overflow-trap`,
    `ub`) or guard (`requires`). The wrapping scalar backend explicitly refuses
    these nodes with `unsupported` rather than dropping overflow checks.

Ambiguous arithmetic (omitted `domain`, omitted `overflow`, or `not-applicable`
on arithmetic operators) is rejected by `validate_shared_input`.

## Common Scalar Proof Subset

The shared scalar generator (`cpp_contracts.shared.scalar`) accepts:

- Rust boolean arguments and outputs. The interpreter uses zero and one.
  Rattle normalizes each byte input with a nonzero test. The theorem
  quantifies over the two source values. Witnesses use JSON booleans.
- Unsigned 8-, 16-, 32-, 64- and 128-bit integer parameters and results.
  The Rust adapter also accepts the corresponding signed types. The input
  domain is all bit patterns at the declared width. Signed literals and
  witnesses must fit the source range before encoding. Signed order uses
  the high bit as a bias. Widening casts sign-extend negative values.
  Mathematical comparisons represent integers as differences of naturals
  and compare after moving the subtracted terms to the other side.
- Bitwise `&`, `|` and `^` on equal machine types.
- Rust `assert` statements with a boolean condition and a panic edge. A
  `fits` expression checks the exact sum, difference or product against the
  destination range. The source theorem requires both successful execution
  and the postcondition. Returning zero on a failed guard in the total
  correspondence model cannot discharge the separate success obligation.
- Comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), boolean operations
  (`&&`, `||`, `!`), conditional expressions, and terminal `scope`/`if`/`return`
  control flow.
- Integer division and remainder under an explicit matching nonzero
  assertion. The serializer rejects unguarded operations and checks that
  the assertion covers the same symbolic divisor. Signed division truncates
  toward zero. The remainder has the dividend sign. The minimum integer and
  divisor -1 require a second guard, including for remainder.
- Integer shifts with count reduced modulo the value width. Checked Rust
  shifts also carry a separate panic guard. Signed right shifts replicate
  the sign bit.
- Explicit wrapping `+`, `-`, `*` (`overflow: "modulo-2^bits"`).
- Integer conversions (`nonzero`, `congruent-modulo-destination-width`).
- Contracts with `status: "ready"`, `outcomes: {"throws": [false], "panics": "forbidden"}`,
  an empty footprint or explicit Rust `exclusive-input` footprints, and
  `models: {}`. A single Rust atomic event instead requires an explicit
  `atomic_ordering` model and an `atomic-input` footprint for an update.
  Exclusive inputs require typed final values at each return
  and separate Rattle functions for the state outputs. Entry snapshots
  always refer to the initial argument bindings.

Rust verification checks expanded local calls after checking the leaf
definitions in the same profile and run. The caller binding includes the
callee binding digest and its proof stages. For a full proof, each leaf
requires checked source kernels, Rattle correspondence and a retained
verdict. A source-only assessment can use a leaf checked by both source
kernels and remains incomplete. Missing, changed or unsuccessful leaf
evidence leaves the caller unsupported. Incremental checking
finishes the leaf proofs or validates their immutable evidence before looking
up a caller, even on a warm run. Standalone generation without these receipts
rejects dependent units.

Any construct outside this fragment (unguarded abnormal outcomes,
unresolved dependencies, `unsafe`, loops requiring induction, heap,
ownership, async, external assumptions) fails closed as `unsupported`.

## Shared Report Composition

`shared-verification-report` composes three independent evidence stages per
function:

1. `source_to_model`: frontend extraction and compiler/source receipt.
2. `source_contract`: AnTT elaboration and `antt-core --kernel both` theorem
   check over `Scalar.antt`.
3. `ir_to_rattle_mir`: Rattle MIR correspondence build and verified Bazel
   action graph.

Reports preserve `proved`, `conditional`, `violated`, `unproved`,
`unsupported`, and `tool-error` outcomes separately from `pending`/`ready`
annotation status, list `trusted_components` and `external_assumptions`, and
state `guarantee_level: "source-level-only"`.

## Version Compatibility

`check_record_compatibility` validates `shared-verification-input` v1 and
`shared-verification-report` v1 while recognizing existing C++ schema versions
(`verification-ir` v1/2/4/5/6, `checked-verification` v1,
`source-contract-assessment` v1, `source-inventory` v1, `contract-lint` v1,
`annotation-coverage` v1) and returning clear diagnostics for unknown kinds or
versions.
