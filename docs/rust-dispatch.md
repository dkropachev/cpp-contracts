# Checking concrete Rust call targets

The specialization check verifies inline contracts on the concrete bodies
that rustc selects. It also checks each supported caller against every
possible target of that call. It covers one compiled Cargo selection per
verification run.

## Run and replay

Use the [pinned compiler](rust-extractor.md) and accepted proof image.
Run these commands in a workspace with a Cargo lockfile, a Rust
`contracts.toml` and profiles named `rust-dev` and `rust-release`. Keep the
same Cargo target directory for both runs. The scorecard requires one
report for every configured profile.

```sh
mkdir -p build
for profile in rust-dev rust-release
do
  contracts verify --manifest-path Cargo.toml --all-targets \
    --profile "$profile" --check-error-sources --require-specializations \
    --target-dir "$PWD/build/cargo" --cache-dir "$PWD/build/proofs" \
    --json >"build/$profile.json"
done
contracts scorecard --verify build/rust-dev.json --verify build/rust-release.json \
  --rust-target-dir "$PWD/build/cargo" --require-rust-specializations \
  --rust-cache-report build/cache.json --format json
```

Check the exit status of each command. An open specialization fails
`verify` even when all source verdicts pass. A specialized proof leaves the
original source verdict intact. For example, a caller whose result can be
proved on both concrete vtable alternatives can still have an unsupported
source-level contract. The scorecard reconstructs the submitted builds,
source and instance proofs. The strict option requires specialization
evidence in every build and fails on any open instance or public boundary.
A scorecard comparison also reports a lost specialization inventory or
increased unresolved count as a regression.

## Evidence

Inspect `rust_builds[].specializations` in the source verification receipt.

* `compiler.definitions` indexes the expanded HIR owner, source, expansion
  chain, trait declaration, contract and parameter schema by DefPathHash.
  A generated method keeps its own compiler identity even when several
  macro invocations emitted the same method name.
* `compiler.instances` records every symbol from this rustc session's
  `instance_ids`. It also includes local specializations reachable in
  pre-inline MIR. The `emitted` bit distinguishes the two. Each local
  ordinary function binding includes its substitution map, instantiated
  bounds, compiler selection and independently normalized declaration
  and codegen MIR signature. Missing or mismatched bodies remain open.
* `compiler.external` reports externally reachable type and const generic
  definitions by compiler identity and source span, including required
  trait methods with no default body. Proving the copies observed in one
  build does not constrain a downstream crate's choices.
* `obligations` records each symbol's definition, source target, diagnostic
  and proofs keyed by selected symbol. The verifier checks a scalar leaf
  with the ordinary shared scalar interpreter. A forwarding caller has a
  separate proof of its own contract for each concrete alternative. Both
  AnTT kernels must check the regenerated project without axioms or holes.
  The source target ID remains available for boundary matching. A proof
  that depends on an external premise cannot close a strict obligation.

The scorecard compares the entire freshly generated report. Removing an
alternative, exchanging substitutions, changing a generated body or
transplanting another symbol's proof fails replay even if the report has
been sealed again. The per-build scorecard summary records the inventory
digest, obligation count and unresolved count. It grants no source,
progress, requirement approval or executable preservation credit.

## Supported fragment

The driver captures generic MIR before partitioning can consume it. It
starts with all emitted local items and exported monomorphic entry points,
then resolves local calls, function references and nested bodies. Discovery
stops after 32 rounds to bound dead polymorphic recursion. Missing MIR,
unsupported shims, nonlocal bodies, unresolved references and unreachable
proof inputs stay outstanding.

A shared trait object is closed only when every assignment through copies
and reborrows leads to a known concrete unsizing coercion. The driver looks
up the virtual slot in each corresponding vtable. It retains alternatives
from all paths. A receiver supplied by an unknown caller, an escaped local,
unsupported coercions or an unknown call result keeps the site open.

A leaf needs safe, call-free scalar MIR, a source-linked contract with an
unconditional postcondition and no other obligations. It may ignore a
shared first argument. A trait override must preserve the local declaration's
contract and argument bindings. A forwarding caller must take scalar inputs,
forward unmodified arguments to one call and return its unmodified result on
every path. The checker verifies each concrete leaf independently and then
checks the wrapper's own postcondition by substituting the compiler's
argument positions into each body. Contracts requiring preconditions, effects,
recursion, multiple calls or cross-crate dispatch remain outside this fragment.

The driver and compiler supply the source-to-instance mapping. The kernels
check the scalar semantics. Requirement acceptance still needs independent
human review against a trusted integration baseline.

### Source proofs for generated methods

The source checker can verify a scalar expression shared by all substitutions.
It accepts literals, integer arithmetic and comparisons when MIR reads no
argument. It keeps compiler overflow assertions as proof obligations. Reads of
a type-dependent constant still require concrete substitutions.

For owned records with scalar fields and shared borrows, the checker can
also lower unsigned saturating subtraction. It checks the compiler identity,
argument types and the sysroot MIR forwarding both operands directly to the
intrinsic. It verifies the difference when the right operand is smaller and
zero otherwise. A signed overload or a user-defined method needs its own
proof.

A local call on one shared record passes the projected fields to the
callee in compiler order. The reference types and field mappings must
agree, and the caller still has to meet the callee's preconditions. These
source checks leave the instance inventory and progress checks separate.

Run the live checks in the proof image with the pinned driver built.

```sh
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --manifest-path rust/Cargo.toml --locked \
  -p contracts-cli --test rust_specializations -- --ignored --nocapture
```

## Historical consuming-crate check for [#156](https://github.com/dkropachev/cpp-contracts/issues/156)

The integration run used the [locked driver revision from the coverage
inventory](rust-coverage.md#driver-inventory-for-154). A separate 2024-edition
library named `consumer` depended on its `scylla-cql-core` package under the
name `scylla`. The consumer started with the driver's `contracts/baseline.lock`
and ran `cargo +stable test --offline` before verification.

```rust
#[derive(scylla::SerializeRow)]
pub struct Row { pub value: i32 }

#[inline(never)]
pub fn check(row: &Row) -> bool {
    scylla::serialize::row::SerializeRow::is_empty(row)
}
```

Using `packages=["consumer"]` and the contract below proved the generated
override for this type in both profiles with both kernels. The source replay
retained the derive call span and the compiler identity of the macro.
Replacing the field with an empty field list changed the generated body
and failed the same postcondition in both profiles.

```json
{
  "my_protocol::serialize::row::SerializeRow::is_empty": {
    "ensures": ["!result"]
  }
}
```

This law is specific to the selected consumer calls on the one-field row.
Serialization behavior and other row types require separate checks.
Dispatch capture on all four driver crates also completed, with 87 open
virtual sites in dev and 90 in release. Those counts include the separate
host dependency build of the macro crate in release and give no proof credit.
