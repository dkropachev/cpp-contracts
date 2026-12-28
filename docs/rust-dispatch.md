# Checking concrete Rust call targets

A [workspace inventory](rust-coverage.md) lists possible dependencies. To
prove an item contract at particular compiled calls, select the item by
its fully qualified rustc path. The checker resolves the target set itself.
The result covers the selected calls in the locked dev and release library
builds. It gives no whole-crate, executable, temporal or Rattle verdict.

## Run a check

Use the [pinned compiler](rust-extractor.md) and accepted proof image. Run
this Python code from the verifier checkout with a writable Cargo workspace
and lockfile. Here `demo::Choose::choose` takes `&self` and a `u8`, then
returns a `u8`. The consuming workspace and derive fixture are in
[`test_rust_dispatch.py`](../tests/test_rust_dispatch.py).

```python
from pathlib import Path
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.dispatch import verify_dispatch

tools = ProofTools(Path("/opt/rattle/rattle"), Path("/usr/local/bin/antt"),
                   Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"))
contracts = {"demo::Choose::choose": {
    "requires": ["arg2 > 0"], "witness": [1], "ensures": ["result == arg2"],
}}
report = verify_dispatch(
    "/path/to/Cargo.toml", "environment/toolchain.lock.json", "build/dispatch",
    tools, packages=["demo"], contracts=contracts,
)
assert report["passed"], report.get("reason")
```

Use the same `packages`, `features` and `no_default_features` selection as
`inventory_workspace`. Every selected item needs at least one call and
one unambiguous compiler definition identity per profile. A single trait
law applies to all selected specializations, defaults and overrides. The
verification input supplies that law independently of annotations on an
implementation. Arguments use their original one-based MIR positions.
An unused shared first argument can be omitted from the model, so the
second argument keeps the name `arg2`.

The scalar [contract language](rust-contracts.md) applies. Supply at least
one boolean postcondition. A restriction on inputs also needs one witness
tuple in parameter order, omitting the erased reference. Each argument must
fit the instantiated type. The kernels check that the witness satisfies
the restriction as well as proving the postcondition for **every** input in
the domain. Omit both `requires` and `witness` for an unconditional law.

The result concerns the call after argument evaluation. The caller still
owes the precondition and Rust validity of its arguments. The proof neither
establishes the caller's own contract nor allows reuse for other calls.

## Source evidence and scope

`derive_dispatch` in `cpp_contracts.rust_frontend.dispatch` runs the source
step alone. Its output is also saved as `spec.json` by `verify_dispatch`.
Use `inventory_workspace(..., dispatch=True)` to inspect all captured calls
without selecting laws.

* The compiler snapshots available MIR before codegen partitioning. Starting
  with local item instances in rustc's codegen units and exported non-generic
  functions and methods, it substitutes concrete arguments, normalizes types
  and follows resolved local calls. The `emitted` bit distinguishes codegen
  instances from additional source specializations, including inlined calls.
  Expansion stops after 32 layers of additional discovery to bound dead
  polymorphic recursion. Unavailable bodies remain visible.
* An independent check compares rustc's emitted workspace functions and
  pre-inline call targets with the evidence for the same compiler unit,
  symbol, definition and arguments. A missing specialization can occur
  when one selected library defines a generic and another instantiates
  it. The checker follows source dependencies back from each selected
  item and blocks missing callers, including transitive callers. A direct
  call on one implementation cannot cover a generic caller with different
  substitutions. Each specialized caller has a `references` list for
  nested bodies and functions used as values. A direct call and a
  function pointer in the same MIR can refer to different substitutions
  of one definition. Both require their own matching evidence even if
  release optimization removes one of the symbols.
* Each call retains the caller symbol, basic block, source span, substitutions,
  instantiated predicates, associated type projections, target definitions
  and symbols. Rustc checks the type bounds. An associated type needing
  more arguments, such as a generic associated type, can have a null value.
  Each target model binds the concrete body and compiler macro expansion
  stack. Two specializations can share source text without sharing evidence.
* A shared trait object can be closed when every assignment to the receiver
  and its local copies or reborrows leads to a concrete unsizing coercion.
  The checker includes alternate paths, even infeasible ones. It looks up
  the method in each concrete vtable at rustc's virtual call slot. It never
  equates a list of emitted implementations with all possible receivers.
* Arguments of unknown origin, escaped receiver storage, unknown call
  results and unsupported coercions leave the site open. Function pointers
  and unselected open calls remain in `unexamined`. Selection covers resolved
  item calls in the captured instances. Other builds, generic downstream
  callers, shims and bodies without captured MIR remain outside this scope.
* The target must have a local, safe, lowerable scalar body. Receiver field
  reads, effects, unresolved or missing targets, unmodelled arguments,
  cleanup obligations and nested calls block the selected proof. A known
  target cannot be replaced by an external assumption.

To record an open provider boundary, first derive the plan. For each open
site, set `external[site["id"]]` to a dictionary with a nonempty `provider`
and the exact selected `contract`, then pass `external=external` to
`verify_dispatch`. This explicitly assumes the law for all unknown targets
of that site. Known alternatives still need proofs. A successful check of
the concrete part reports `conditional` and `passed=false`. Empty concrete
coverage alone produces no theorem. Missing, stale or unused external
entries block verification.

## Proof and replay

For each call with concrete bodies the generator constructs a finite AnTT
type with one constructor per target and a function from that type to the
specialized scalar program. The theorem universally quantifies the target
and the scalar inputs. It requires the shared interpreter to succeed and the
result to satisfy the selected postconditions. A failing branch prevents
issuance of the entire certificate. A compiler or build command failure
produces a retained `tool-error` report. Missing evidence for a possible
caller produces `unsupported`. The checker requests the named theorem
from both `new` and `proved` kernels and requires axiom-free receipts.

Source correspondence relies on trusted Cargo, rustc and MIR extraction.
It is checked independently by rebuilding and comparing the complete plan,
including compiler arguments, source and dependency hashes, generated
bodies, contracts, proof tools and receipts. To require an exact match to
an earlier run, pass `expected=json.loads(path.read_text())` with the earlier
`spec.json` and use a fresh output directory. Keep paths and build settings
stable as described in [workspace coverage](rust-coverage.md).

Run `python3 -m unittest tests.test_rust_dispatch -v` in the proof image.
The tests run a stable Cargo consumer, then check both widths of a generic
function, a default method, an override and an implementation generated
by a separate derive crate. Controls include an incorrect implementation
reachable only by virtual dispatch, a changed expansion, a missing target,
a weaker law and a contradictory precondition.

## Consuming-crate check for [#156](https://github.com/dkropachev/cpp-contracts/issues/156)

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

```python
contracts = {
    "scylla_cql_core::serialize::row::SerializeRow::is_empty": {"ensures": ["!result"]},
}
```

This law is specific to the selected consumer calls on the one-field row.
Serialization behavior and other row types require separate checks.
Dispatch capture on all four driver crates also completed, with 87 open
virtual sites in dev and 90 in release. Those counts include the separate
host dependency build of the macro crate in release and give no proof credit.

## Checking emitted copies and call shims

The ordinary [workspace inventory](rust-coverage.md) also captures all
workspace item copies and compiler-generated adapters, independently of
selected scalar laws. Check a profile with the same proof tools and lock
used above.

```python
from cpp_contracts.rust_frontend.coverage import validate_coverage
from cpp_contracts.verification.specialization import verify_specializations

validate_coverage(inventory, replay=clean_rebuild)
for profile in inventory["profiles"]:
    report = verify_specializations(
        profile, "environment/toolchain.lock.json",
        "build/copies-" + profile["id"], tools,
    )
```

Each certificate includes a `spec.json` with the ordered argument and result
type fingerprints, predicates and incoming edges. The Rust adapter checks
type equality directly before exporting fingerprints. It uses rustc's
instantiability query for concrete inherited and method bounds. The
declaration and an importing unit share the stable clause fingerprint even
when rustc prints different paths. Generated receivers, spread tuples,
resume inputs and coroutine results are checked against the compiler's
instance ABI. Code generation erases regions. Lifetime validity and any
semantic interpretation of a trait bound remain premises.

`specialize` transfers a law quantified over admitted substitutions to any
such substitution with an equal signature vector. The caller still needs
the parametric law and the Rust validity of the inputs. The lemma cannot
establish the implementation law itself. The plan retains generic roots
without emitted copies and never infers an exclusion from their absence.

The shim checker compares the concrete target selected from the adapter
with the call in its instantiated MIR. It checks argument moves, tuple
fields, the receiver borrow or dereference, return slot, all statements,
all exits and the exact cleanup edges. Each argument equation quantifies
the target, argument values and target behavior. All copies of one layout
therefore use the same equation after checking the individual targets.
Cleanup equations cover normal returns, unwind and abort. Dropping the
receiver during unwind terminates if the drop itself unwinds. Unknown
pointers, unsupported adapters and target bodies remain separate obligations.
A target absent from the emitting unit has no emitted link in that unit.

Both kernels check the same certificate. Its identity includes the entire
compiler profile and dependency graph, so changing a callee invalidates
the certificate for its callers as well. To compare an earlier plan, pass
its decoded JSON as `expected=` when checking a fresh profile. This requires
trusted compiler inputs and independent clean replay. These results do not
establish functional equivalence of arbitrary MIR or machine code.

Run `python3 -m unittest tests.test_rust_specialization` for two distinct row
types, a changed trait bound, a replaced specialization, a swapped adapter
target and rejected argument and double-unwind equations.
