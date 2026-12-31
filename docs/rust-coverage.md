# Rust workspace coverage

`cargo contracts coverage` inventories public entry points and their transitive
dependencies. A successful command means that extraction and inventory checks
completed. The whole-driver result is always **unproved**. No proof verdict is
imported, even if another run proved a contract with the same name.
[Checking dev and release profiles](rust-profiles.md) binds selected exit
proofs to the same compiler invocations.
[Checking feature combinations](rust-features.md) counts requests and
compares resolved dependency graphs with compiled artifacts.
See [checking concrete Rust call targets](rust-dispatch.md) for separate
proofs of selected generic, trait and generated implementations.
[Unsafe Rust and external contracts](rust-boundaries.md) explains how to
inspect individual caller obligations and check borrowed buffer calls.

## Reproduce an inventory

Install the [pinned compiler and components](rust-extractor.md). Build the
stable Cargo command in the verifier checkout. The selected workspace must have
a current lockfile. Use fresh output directories under its `build/` directory.

```sh
cargo +stable build --manifest-path rust/cargo-contracts/Cargo.toml
export PATH="$PWD/rust/cargo-contracts/target/debug:$PATH"
manifest=/path/to/workspace/Cargo.toml
out="$(dirname "$manifest")/build"
cargo contracts coverage --manifest-path "$manifest" \
  --package api --package dep --output-directory "$out/first"
cargo contracts coverage --manifest-path "$manifest" \
  --package api --package dep --output-directory "$out/second" \
  --compare-to "$out/first/coverage.json"
cargo contracts report --run "$out/second" --require-completed
```

Select one or more workspace library or proc-macro packages. Repeat
`--feature package/feature` and use `--no-default-features` to change selection.
The feature maps preserve the declared Cargo relationships. The unexamined
matrix is the power set of the listed package-feature axes crossed with both
default switches, excluding the current request. The representation includes
potentially equivalent or invalid requests. It gives neither category proof
credit. Only the effective targets, build profiles, feature sets and dependency
versions in the compiler receipts were inventoried. All other targets and
profiles remain unexamined.

The native `contracts inventory --workspace-coverage` command applies the
declared `cfgs` and `rustflags` for each Cargo profile to both the unit graph
and the build. Two profiles that request different flags for the same Cargo
profile need separate inventories. A conflicting request fails before compilation.

Each invocation performs fresh locked dev and release library builds with
incremental compilation disabled. Keep the workspace, verifier, toolchain,
Cargo home, configuration and paths fixed for replay. Some imported artifacts
embed paths. The extractor uses a deterministic `build/.coverage-…` directory,
refuses a preexisting directory, and removes its own directory after each
build. A concurrent invocation with the same selection therefore fails.
`coverage.json` retains compiler arguments, source and imported artifact
digests, toolchain identity, Cargo artifact features and profile settings.
`<target>`, `<workspace>`, `<sysroot>` and `<cargo-home>` stand for their
corresponding directories in the recorded inputs. Only the leading directory
is replaced. For example, a checkout at `/driver` records
`/driver/src/driver_config.rs` as `<workspace>/src/driver_config.rs`.
[Workspace replay](rust-replay.md) reopens that exact relative file and
checks its digest after verifying the certificates.

A fresh wrapper nonce and Cargo's compiler-artifact stream detect missing
invocations and cached selections. A fingerprint and recomputed graph summary
detect changes in retained reports. Use `--compare-to` for full clean replay.
A modified graph with recomputed summaries and hashes still has to agree with
the fresh compiler output. This assumes a trusted compiler, Cargo, extractor
and build environment.

## Follow a public operation

Each profile stores the graph once. Definition keys are rustc DefPathHash
values. For `contracts gate`, the frontend derives the same `rustc:` target
ID used by verification from the invoking crate, the full DefPathHash and
the definition path. The gate also compares the qualified name and source
file. Function entries record the compiler's full body span file, including
the expansion site for generated functions. Use the same Cargo configuration
for both jobs. If Cargo changes crate identities, the gate reports missing
and unknown targets even when their display paths coincide.

A monomorphized instance uses the emitting Cargo unit and a digest of
its retained symbol, since multiple crates can emit the same symbol.
`DependencyGraph.closure` follows cycles to a fixed point.

```sh
cargo contracts inventory --all-profiles --format json --output build/first
cargo contracts report --run build/first --format table
```

Each profile in `build/first/coverage.json` stores the dependency graph once
(implemented in `contracts-frontend-rust`), allowing callers to inspect public
roots, reachable definitions, and open boundary counts per profile.

The root set conservatively includes every compiler-visible operation,
including trait methods, constructors and bodies reachable through opaque
types. Public reexports also contribute their target IDs. A reexport without
a selected definition, including a type or module, is a named boundary.
Visibility levels, source locations, compiler signatures, doc comments and
concrete Result error enum variants aid specification work. A listed error
variant is a candidate. A contract still needs to specify when it can occur.

The source graph covers MIR keys, callable declarations and macros. It visits
unoptimized calls, function operands, nested closures and coroutines, static
and constant references, promoted bodies, cleanup and coroutine drop paths.
Expansion traces retain compiler macro identities and call sites. We include
all known overrides at a trait method root and at each call site. Default
methods retain an open-dispatch boundary even without a known override. The
instance graph follows rustc's used codegen items, including instantiated
shims, vtable dependencies and drop glue. Traversal unions the two graphs.
This can include infeasible paths and several substitutions of one definition.

External providers, dispatch through unknown pointers or traits, generic
destruction, assembly and compiler runtime behavior remain explicit
boundaries. Downstream monomorphizations outside this build require their own
inventory. A definition outside the traversed union still needs a reachability
justification. Neither missing edges beyond these boundaries nor the absence
of a codegen instance establishes dead code.

Counts distinguish function bodies (the earlier inventory denominator), all
definition rows, compiler expansions, instances and effective public roots.
`ready` counts successfully type-checked annotations, independently of body
support. `unsupported` records scalar frontend refusals and rows outside that
extractor. The same signature checks, byte cursor projection, serializer and
emitter as the single-package inventory apply to pending and annotated
functions. Other rows remain `unproved`. Every `proved` count is zero.

## Driver inventory for [#154](https://github.com/dkropachev/cpp-contracts/issues/154)

The reference run used [driver revision 92a398bd](https://github.com/dkropachev/scylla-rust-driver/commit/92a398bd935d2c5048ae7e9bf0a100b57e528926),
Linux x86-64, rustc `f7d782a3be46d6bb4b9792fe69a61db389ba1769` and default
features. In a fresh checkout of that revision, reconstruct the ignored
lockfile with `cp contracts/baseline.lock Cargo.lock` and
`git apply contracts/experiment.patch`. Its SHA-256 is
`be1b53a97ad82e5c859ebeba9be463cd0257008cc17a3d383f52c8496877268a`.
Use the workspace manifest and replace the example package selection in both
commands with `--package scylla --package scylla-cql --package scylla-cql-core --package scylla-macros`.

| Build unit | Function bodies | Ready | All rows | Expanded | Public | Reachable | Unsupported | Unproved | Instances | Drop glue |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dev scylla | 1900 | 19 | 3940 | 1558 | 1460 | 3629 | 3921 | 19 | 19260 | 2020 |
| dev scylla-cql | 252 | 0 | 488 | 68 | 282 | 453 | 484 | 4 | 1740 | 120 |
| dev scylla-cql-core | 1190 | 9 | 2912 | 1872 | 1446 | 2766 | 2899 | 13 | 3109 | 144 |
| dev scylla-macros | 104 | 0 | 345 | 98 | 12 | 246 | 345 | 0 | 2061 | 217 |
| release scylla | 1900 | 19 | 3940 | 1558 | 1460 | 3629 | 3921 | 19 | 13401 | 2199 |
| release scylla-cql | 252 | 0 | 488 | 68 | 282 | 453 | 484 | 4 | 1307 | 176 |
| release scylla-cql-core | 1190 | 9 | 2912 | 1872 | 1446 | 2766 | 2899 | 13 | 1685 | 160 |
| release scylla-macros library | 104 | 0 | 345 | 98 | 12 | 246 | 345 | 0 | 2736 | 709 |
| release scylla-macros host dependency | 104 | 0 | 345 | 98 | 12 | 246 | 345 | 0 | 2047 | 217 |

The original three crates account for 3,342 function bodies and 28 ready
annotations. The proc macro adds 104 bodies. Cargo builds it twice in release,
once as an optimized library and once as an unoptimized host dependency. Both
invocations have distinct compiler identities. The dev graph has 230,613
edges and 64,134 reachable boundary records. Release has 231,328 edges and
64,272 such records. A boundary count counts each distinct obligation once
per originating node. Each profile has 59 public trait method roots, of which
52 have known overrides. All of those overrides are directly reachable from
the corresponding method. Both profiles match the earlier dev inventory on
scalar support and diagnostic reason for each of the 3,342 function bodies.

With dependencies cached, `CARGO_NET_OFFLINE=true`, `CARGO_BUILD_JOBS=5`
and `/usr/bin/time -v`, extraction took 28.22 seconds with peak RSS 778,016 KiB.
The second clean extraction including comparison took 27.36 seconds with
peak RSS 783,032 KiB. Both coverage files were byte-identical. Times and
memory describe these local runs. The verifier runs only during the build.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust` for the generated impl,
same-named methods, optional helper, external library, async and dispatch
cases. The tests also remove a reachable edge, omit a compiler invocation,
alter a selection and inject a false whole-driver verdict.

## Structured transfers

The `structured` field of a definition comes from the same rustc session as
the dependency edges. A null value leaves the operation outside this
fragment. In particular, a unit constructor can be visible as a declaration
without a callable MIR body. The inventory alone gives no proof credit.

The structured transfer checker in `contracts-verify` consumes one
compiler profile and a map from qualified definition names to transfer
laws. It selects every callable tuple constructor, including private ones.
It also requires exactly one definition per named law. The fragment covers
the following operations.

* For a constructor, rustc checks the normalized argument and result types
  against the declared fields, local types and concrete ADT substitution.
  The checker compares the declared variant with the aggregate in the
  single returning block of `mir_for_ctfe`. The theorem evaluates the
  actual list of move operands on arbitrary opaque argument values.
* An integer law checks the compiler's trivial constant bits. A field law
  checks an integer operand of a returning constant aggregate. A discriminant
  law checks a fieldless constant's variant and logical tag. These laws trust
  the compiler's evaluation of inputs. Dependencies of a constant retain
  their own obligations.
* A projection, unwrap or error separation law starts from a single
  discriminant switch. The checker follows each declared tag through moves,
  copies, shared field borrows and aggregates to a typed return. It rejects
  inactive downcasts, stale locals, omitted blocks, loops, calls, drops and
  exceptional exits. An unused default must be an empty unreachable block.
  The proof evaluates the switch and checked field transfers for every tag.

The checker writes `spec.json`, an AnTT project, a report and independent
new and proved kernel logs. Each `structured.transfer_*` theorem binds the
profile, compiler invocation digest, definition identity, law and transfer.
The certificate contains every selected theorem. The verifier checks the typed
translation. The kernels check the resulting equations over abstract value
identities. Source attribution requires an authentic compiler profile and
independent clean compiler replay by the caller. The results assume valid
Rust inputs and live borrows. They do not establish borrow validity, emitted
instance correspondence or whole-program verification.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-verify` with the pinned
compiler and proof tools. The tests include changed constant operands,
an error returned as success and a false move equation.

## Rust argument loans and projected writes

The optional `loans` record in each function definition retains the supported
prefix of the entry block of drop-elaborated MIR. It distinguishes storage
birth and death, moves, copies, shared and mutable borrows, and stores. Its
argument layouts give the target ABI size, alignment and declaration-indexed
field offsets from the same rustc invocation. A nested struct layout is
included when used by a two-field projection. Never infer offsets from source
order. A missing end marker means the path stops before an operation we
cannot interpret.

After clean inventory replay, select definition IDs separately for each
profile and verify via `cargo contracts verify --suite verification --json`
(implemented in `contracts-verify` with `Loans.antt`).

`spec.json` records the definition digest, checked accesses, stopping point
and result origin when available. A selected body without a checked projection
stays in `open_sites`. Retain the original coverage graph for callers, missing
reachability and provider obligations. `report.json` binds the plan and both
kernel receipts. The same geometry can occur in many bodies. Each claim
identifies the batches proving its actual intervals, permissions and
separation constraints. The generic lemmas cover allocation bounds, sibling
preservation, a copy-only Clone, initialized buffer views and retention of
an owning share.

The source checker assumes well-typed initialized arguments and live,
aligned storage on the owning thread through the selected steps. Mutable
inputs must already exclude competing access. The checker rejects field
overlap, stale local origins, reads after moves and reuse of a borrowed
place with incompatible permission. A unique reborrow consumes the local
permission. Loans conservatively remain active to the end of the prefix.
Typed initialization gives no permission to read padding as bytes.

`check_delegate` can additionally follow a shared field through one resolved
Deref, Clone or full-range Index call to a normal return. Supply the concrete
implementation and pin the provider separately. A replacing drop requires an
immediate write to exactly the dropped field and assumes normal destruction
within that field. The adapter does not prove arbitrary callees, unwind,
interference, validity after return, arbitrary raw accesses or two-phase
activation. `copy_implementations` returns only direct Clone copies with a
matching nominal input and output. Join marker obligations by compiler unit
and nominal ADT separately from the callable graph. Types with type or const
substitutions need stronger evidence.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-verify` in the pinned proof image.
The tests include nested field writes, disjoint mutable reborrows, a borrowed
buffer and a rejected out-of-bounds kernel obligation.

## Macro providers and public names

Origin verification in `contracts-frontend-rust` / `contracts-verify` checks one profile at
a time. Pass a mapping from each namespace-qualified public name to
the expected pair of defining path and kind. For example, the type and
the constructor of `pub use model::Row as Entry` can require two promises:

```json
{
  "TypeNS:api::Entry": ["api::model::Row", "Struct"],
  "ValueNS:api::Entry": ["api::model::Row", "Ctor(Struct, Fn)"]
}
```

The consumer records the resolved target ID, public module, namespace,
import chain and provider crate hash. The defining compiler unit supplies
the local path and kind independently. Only one declaration may match.
The kernels check that an arbitrary summary indexed by the promised
identity has the same value at the observed identity. This transports
the provider's obligations unchanged. A reexport adds no runtime action.

`origin_plan` retains the ordered call sites of every definition whose span
has an expansion context. This includes recursive invocations with the
same source location. The plan binds the generated HIR owner, definition,
available trait and operation contracts, compiler invocations, source
digests and imported artifacts. The `providers` map can require a specific
defining function for a derive. A method law can require its entire ordered
chain of local providers. The compiler profile, including all of its inputs,
must agree with a clean replay. A change to a derive input can invalidate
the plan even when the generated text stays the same.

Two optional `laws` for generated trait methods are supported. An `empty`
law compares a tuple or array arity with a literal boolean or a checked
subtraction expression in typed HIR. A `variant` law checks the sole return
of a fieldless variant in unoptimized MIR against its enum declaration.
Both proofs are specific to the observed expansion. The verifier leaves
other generated behavior, the generator on arbitrary inputs, external
providers and emitted machine code unproved. A span without an expansion
context cannot identify a macro used only inside a function expression.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust -p contracts-verify` with the proof tools for
compiled provider substitutions, alias retargeting and proof controls.

## External function calls

Use `external_index(profile)` from `rust_frontend.external` to recover
each compiler use behind an external boundary. The group records the
profile, consumer unit, target definition, provider, artifact digest,
substitution, instantiated signature and rustc type identity where
available. The provider table is indexed by unit and stable crate ID.
It resolves the actual paths seen by rustc to Cargo events, including
transitive imports. For registry crates the Rust source digest covers
Cargo.toml, build.rs if present and Rust files under src. It does not
certify arbitrary build scripts or generated inputs. Sysroot providers
carry the rustc version and imported file digests. A missing mapping
cannot authorize a provider rule.

For selected workspace libraries, `workspace_archives` identifies the
provider digests that account for rustc's temporary object names. Rustc
can pick a new seven-character suffix on every incremental build. Compare
the entire archive after replacing only that suffix in a GNU long name
and the matching length-prefixed name in `lib.rmeta-link`. Keep codegen
unit names, member order, symbol index, object bytes and all other bytes.
External archives keep their literal SHA-256. The loaded client also
retains the literal linker inputs in `link.tar`.

A nonnegative position indexes `boundaries.calls`. A literal callee
accounts for the call and the corresponding function item. A negative
position `p` indexes `boundaries.references[-1-p]`, an independent use
of a function value. A null position denotes an emitted copy. Closures
without ordinary function signatures, address taking and target dispatch
still need their own proofs.

`verify_external` checks a selected set of normal, direct Rust calls.
For each provider declare the permitted compiler targets and type IDs,
scope, signature, substitution, input and result types, effects, errors,
panic, unwind and progress. The supported domain is valid inputs,
no writes to the prior frame, no failure or unwind and finite work.
Supply an independently expected symbolic result and list every
transitive premise, including the provider itself. The checker expands
the typed call tree and rejects a missing dependency or a cycle.

Both kernels check the resulting continuation equations. A premise
identifies the provider run with a normal return of the declared result
after finite work. The theorem gives the observed successor, result
slot, preserved frame, work and expected payload for arbitrary local
values. Operation tags stand for trusted primitive semantics. A proof
leaves validity of the live arguments, provider implementation, other
calls and binary correspondence open. Compare against an independent
clean compiler capture before reusing evidence.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-verify` to exercise a
same-name replacement, separate address taking, transitive omissions,
changed effects and an altered kernel equation.

## Coroutine and exceptional cleanup

Pass `cleanup_observers=()` to `inventory_workspace` to request exceptional
graphs and coroutine receipts. A sequence of qualified function names also
retains their effect graphs, for example to check a waker protocol. The
compiler records individual assertions, drops and diverging calls before
the dependency graph combines equal uses. The optional capture includes
the promoted and lowered frame graphs, the compiler's drop dispatch and
the instance MIR for each emitted drop shim.

Run cleanup verification in `contracts-verify` (`Cleanup.antt`)
with a fresh directory per profile. Retain the compiler inventory and
validate it against an independent clean build. Both kernels check the
certificate in each directory. Each application of a shared reduction
links to the profile, invocation digest and actual blocks in `spec.json`.

* Exceptional continuations must have a strictly descending rank on each
  branch to an unwind resume or process abort. This checks routing if the
  assertion fails, a destructor unwinds or another call in that graph
  unwinds. Assertion truth, explicit panic calls and arbitrary callee
  behavior require separate proofs.
* Check generated drop dispatch from the frame discriminant for every
  saved variant. Rank every ordinary and panic successor, including both
  arms of any drop flag. Completed and poisoned states must return directly.
  This weaker routing law stays separate from exact resource accounting.
* The frame interpreter in `contracts-frontend-rust`
  checks saved values, temporary loans, move origins, drop flags and
  reachable poll, return and poison transitions. Replay every cancellation
  dispatch, including the unresumed state. Every recorded loan needs a
  live root. Every owned slot must be dropped once on normal completion
  of destruction or resumed unwind. Dropping a returned or poisoned frame
  must release nothing again.
* For direct struct glue with no custom destructor or intervening
  statements, check each field needing destruction in declaration order.
  Model each destructor both returning and unwinding. Process abort can
  leave a suffix of the fields intact.

Trust the compiler layout, type and borrow checks, edge interpreter and
the transfer of moved inputs into callees. A destructor consumes its field
on entry. Calls and drops must return or unwind for finite completion.
Runtime wake delivery, scheduling, library internals, effects of detached
work and observable panic freedom remain separate. Open records identify
unsupported frame operations, loops and nonstructural shims.

## Recheck library function bodies against the inventory

With the default Cargo features and every library selected, repeat the
joint locked build for each profile. Run these commands at the workspace
root, using the pinned extractor for both jobs.

```sh
contracts inventory --driver "$CPP_CONTRACTS_DRIVER_BIN" \
  --workspace-coverage build/coverage.json
for profile in rust-dev rust-release; do
  contracts --output "build/library-$profile.json" verify \
    --manifest-path Cargo.toml --profile "$profile" \
    --library-inventory build/coverage.json --check-error-sources --json
done
```

A single Cargo invocation preserves feature unification across the libraries.
Separate files retain host and target builds of a proc macro. The verifier
checks the workspace input digests before and after extraction and matches
the fresh compiler units, MIR body identities and contract digests to the
inventory. It runs the source proofs and call graph checks on the newly
extracted bodies. Any missing unit or function body fails the command.

Joint extraction also records the compiler stage, span and definition hash
for constant evaluation, safe immutable static initialization and constructors.
The frontend checks the actual evaluation result or trivial constant value.
For tuple constructors it compares the declared variant with the MIR aggregate
and checks each input moves to its corresponding field. Unit constructors
carry the compiler identity of the declaration that owns them. A failed
evaluation or an unrecognized transfer remains unresolved. These records
describe the selected compilation only.

Keep the separate `verify --all-targets` run for binaries, examples and
benchmarks. The library report covers functions and methods with MIR bodies.
It grants no proof credit to other graph entries such as declarations,
constant evaluation or generated coroutine bodies.

## Replay library proofs inside the gate

Run the gate in the same proof environment that produced the inventory.
Set `CPP_CONTRACTS_DRIVER_BIN` to the pinned driver and choose a new output directory.

```sh
contracts gate --rust-coverage build/coverage.json \
  --rust-library-proofs build/library-proofs --deny-unwind-in-public-api
```

This rebuilds every declared library profile, checks the error chains and
runs the proof kernels without the project cache. Each profile produces a
sealed JSON receipt in the new directory. The gate accepts a local termination
proof only for its original profile and definition from this run. Imported
reports cannot authorize that claim. A local proof at a catalogued boundary
is conditional on the exact premises attached by the verifier. The raw
receipt retains the local result. Unproved progress remains unproved.

The command rejects combinations with supplied profile reports, boundary
reports or replay bundles. It still checks all remaining inventory entries,
policy restrictions and independent expectation approvals. Run the separate
all-target verification for examples, benchmarks and binaries.

Postconditions about state changes, constructor tags and builder fields
describe particular return paths. The verifier also checks MIR exits on
all paths, including errors in functions that have no closures. When several checks must pass together, the target stores the
first kernel receipt in `antt_receipt` and the rest in `conjunct_receipts`.
This includes temporal proofs of decreasing ranks and conditional progress.
The verifier checks the receipts on read and requires kernel evidence for
each theorem listed by a passing MIR verdict. Automatic termination from
an acyclic call-free graph remains a separate compiler check. For scalar
functions, including state updates, the verifier checks the freshly extracted
graph after any cache lookup. A return-value theorem alone supplies no
termination evidence. Calls, drops, cycles, suspension and incomplete graph
evidence prevent this automatic leaf check from succeeding.

The Rust builder check follows copies, moves and struct construction along
a straight-line MIR path. Each return equality binds the local and field
indices on both sides. Overlapping writes invalidate earlier transfers.
The kernel checks each requested equality against the final assignments.
A whole-value move of `self` refers to the receiver after the updates.
It does not imply that other fields kept their entry values.

For each profile, `rust_nested_bodies` records closures and compiler-generated
coroutine bodies checked inside an annotated owner. Each entry carries the
compiler definition and parent hashes, source location, MIR stage, summary
digest and the digest of the recursive exit certificate. The proof directory
stores these certificates by owner in `<profile>.exits.json`. The gate counts
the owner once among annotated functions. It accounts for nested bodies
separately and never copies the owner's progress result to them. A missing
summary, a failed owner, or an unwind-only check leaves the nested body
without this coverage.

The gate records successful observations in `rust_compiler_items` by profile
and compiler identity. These entries retain their source span, stage and
evaluation or transfer evidence. They contribute no annotated functions,
AnTT theorems or progress claims. For example, evaluating a generic associated
constant may require a concrete instantiation. In that case the unexamined
definition remains in the gate's pending set.

Only a private `macro_rules!` definition with a compiler-owned HIR node,
a nonempty token stream and a digest of the declaration is recorded as a
macro declaration. Each generated item still needs its own evidence. The
check says nothing about arbitrary downstream expansions.

A required trait method or associated constant must have a bodyless HIR
declaration with the corresponding compiler signature. The gate records
the checked local implementation IDs and any required callback premises
in `rust_interfaces`. A private slot requires a local implementation.
For publicly reachable slots the callback registry must list the exact
qualified item and require a caller contract. A broad pattern alone cannot
supply that premise. A failing local implementation leaves the slot open.
The gate does not infer safety or progress for downstream implementations.
