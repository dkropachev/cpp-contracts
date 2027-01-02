# Rust feature combinations

A [coverage inventory](rust-coverage.md) declares a package-qualified
feature space. The matrix checks a chosen set of requests in that space.
Each member gets [independent dev and release proofs](rust-profiles.md).
The integration below covers selected decoder laws on Linux x86-64.
All other targets, including Linux AArch64 and 32-bit targets, and the
unstable features listed below require separate checks.
General driver coverage and executable preservation remain open.

The planner distinguishes a guard on an item from a guard on an attribute.
For example, `#![cfg_attr(test, allow(dead_code))]` changes a lint during
tests. Features used by later library items still belong in the plan.
Only the compiled partition can establish equivalence between requests.

## Certify a compiled partition

Run these commands from a Rust workspace with a lockfile and a declared
`contracts.toml` profile. Use the pinned compiler driver and both AnTT
kernels. Keep the checkout, scratch path, profile and toolchain fixed.
Repeat for each profile and target.

```sh
contracts --format json --output build/certification features certify --profile rust-dev
contracts --format json features certify --profile rust-dev \
  --expected build/certification/feature-partition.json
```

The universe includes every package-qualified axis after explicit
`[features].exclude` entries and one independent switch for Cargo defaults.
Profile features and cfgs apply to every invocation. The default selector
builds libraries. Set `[features].target_kinds` to include binaries,
examples and benchmarks. Cargo resolves required features, the dependency
graph and target-specific edges jointly for the selected packages. The
driver checks the actual target triple, cfgs and compiler identities.
By default certification includes every workspace package that provides
a selected target kind. A package can load a module under a project source
root even when both its manifest and entry point are elsewhere. To certify
a smaller declared universe set `[features].packages` explicitly. Include
every package with a manifest or selected target inside a declared source
root. Nested source directories use the nearest matching package or target.
Each project source root must exist. A complete run must
observe each declared source root in at least one fresh rustc source map.
Partial reports list any `unobserved_source_roots`.
Implicit test harnesses built by Cargo for `--benches` remain in the graph
and artifact checks. Only explicitly selected targets enter source replay.

The checker keeps a conservative denominator. Declared incompatibilities,
failed builds and unknown combinations cannot remove requests. If the raw
count exceeds `max_builds_per_profile`, the command first reports the full
gap without compiling any request. Use `--max-requests 2` to check a bounded
prefix within that budget, starting with defaults off and on.

Use `--request-index` to check specific combinations anywhere in the
declared space. Read the ordered list in `universe.axes` from the JSON
report. Bit 0 enables Cargo defaults. Bit `i + 1` enables the feature at
zero-based position `i` in that list. For a workspace with at least
three axes, requests 8 and 9 enable the third axis without and with
defaults. The following commands also check the empty request.

```sh
contracts --format json --output build/selected features certify --profile rust-dev \
  --request-index 8,9 --request-index 0
contracts --format json features certify --profile rust-dev \
  --request-index 0,8,9 --expected build/selected/feature-partition.json
```

Both runs return 1 if the selection leaves a gap. The verifier sorts
the indices and rejects duplicates, out-of-range indices, selections
over the build budget and combinations with `--max-requests`. Each row's
`index`, the class representative and member IDs refer to the full space.
Only the selected rows appear in `requests`. Check the universe again
when the dependency graph changes. Replay requires the same selection
and universe. Regenerate older certificates that lack request indices.

For each examined selection the command builds from scratch with pinned
Cargo and a fresh rustc extraction. The report records the invocation,
resolved graph, digests of all compiled artifacts, compiler identities,
codegen instances, source obligations and proof receipts. Requests share a
class only when all compiled and proof evidence agrees exactly. Each member
also has to pass its own proof checks. A class never gives credit to an
unexamined selection. `--expected` repeats the work and compares every
field, including membership and totals. Replay also requires matching
source receipts after rechecking with the in-process AnTT project cache
warmed by the fresh run. Each request starts with its own empty cache. Cargo incremental compilation stays disabled.
Even an incidental change to a compiled byte can invalidate the comparison.

`configuration_coverage_complete` requires unconditional safety, functional
and progress proofs for every in-scope definition of every raw request.
Missing or unsupported definitions, unmatched codegen instances, open
dependencies and conditional proofs leave a gap. `uncovered` includes
`unexamined`. The command returns 0 for complete configuration coverage,
1 for a remaining gap and 2 on tool failure or stale evidence. A failed
build stops enumeration and leaves that selection and the rest uncovered.
The per-class scorecard tracks adequacy and executable preservation
separately. Neither artifact identity nor configuration coverage grants
those claims or supplies independent human approval.

To investigate an undeclared external call, find the verdict's
`target_id` in a compiled root's `undeclared_calls`. Each `site` identifies
the MIR body (`caller`) and block, including nested closures and coroutines.
The diagnostic `name` can refer to a re-export. Use the compiler's
`declared` definition and provider hashes for the actual declaration.
Only direct calls have a `resolved` implementation. Virtual dispatch,
shims and open calls keep it null.

Each identity lists provider files relative to the fresh target directory.
Its zero-based `artifact` index refers to `compiled.artifacts` only when
those paths match one Cargo record with the same crate name. Read that
record for the selected package, features and file digests. Missing or
ambiguous matches leave the index null. No match proves the callee's
behavior. Undeclared calls keep the request uncovered.

The `rust-replay` CI artifact contains three compiler-backed checks in
`rust-inventory`. In `partition.json`, four requests form two classes.
The recorded replays reject a nested code change, a transitive feature
change and a missing class. In `sparse.json`, three requests exercise
both ends of a 47-bit space. The replay rejects a member renumbered
to its position in the output. In `extern-sites.json`, replay rejects a
substitution of a direct implementation for a virtual method behind a
re-export. Each file retains the compiled witnesses,
replay digest, arguments and rejection diagnostics for its test workspace.

In Rust, `FeatureSpace::request_at(index)` selects the same
request without materializing earlier rows. Full enumeration with
`enumerate_requests(space, false)` now follows this order too. Recompute
old numeric positions that used the highest bit for defaults.

## Enumerate requests

Each feature declared by a selected package has a switch. Cargo's default
selection has a separate switch. Explicitly list the extensions outside
the stable domain. A new feature enters the domain unless it is on that
list. An obsolete exclusion causes an error.

Use the [pinned build environment](rust-profiles.md#four-package-exercise)
and the four-crate workspace from that example. Run the snippets in order
from the verifier root. Use fresh output directories. To match the measured
runs, set the environment before starting `contracts`. For concurrent runs use
separate workspaces and separate `CPP_CONTRACTS_DRIVER_TARGET_DIR`
directories. The helper writes a toolchain stamp in its target directory.

```sh
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_RELEASE_DEBUG=0
export CARGO_NET_OFFLINE=true CARGO_INCREMENTAL=0
```

Inspect the feature space and candidate jobs before compiling. The plan
alone cannot establish configuration coverage.

```sh
contracts --root /path/to/workspace --format json features plan --profile dev
```

The unstable Cargo feature axes explicitly excluded from the stable domain are:
`scylla-cql/unstable-python-rs`, `scylla-cql-core/unstable-python-rs`, and
`scylla/unstable-{client-routes,cpp-rs,csharp-rs,host-listener,nodejs-rs,python-rs,reconnect-policy,strong-consistency,testing}`.

Both iterators are lazy. Each yields a boolean indicating whether Cargo
enables defaults, followed by a tuple of requested package features.
The first enumerates every request. The second proposes one representative
for each distinct closure under local feature implications.

For scheduling, take the transitive closure of feature aliases and
unconditional forwarding to selected, nonoptional normal path dependencies.
A closed set contains everything implied by each of its members. Every
closed set can be requested explicitly with defaults disabled. Enabling
defaults expands the package default axes, so the switch adds no further
closed set. For each undecided flag, the enabled branch also enables all
its consequences. The disabled branch disables all features implying it.
The two branches partition the possibilities. Memoizing counts by the
remaining flags avoids constructing the power set. Weak, target-specific
and external dependencies still require Cargo resolution. Candidate counts
give no permission to reuse a proof.

## Check the resolution partition

`contracts-frontend-rust` resolves and validates the Cargo feature partition
across both profiles (`cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust`).

The second counter starts with the empty request. For each switch it
adds the current count both to the existing set and to its union with
the switch's implications. Counts add when two requests give the same
union. Disjoint components multiply. This computes the number of raw
requests for each closure independently of the branch counter. Both
the number of requests and the number of closures must match.

Only local aliases and unconditional forwarding can be eliminated from
dependency selection. Keep each switch with any other effect, including
`dep:`, optional dependencies, external feature forwarding and weak
forwarding. For each reachable combination of those switches, use Cargo
to resolve the complete graph with defaults disabled. Every other active
switch only adds features to the selected roots or implies an effect
already present in that combination. The local closure determines exactly
which features to put on each root. Consequently only the root feature
vectors can differ within a dependency selection. Each distinct closure
gives a distinct resolved graph because its root features differ.

The checker compares the predicted root features with Cargo for every
dependency selection, the default switch and each local singleton. It
checks equality of the rest of the graph across those probes. It rejects
unmodelled feature activation, including implicit defaults from dependency
declarations, and extra host or build-script copies of feature-bearing
packages. This reduction assumes Cargo's additive feature semantics for
the locked library build. It makes no assumption about Rust `cfg` code,
build-script execution or macro expansion.

`partition.json` retains the lock and manifest digests, tool versions,
counts and graph digests. Each digest identifies a compressed unit graph
in the same directory. Replaying compares every graph, including all its
dependency edges. `projected_units` reconstructs a graph for any request.

## Compare independent selections

`probe_features` runs Cargo's pinned nightly `build --locked --lib` with
`-Z unstable-options --unit-graph`. It reports dependency edges, imported
features, host and target copies, and build-script inputs to scheduling.
It neither compiles the code nor decides whether a build will succeed.

Sampled selections across `dev` and `release` (no defaults, defaults, each
single axis, all stable axes, and TLS/metrics/serde combinations) are checked
against the projected unit graphs and `cargo check --locked --lib`.

Each `cargo check` uses its own feature request and the same cache of
compiled dependencies. It only checks the selected configuration for
compilation errors. The proof path below builds each member from scratch.

## Verify and replay selected laws

Use the two [decoder laws](rust-exits.md#decoder-integration)
as `contracts` and the proof image's `TOOLS`. Use small slices of the
iterators for large workspaces. The matrix retains the evidence for every
member selected in the slice.

```sh
contracts --root /path/to/driver scylla run matrix --verifier . --run-id local-001
contracts --root /path/to/driver scylla loaded build/matrix --verifier .
```

The proof path resolves the unit graph with the build settings in effect
for each profile. It reconciles every compilation unit against Cargo's
compiler-artifact events and requires the graph to be reachable from the
selected roots. The rustc wrapper supplies the effective feature sets of
the selected crates. The root feature vectors must include all requested
features. Every observed feature must stay in the stable domain.

Each member has its own directory and pair of certificates. A member
enters a checked class only after fresh source replay and both kernels
succeed for that profile. Two members share a class when the following
inputs agree after removing the request spelling and its derived digests.

* The complete Cargo unit graph, lockfile, workspace inputs, compiler
  configuration, effective features and external artifact identities.
* The inventory, including rustc's crate hash over expanded HIR, the
  selected MIR bodies, expansions, private dependencies and emitted
  instances. The crate hash also detects generated expressions outside
  the selected claims that leave the call graph unchanged.
* The selected contracts, extracted exit graphs and programs, witnesses,
  verifier and kernel identities and proof premises.

`feature_aliases` starts with a target closure. Any spelling can only
request axes in that closure because each requested axis enables itself.
For each setting of Cargo defaults the search rejects an initial set
outside the target. It explores the two branches for each remaining axis
and prunes a branch if the union of every available effect still falls
short. At a leaf, the selected closure must equal the target. Thus the
default class contains exactly three requests. One disables defaults and
requests `scylla/default`. Two enable defaults, with or without the extra
explicit request. Every other stable axis changes a root feature vector.

The unit graph determines the selected packages, dependency edges and
feature cfg values under the stated assumptions. It cannot bind every
input to build scripts or procedural macros. A script can read an
environment variable or file, and a macro can use the result in a
generated expression. The negative control changes a build-script input
while keeping the source files, unit graph and selected laws fixed. The
expanded crate hash changes and the proof classes split. Transferring a
proof to an unbuilt request would require a checked account of these
inputs and deterministic expansion, including transitive build scripts.
For example, the measured default builds include 16 transitive build
scripts and 12 proc macro compilations in dev. Release adds one more
compilation of the workspace macro crate. None of the four roots has its own
build script. The artifact checks matched 100 compiler events in dev
and 101 in release. Unexamined aliases never inherit a verdict. Trust in
Cargo resolution, rustc extraction, dependency artifacts and the adapter
is the same as in the profile checks.

`matrix.json` reports the outcome of each profile, the number of checked
classes and unexamined requests. A rejected compilation retains Cargo's
diagnostic under that member and profile. It counts as a tool error and
blocks success. Treating every failed compile as an invalid configuration
would hide infrastructure failures. A rejected pair in the fixture gives
a concrete `compile_error!` reason. `selection_passed` applies to the
chosen slice. `all_requests_passed` requires every raw request and still
covers only the selected laws. Both leave `whole_driver` unproved.

## Four-crate measurements

At [b97d7a11](https://github.com/dkropachev/scylla-rust-driver/commit/b97d7a11cbc9133af912001a199b20604bdc68b8),
the workspace contains 13 stable features in the driver, nine in each
CQL library and none in the macro crate. The example excludes 11 unstable
axes. The 31 stable axes and the default switch give 4,294,967,296 raw
requests per profile. Local forwarding yields 1,205,184 candidate closures.

Ten switches affect external dependencies. The seven in the core CQL
crate cover `bigdecimal-04`, both `num-bigint` versions, both `secrecy`
versions, `serde` and `time-03`. The driver adds `metrics`, `openssl-010`
and `rustls-023`. The remaining 21 switches include `chrono-04`, which
enables code in the core crate using a dependency already present.

| Per profile | Count |
| --- | ---: |
| Raw requests | 4,294,967,296 |
| Distinct root feature sets | 1,205,184 |
| Distinct external dependency selections resolved by Cargo | 1,024 |
| Cargo probes including default and local singletons | 1,046 |
| Independent checks and matching projected graphs | 39 |
| Distinct graphs in those checks | 38 |
| Requests with both decoder proofs | 3 |
| Checked classes for those requests | 1 |

Cargo rejected no dependency selection in either profile. All 78 sampled
checks compiled, including both TLS providers together. Other requests
may still fail in compilation or verification. All three spellings of the
default request matched in each profile after independent builds and kernel
checks. This leaves 4,294,967,293 requests per profile without a decoder
certificate. Even the checked requests lack proofs for the other driver
operations. [Issue #185](https://github.com/dkropachev/cpp-contracts/issues/185)
therefore remains open for complete source verification.

With cached dependencies, the two-profile partition took 143.72 seconds
and 59,732 KiB peak child RSS. Independent resolution and graph digest
checks took another 148.33 seconds. Reconstructing and comparing every
retained graph took 9.59 seconds. Comparing the 78 projected graphs took
5.55 seconds. The 78 Cargo checks took 256.60 seconds and 523,524 KiB
peak child RSS. The first four decoder proof runs took 220.27 seconds
with 409,144 KiB peak driver RSS and 797,396 KiB peak child RSS. Their
independent replay and validation took 231.27 seconds. Checking the third
spelling in both profiles took 145.57 seconds with 786,144 KiB peak child
RSS. Times include contention on a shared host. The application has no
proof instrumentation.

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust` in the pinned image.
The fixture checks an actual renamed dependency and macro expansion,
missing roots and invalid dependency edges, transitive feature changes,
a rejected feature pair, modified contracts and assumptions, and a
damaged kernel log. A separate one-feature fixture checks all four raw
requests in each profile and confirms that exhaustive coverage of one
law leaves all other operations unproved.
