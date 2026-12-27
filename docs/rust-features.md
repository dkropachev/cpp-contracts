# Rust feature combinations

A [coverage inventory](rust-coverage.md) declares a package-qualified
feature space. The matrix checks a chosen set of requests in that space.
Each member gets [independent dev and release proofs](rust-profiles.md).
The integration below covers selected decoder laws on Linux x86-64.
All other targets, including Linux AArch64 and 32-bit targets, and the
unstable features listed below require separate checks.
General driver coverage and executable preservation remain open.

## Enumerate requests

Each feature declared by a selected package has a switch. Cargo's default
selection has a separate switch. Explicitly list the extensions outside
the stable domain. A new feature enters the domain unless it is on that
list. An obsolete exclusion causes an error.

Use the [pinned build environment](rust-profiles.md#four-package-exercise)
and the four-crate workspace from that example. Run the snippets in order
from the verifier root. Use fresh output directories. To match the measured
runs, set the environment before starting Python. For concurrent runs use
separate workspaces and separate `CPP_CONTRACTS_DRIVER_TARGET_DIR`
directories. The helper writes a toolchain stamp in its target directory.

```sh
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_RELEASE_DEBUG=0
export CARGO_NET_OFFLINE=true CARGO_INCREMENTAL=0
```

```python
from pathlib import Path
import subprocess

from cpp_contracts.rust_frontend.features import (
    feature_requests, feature_space, library_command, probe_features,
)
from cpp_contracts.verification.feature_partition import (
    feature_aliases, projected_units, resolve_feature_partition, validate_feature_partition,
)
from cpp_contracts.verification.features import verify_feature_matrix, validate_feature_matrix

manifest = Path("/path/to/driver/Cargo.toml").resolve()
packages = ["scylla", "scylla-cql", "scylla-cql-core", "scylla-macros"]
unstable = ["scylla-cql/unstable-python-rs", "scylla-cql-core/unstable-python-rs"] + [
    "scylla/unstable-" + flag for flag in (
        "client-routes", "cpp-rs", "csharp-rs", "host-listener", "nodejs-rs",
        "python-rs", "reconnect-policy", "strong-consistency", "testing",
    )
]
space = feature_space(manifest, packages=packages, unstable=unstable)
requests = feature_requests(space)
candidates = feature_requests(space, representatives=True)
```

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

```python
def resolve(folder):
    return resolve_feature_partition(manifest, folder, packages=packages, unstable=unstable)

partition = resolve("build/resolved")
validate_feature_partition("build/resolved", replay=resolve("build/resolved-again"))
```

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

```python
sample = [(False, []), (True, [])]
sample += [(False, [axis]) for axis in space["axes"]]
sample.append((False, space["axes"]))
for flags in (
    ["openssl-010", "rustls-023"],
    ["full-serialization", "serde"],
    ["openssl-010", "metrics"],
    ["rustls-023", "metrics"],
    ["openssl-010", "rustls-023", "metrics", "full-serialization", "serde"],
):
    sample.append((False, ["scylla/" + flag for flag in flags]))

for profile in ("dev", "release"):
    for index, (defaults, features) in enumerate(sample):
        args = dict(profile=profile, features=features, defaults=defaults)
        graph = probe_features(manifest, packages=space["packages"], **args)
        assert projected_units("build/resolved", partition, **args) == graph
        command = library_command(manifest, manifest.parent / "build/check",
                                  space["packages"], profile, features, defaults)
        command[2] = "check"
        with open(f"build/sample-{profile}-{index}.jsonl", "w") as log:
            subprocess.run(command, cwd=manifest.parent, stdout=log, check=True)
```

Each `cargo check` uses its own feature request and the same cache of
compiled dependencies. It only checks the selected configuration for
compilation errors. The proof path below builds each member from scratch.

## Verify and replay selected laws

Use the two [decoder laws](rust-exits.md#decoder-integration)
as `contracts` and the proof image's `TOOLS`. Use small slices of the
iterators for large workspaces. The matrix retains the evidence for every
member selected in the slice.

```python
from tests.test_rust_source_proofs import TOOLS

aliases = list(feature_aliases(space, defaults=True, features=[]))
assert len(aliases) == 3

def run(output, selections):
    return verify_feature_matrix(
        manifest, "environment/toolchain.lock.json", output, TOOLS,
        packages=packages, unstable=unstable, contracts=contracts,
        requests=selections,
    )

# The two slices can be replayed independently.
classes = []
for index, selections in enumerate((aliases[:2], aliases[2:])):
    path = f"build/matrix-{index}"
    result = run(path, selections)
    validate_feature_matrix(path, replay=run(path + "-replay", selections))
    classes.extend(row["classes"] for row in result["members"].values())
assert len(classes) == 3 and classes[0] == classes[1] == classes[2]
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
with 409,144 KiB peak Python RSS and 797,396 KiB peak child RSS. Their
independent replay and validation took 231.27 seconds. Checking the third
spelling in both profiles took 145.57 seconds with 786,144 KiB peak child
RSS. Times include contention on a shared host. The application has no
proof instrumentation.

Run `python3 -m unittest tests.test_rust_features -v` in the pinned image.
The fixture checks an actual renamed dependency and macro expansion,
missing roots and invalid dependency edges, transitive feature changes,
a rejected feature pair, modified contracts and assumptions, and a
damaged kernel log. A separate one-feature fixture checks all four raw
requests in each profile and confirms that exhaustive coverage of one
law leaves all other operations unproved.
