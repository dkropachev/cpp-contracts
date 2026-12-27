# Checking Rust dev and release profiles

`verify_profiles` checks the same named [exit contracts](rust-exits.md) in two
independent, locked Cargo library builds. Use default features or select
[feature combinations](rust-features.md) explicitly. A passing pair
covers only those claims. Every other operation, open dependency, target and
feature combination still needs its own evidence. In particular,
`whole_driver` stays `unproved` and `executable_preservation` stays
`not-claimed`. The MIR precedes optimization, even in release.

## Run and replay

Use the [pinned Rust tools](rust-extractor.md) and the verification image.
Keep the manifest, paths and toolchain fixed. Choose new output directories
outside the source tree or in its ignored `build/` directory.

```python
from cpp_contracts.verification.profiles import verify_profiles, validate_profiles
from tests.test_rust_source_proofs import TOOLS

manifest = "/path/to/workspace/Cargo.toml"
selection = dict(packages=["api", "dep"], contracts={
    "api::increment": {
        "requires": "arg1 < 255",
        "ensures": "result == arg1 + 1",
        "witness": [254],
    },
})

def run(output, incremental=False):
    result = verify_profiles(manifest, "environment/toolchain.lock.json",
                             output, TOOLS, incremental=incremental, **selection)
    assert result["passed"], result["profiles"]
    return result

run("build/first")
validate_profiles("build/first", replay=run("build/replay"))
run("build/incremental", incremental=True)
```

Each profile invokes `cargo +nightly-2026-08-20 build --locked --lib` with
`--manifest-path`, a private `--target-dir`, `--profile dev` or
`--profile release`, `--message-format=json-render-diagnostics` and one
`-p` per selected package. The wrapper observes the compiler session that
produces the [coverage graph](rust-coverage.md). The verifier requires
`x86_64-unknown-linux-gnu`, 64-bit pointers and unwinding. Dev uses no
optimization and enables debug assertions and overflow checks. Release
requires level 3 and disables both checks. Cargo may also build an
unoptimized host proc macro. Its definitions stay in the inventory. Only
the primary units supply proof roots, so a helper present in both copies
selects the optimized one. A host-only helper leaves a release gap.

Clean runs disable Cargo incremental compilation. With `incremental=True`,
the verifier first populates a fresh target with `CARGO_INCREMENTAL=1`,
removes only the selected packages' Cargo fingerprints in that private
target, then observes the recompiled units with rustc's incremental state
still present. Both paths require new wrapper observations, fresh
certificates and an independent rebuild from an empty target after kernel
checking. To compare cold and warm runs with the same rustc flags, use
[workspace replay](rust-replay.md).

Each output directory contains `pair.json` and separate `dev/` and
`release/` trees.

* `manifest.json` binds Cargo and rustc versions, the lockfile and manifest
  hashes, package identities, resolved Cargo unit graph, command, effective cfg values, compiler
  flags, imported artifacts, source files, definition IDs and coverage graph.
* `spec.json` binds the manifest digest, requested laws, selected MIR,
  lowered programs and any missing, ambiguous or unsupported roots.
  `src/Lib.antt` contains the obligations and the profile-specific certificate.
* `report.json`, `antt.log`, `new.log` and `proved.log` record elaboration,
  both kernel invocations and source replay. A single certificate covers
  the supported claims in each profile. A failed certificate gives no credit
  to that group.
* In `pair.json`, `counts` describes the inventory alone. Its proof counts
  remain zero. The separate `claims` map identifies checked theorems or
  confirmed counterexamples. `gaps` records omitted claims even when the
  remaining certificate passes. Either profile's gap blocks pair success.

Supply a fresh verifier result as `replay`. A retained summary on its own
has no authority. Validation compares manifest and obligation digests,
generated files, checker commands and exact kernel theorem names. It checks
each retained log against its own receipt, since run paths and elapsed times
can differ. A malformed kernel transcript records a tool error for its
profile and leaves the other profile's result visible. Compare like modes.
Incremental rustc arguments, unit IDs and artifact hashes differ from a
clean build.

## Four-package exercise

For [issue #184](https://github.com/dkropachev/cpp-contracts/issues/184),
check out [driver revision b97d7a11](https://github.com/dkropachev/scylla-rust-driver/commit/b97d7a11cbc9133af912001a199b20604bdc68b8)
and restore its ignored lockfile with `cp contracts/baseline.lock Cargo.lock`
and `git apply contracts/experiment.patch`. The lockfile SHA-256 is
`be1b53a97ad82e5c859ebeba9be463cd0257008cc17a3d383f52c8496877268a`.
Use that workspace manifest and the two [decoder laws](rust-exits.md#decoder-integration)
as `contracts` in the example.

```python
selection = dict(packages=["scylla", "scylla-cql", "scylla-cql-core", "scylla-macros"],
                 contracts=contracts)
```

The reference run used rustc `f7d782a3be46d6bb4b9792fe69a61db389ba1769`
and Cargo `514c56dd7321eecbfdcf9b6479519cf4edfab906`. Cargo selected
`default` for `scylla` and no features for the other three packages.
The inventory counted 1,900, 252, 1,190 and 104 function bodies in package
order. Release added a second 104-body host invocation of the proc macro.
The two checked bodies both belong to the core CQL crate. The decoder
covers all 64-bit inputs. The prefix flags law covers suffix lengths zero
through eight. The stream reader and all other functions remain outside
these two claims.

| Build | Emitted instances | Dependency edges | Reachable boundary records |
| --- | ---: | ---: | ---: |
| Clean dev | 26,170 | 230,613 | 64,134 |
| Incremental dev | 26,170 | 230,613 | 64,134 |
| Clean release | 21,176 | 231,328 | 64,272 |
| Incremental release | 28,049 | 244,902 | 69,416 |

The two selected programs, contracts and witnesses matched across build
modes within each profile. Incremental release recorded more emitted
instances and open boundaries than clean release. Equal results for the
two claims therefore give no basis for substituting the full inventories.

In dev the decoder contains two MIR assertions for the shift and negation.
The prefix helper contains three for two shifts and a multiplication.
Release removes these arithmetic assertions. The exit obligations still
require legal shift counts and representable integer operations. The branch
at length eight avoids shifting by 64.

With cached dependencies, offline Cargo, two build jobs and a two-CPU
container, the clean pair took 210.84 seconds and the incremental pair
took 208.01 seconds. Times include tool identity checks, both kernels and
the independent rebuilds. The incremental time includes priming the caches.
Peak resident memory across the two runs was 490,008 KiB for the Python
process and 841,848 KiB for a child. These local measurements include
contention on the shared machine. No proof code runs in the application.

Run `python3 -m unittest tests.test_rust_profiles -v` in the pinned image.
The fixture checks a successful byte increment at 254, a counterexample at
255 in each profile, a broken debug assertion and a dev-only helper. The
tests also change default cfg selection, override release overflow checks,
swap receipts, drop the release run and compare the clean and incremental
obligations.
