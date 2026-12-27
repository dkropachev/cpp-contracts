# Replaying Rust workspace proofs

[Issue #186](https://github.com/dkropachev/cpp-contracts/issues/186) checks
whether an independent run over a selected workspace can reproduce a retained
result. The caller supplies the current source, contracts, tools and any
trusted progress adapters on both runs. The verifier never runs code from a
retained package. Only the selected claims can pass. Every result keeps
`whole_driver: unproved` and `executable_preservation: not-claimed`.

## Run a comparison

Use the [profile setup](rust-profiles.md#run-and-replay) with the pinned proof
image and Rust toolchain. Keep the workspace path fixed. Choose fresh output
directories outside versioned source or under an ignored `build/` directory.

```python
from cpp_contracts.verification.replay import verify_replay, workspace_coverage
from tests.test_rust_source_proofs import TOOLS

def run(output, prior=None):
    return verify_replay(
        manifest, "environment/toolchain.lock.json", output, TOOLS,
        retained=prior, environment=["CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_RELEASE_DEBUG"],
        **selection,
    )

cold = run("build/cold")
warm = run("build/warm", "build/cold")
assert cold["passed"] and warm["passed"] and warm["equivalent"]
inventory = workspace_coverage("build/warm")
```

The selection takes `packages`, `contracts`, optional `features` and
`no_default_features`. Pass `refute=True` to replay a supplied
[counterexample](rust-exits.md). Confirming the same counterexample gives
`equivalent: true`, `status: violated` and `passed: false`.
Supply library summaries as a name-to-path map in `summaries`. List
environment variables that influence a build script or external premise
in `environment`. Only their digests are recorded. Undeclared external
inputs and the correctness of the compiler and source adapters remain
trusted. Keep the lockfile, source checkout, adapter context, summary files
and environment available to reproduce the run.

Both runs use `CARGO_INCREMENTAL=1`. Cold starts with an empty target.
Warm primes a private Cargo target from the current source and forces the
wrapper to observe the selected crates again while preserving rustc's cache.
Both runs generate fresh obligations, elaborate them, invoke the `new` and
`proved` kernels, then re-extract each profile from another empty target.
Changing the incremental flag can change the emitted instance graph in
[release](rust-profiles.md#four-package-exercise). Comparing those builds
by count alone would miss changed dependencies. Use `compare_coverage` on
two profile-pair directories to inspect their counts and manifest digests.

## Evidence and invalidation

* `inputs.json` binds the request, toolchain lock, verifier implementation,
  adapters, library summaries and declared environment.
* `profiles/` holds both [build manifests and certificates](rust-profiles.md).
  These include the Cargo unit graph, rustc arguments, compiled dependencies,
  source locations, macro expansions, definition and instance edges, MIR
  obligations, generated projects, logs and per-claim witnesses.
* `progress/` is optional. Pass `progress={"request": (derive, context)}`,
  where `derive(manifest_path)` returns the inputs expected by
  `verify_nested` and `context` lists additional adapter input paths.
  The adapter re-extracts its own source. Its compiler, frontend binary,
  workspace source set, cfg, profile and target must match a selected build.
  An adapter for dev only provides dev evidence. Successful transfer is
  conditional on the explicit fairness and service premises. The package
  preserves traces from omitting each justice condition. A concrete fair
  cycle found before transfer is a diagnostic with no kernel theorem.
* `replay.json` records outcomes, costs, file digests and the dependency
  graph. Compare `changes.changed` with `changes.affected`. The latter
  follows callers in both old and new graphs, including removed edges and
  cycles. A profile certificate covers a group of claims. Any changed
  helper or macro in that inventory invalidates the entire group. No proof
  result is skipped on the strength of a retained digest.

A moved package can be checked in its new location. Receipt paths must still
agree with the recorded project and each log must match its own digest.
Replaying an old package against changed inputs fails equivalence even if
the new claims succeed in isolation. Missing or corrupt evidence, a missing
claim or either failed kernel blocks success. Inspect `outcomes` and the
individual reports for the independent results.

`workspace_coverage` exports the retained inventories for
`evaluate_coverage_gate(coverage_manifest=inventory)`. Supply the selected
progress names via `progress` when present. This is a coverage input only.
The gate still needs complete independent
[proof bundles](incremental-verification.md) and all other required evidence.

## Four-package measurement

Use the [four-package checkout and selection](rust-profiles.md#four-package-exercise)
with its ignored Cargo lock restored. The local offline run used one proof
worker, two Cargo jobs, cached dependencies, and zero dev and release debug
info. Run each case in a new Python process. For the no-op case touch
`scylla-cql-core/src/frame/types.rs`. For the edit in a disposable checkout,
spell both `0xffu64` operands in the body of `vint_flags` as `255u64`.
Compare both primed cases to the unchanged cold package.

| Run | Wall seconds | Python peak KiB | Largest child KiB | Comparison |
| --- | ---: | ---: | ---: | --- |
| Cold | 114.47 | 416,224 | 828,632 | Baseline |
| Warm after touch | 141.37 | 419,540 | 822,040 | Identical |
| Warm after helper edit | 142.98 | 419,512 | 821,852 | Both groups invalidated |

All three runs rechecked both decoder laws in each profile. The edit
preserved the results and the counts of 230,613 dev and 244,902 release
edges while changing the manifests. The warm times include priming the
compiler cache. Peak RSS is a process-lifetime high-water mark on Linux.
Times vary with contention on the shared host.

Run `python3 -m unittest tests.test_rust_replay -v` in the pinned image.
The Rust workflow retains fixture source and replay packages, excluding
private proof caches. Tests include late source mutation, changed feature,
contract and toolchain selection, helper and macro edits, failed checks,
receipt substitution, omitted dependencies, changed fairness and a lost wake.
