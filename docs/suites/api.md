# Suite API and report contract

The public development API is exported by `cpp_contracts.suites`:

```python
CORE_SEASTAR_AREAS = (
    "gate-closure-accounting",
    "semaphore-accounting",
    "cancellation",
    "future-completion",
    "cleanup",
    "coroutine-lifetimes",
    "shard-ownership",
)
PROGRESS_OBLIGATIONS = (
    "eventual-completion",
    "cancellation-termination",
    "continuation-dispatch",
)

Case(name, target_id, profile_id, areas,
     expected_outcome="proved", external_assumptions=())
Suite(name, required_areas, cases, progress_premises=(),
      require_negative_per_area=False)
validate_core_seastar_suite(suite)
validate_suite_provenance(report)
invalidated_cases(previous_report, current_report)
run_suite(suite, source_root, compilation_database, profiles, toolchain_lock,
          output_directory, tools, *, differential_traces=None, **options)
```

`Case` and `Suite` are frozen dataclasses. Collections are immutable tuples of
non-empty, non-whitespace strings; `target_id` must be a canonical C++ identity
(`clang:<64 lowercase hex>`). Case areas must belong to the suite's required
areas. Names, progress premises, external assumptions, and canonical
target/profile pairs must be unique. Every required area needs a positive case
and the suite needs at least one negative case; setting
`require_negative_per_area=True` requires a negative regression fixture in every
required area. `validate_core_seastar_suite(suite)` enforces that all seven
`CORE_SEASTAR_AREAS` are declared and have both positive and negative fixtures.
Positive outcomes are `proved` or `conditional`; negative outcomes are
`violated`. Conditional positives require explicit external assumptions, proved
positives forbid them, and negative cases may name the exact assumptions on
which their checked violation depends. Invalid plans raise `SuiteError` before
verification.

`run_suite` calls the shared full `verification.verify` once on fresh actual
source inputs. It accepts installed strategy objects through `options` and
optional validated supplemental `differential_traces`; it does not accept a
stored verification report or an assessment-mode alternative. Supplying
`proof_scope` is an error. Output must be a fresh directory beneath the original
source's `build` directory. Errors from source extraction or the shared verifier
are not successful negative cases.

Lifetime options retain their shared meanings. `selected_definitions` selects
actual supporting bodies; `native_lifecycle_owners` identifies genuine selected
native lifecycle owners. The same installed `LifetimeEvidence` instance must
belong to the strategy and be passed as `source_evidence`. `checked_targets`
selects proof dispatch over the complete fresh input report; it cannot remove
unselected source, contracts, dependencies or profile rows. Evidence validation,
initial/final capture history and strict input equality remain the common
verifier's responsibility. The suite adds no producer or semantic adapter.

## Returned report and artifacts

The return value and `report.json` have `schema_version: 1` and
`kind: "source-proof-suite"`. They retain:

| Field | Meaning |
| --- | --- |
| `suite`, `suite_fingerprint` | Dataclass plan and its digest |
| `suite_implementation` | SHA-256 of each suite implementation Python file |
| `inputs_fingerprint` | Shared verifier digest of retained IR and typed contracts |
| `status` | `passed` only when every declared case passes; otherwise `incomplete` |
| `cases` | Declared case, status, exact reason, source location, provenance binding, transitive dependency audit, dependency closure, source obligations, and shared verification row |
| `area_coverage` | Per-declared-area counts of passing/total positive and negative cases |
| `core_seastar_coverage` | Explicit coverage against all seven `CORE_SEASTAR_AREAS` (`covered_areas`, `missing_positive_areas`, `missing_negative_areas`, `complete`) |
| `annotation_backlog`, `backlog_summary` | Every non-ready shared function row plus counts and `whole_library_status` |
| `incomplete_dependencies`, `dependency_summary` | Every function across all examined profiles with incomplete/unsupported/axiom dependencies or non-extracted closure |
| `profiles` | Every shared profile's ID, status and reason |
| `trusted_components`, `external_assumptions` | Unchanged shared report declarations |
| `progress` | Always `status: "unproved"` and `discharged_by_safety_suite: false`, listing `PROGRESS_OBLIGATIONS` and the suite's explicit proposed premises |
| `differential_traces` | Strictly supplemental (`certifies_correspondence: false`, `proof_status: "unproved"`) trace summary and any observed discrepancies |
| `verification_artifacts` | Relative paths and SHA-256 of the retained input IR, typed contracts and shared report |

`suite.json` retains the plan. `verification/` retains the complete common
driver output, including `input-ir.json`, `input-contracts.json`, `report.json`,
generated projects and checker receipts. CLI/report consumers should retain
and expose that directory rather than replace it with the suite summary.

Case and summary audits share one definition index per audited profile during
selection. Each audit traverses dependencies independently. Supporting bodies
can resolve dependencies, but only profile functions qualify as case targets.
Each new selection builds its indexes from the fresh retained IR.

A case can pass only with:

- a fresh full `checked-verification` result whose `inputs_fingerprint` matches
  the retained `input-ir.json` and `input-contracts.json`;
- a freshly extracted IR profile (`status == "extracted"`) and checked
  verification profile (`status == "checked"`);
- a ready annotation, valid canonical source location, clean source revision
  (`source_dirty == false`), non-empty source-located obligations, and matching
  IR/contract/binding provenance fingerprints (including toolchain, proof tools,
  extractor, backend, and strategy);
- the exact declared outcome and external assumption boundary;
- an extracted function body and transitive dependency closure across functions,
  supporting definitions, and native supporting definitions with no incomplete,
  unsupported, missing, or `used_as_axiom` dependency;
- checked IR-to-Rattle MIR correspondence and checked `backend_action_graph`
  receipts, with zero `tool-error` checks.

Positive cases additionally need every reported check, `source_contract`, and
`source_contract_kernel` to succeed, with no contradictory checked
counterevidence. Negative cases additionally need source-contract or kernel
refusal (rejecting contradictory all-checked source/kernel claims) and checked
concrete counterevidence with explicit `arguments`, AnTT `elaboration`, and
both-kernel (`kernels`) receipts. Source-theorem refusal alone, unsupported
bodies, timeouts, tool errors, dirty trees, and source-only assessments cannot
satisfy this policy.

## Provenance validation and invalidation

`validate_suite_provenance(report)` checks that `suite_fingerprint`,
`progress` separation, clean revision metadata, source obligations, and every
passed case's `case_provenance_fingerprint` remain intact.

`invalidated_cases(previous_report, current_report)` compares two validated
suite reports and attributes exact invalidation causes per case and at the suite
level when any of source, contract, type contracts, dependencies, IR/model,
profile, source revision, toolchain, proof tools, extractor, backend, strategy,
external assumptions, case definition, suite plan, or suite implementation
changes.

Suite `passed` concerns only its reviewed declared cases. It does not establish
whole-library verification, `core_seastar_coverage.complete`, or progress. Area
labels do not prove that the typed statements cover the named stateful behavior.

There is no separate unified suite CLI wrapper in this package. `verify --suite`
calls `run_suite` with an explicit installed plan and preserves these artifacts
and statuses. The companion Seastar `highlevel-components` command instead calls
the source assessor and emits an always-unproved component summary. Its four
ready callers, four pending callback annotations, twelve retained bodies and
unexamined profiles remain component scope; synthetic consumer tests are not
suite evidence.

## Cargo safety suites

Run `cargo contracts inventory` on the package and feature selection of
interest. Use the `target_id` and profile ID for each compiler-selected
definition. The Rust runner uses the same immutable `Case` and `Suite`
types as C++ and validates them with `suite.validate(language="rust")`.
C++ suites still reject Rust IDs and vice versa.

For a clean Cargo workspace, pass `--suite plan.json --counterexamples
witnesses.json` to `cargo contracts verify` with the normal verifier
arguments. Use one package and profile per invocation. Supply the same suite
plan fields as the C++ command, with `rustc:` IDs and Cargo profiles such
as `rust-dev`. The witness file maps each negative target ID to its concrete
argument array. Include exactly one entry per negative case. Each area needs
a positive case. Set `require_negative_per_area` to true for production
suites. The suite owns selection and requires fresh full verification.
Do not combine this flag with source-component mode or an evidence store.

The Python entry point is `cpp_contracts.suites.rust.run_rust_suite`.
Pass a suite, workspace manifest, toolchain lock, fresh output directory
under the workspace's `build/`, concrete `ProofTools`, a `counterexamples`
mapping and the Cargo extraction options. Its `report.json` retains each
case's expectation, actual outcome, binding, proof stages and counterevidence.
The adjacent `inventory.json` retains the selected definition inventory,
including pending and unsupported definitions outside the cases. Generated
AnTT and Rattle inputs and logs are under `verification/`. Proof projects
share a temporary Bazel cache only within this invocation.

A passing suite can contain expected checked violations. It establishes the
declared safety cases only. The shared verification report preserves the
violations, and unexamined profiles and progress obligations remain open.

### Rust suite workspaces

For each fresh Rust suite the verifier constructs a temporary Bazel workspace
and puts each generated project in a package named by its full proof binding
fingerprint. Only dependencies in the same invocation can share build
outputs. Input snapshots cover the original project and the workspace copy.
The action graph must select exactly the verdict and output path for that
package. The executable, theorem and verdict are copied out and hashed
before the workspace is removed. Standalone checks still select the root
package. A source-only check never supplies a full suite verdict.
