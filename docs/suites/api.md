# Suite API and report contract

The public development API is exported by `cpp_contracts.suites`:

```python
Case(name, target_id, profile_id, areas,
     expected_outcome="proved", external_assumptions=())
Suite(name, required_areas, cases, progress_premises=())
run_suite(suite, source_root, compilation_database, profiles, toolchain_lock,
          output_directory, tools, **options)
```

`Case` and `Suite` are frozen dataclasses. Collections are tuples; case areas
must belong to the suite's required areas. Names and canonical target/profile
pairs must be unique. Every required area needs a positive case and the suite
needs at least one negative case. Positive outcomes are `proved` or
`conditional`; negative outcomes are `violated`. Conditional positives require
explicit external assumptions, proved positives forbid them, and negative
cases may name the exact assumptions on which their checked violation depends.
Invalid plans raise `SuiteError` before verification.

`run_suite` calls the shared full `verification.verify` once on fresh actual
source inputs. It accepts installed strategy objects through `options`; it
does not accept a stored verification report or an assessment-mode alternative.
Supplying `proof_scope` is an error. Output must be a fresh directory beneath
the original source's `build` directory. Errors from source extraction or the
shared verifier are not successful negative cases.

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
| `status` | `passed` only when every declared case passes; otherwise `incomplete` |
| `cases` | Declared case, status, reason, and available shared verification row, dependency closure and source obligations |
| `annotation_backlog` | Every non-ready shared function row, with profile, source and outcome |
| `profiles` | Every shared profile's ID, status and reason |
| `trusted_components`, `external_assumptions` | Unchanged shared report declarations |
| `progress` | Always `unproved`, with the suite's explicit proposed premises |
| `verification_artifacts` | Relative paths and SHA-256 of the retained input IR, typed contracts and shared report |

`suite.json` retains the plan. `verification/` retains the complete common
driver output, including `input-ir.json`, `input-contracts.json`, `report.json`,
generated projects and checker receipts. CLI/report consumers should retain
and expose that directory rather than replace it with the suite summary.

A case can pass only with a fresh full checked-verification result, a ready
annotation, the exact declared outcome and assumption boundary, an extracted
closure with no internal dependency used as an axiom, and checked MIR
correspondence. Positive cases additionally need every reported check, source
contract and source kernel check to succeed. Negative cases additionally need
checked concrete counterevidence. Source-theorem refusal, unsupported bodies,
timeouts and source-only assessments cannot satisfy this policy.

Suite `passed` concerns only its reviewed declared cases. It does not establish
whole-library verification or progress. Area labels do not prove that the
typed statements cover the named stateful behavior.

There is no separate unified suite CLI wrapper in this package. A CLI can call
`run_suite` with an explicit installed plan and preserve these artifacts and
statuses. The companion Seastar `highlevel-components` command instead calls
the source assessor and emits an always-unproved component summary. Its four
ready callers, four pending callback annotations, twelve retained bodies and
unexamined profiles remain component scope; synthetic consumer tests are not
suite evidence.
