# Behavioral expectations

An expectation describes behavior that an independently reviewed contract must guarantee. A passing source check alone cannot authorize a release. Both `contracts gate` and the gate inside `contracts cpp verify` check the live inventory, the integration baseline and all named profiles. The report preserves the earlier checks in `source_verdict`. Use the final verdict and exit code for release decisions.

## Target inputs

Store the inventory in `contracts/expectations.json` in the target repository. Set `repository` to its GitHub owner and repository name separated by a slash. Each entry of the nonempty `expectations` array has the following fields.

| Field | Meaning |
| --- | --- |
| `id`, `behavior` | Unique stable identifier and human-readable requirement |
| `profiles` | Nonempty list of applicable profile IDs from `contracts.toml` |
| `evidence` | Nonempty list of repository-relative files supporting the requirement independently of the implementation and sidecar |
| `assumptions`, `trigger`, `property` | Boolean expressions in the contract language. Assumptions form a conjunction. The trigger selects the required domain. |
| `exclusions` | Human-reviewed scope limitations. They do not add logical premises. |
| `binding` | Function or transition scope as described below |
| `require_executable` | Block release until executable preservation is established when true. |

For a `function` binding, supply `kind`, `source`, `sidecar` and `target_id`. Use the exact source path and definition binding of a ready sidecar target. Keep scalar sidecars and project flags in the reviewed checkout. External contract overlays cannot establish this binding. The verifier resolves the configured compile database entry when present. Otherwise it applies the C++ project's common and mode flags when configured. It extracts the definition with Clang and lowers a fresh CFG. The supported fragment covers acyclic scalar functions with a normal result. Parameters must retain their entry values and cannot use the reserved name `result`. The internal gate uses the same per-profile compile databases as the enclosing verification run. The verifier rejects unsupported effects, ambiguous definitions and missing profiles.

For a `transition` binding, supply `kind`, `variables` mapping names to `bool` or `integer`, `operations` and `fairness`. Validation searches for concrete valuations that satisfy and falsify the observation under the assumptions, fairness predicates and trigger. Failure to find either witness within the search budget blocks validation. These valuations describe the specification alone. Transition correspondence, temporal progress and executable preservation remain unsupported in the expectation gate. A requested proof of any of them blocks release.

When running `contracts gate` on saved reports, supply the original `--compile-commands` file or `--cmake-build-dir` tree if the database is outside the configured profile path. For scalar checks the gate verifies the database digest from each source report before and after assessment.

### Binding operations to C++ definitions

A transition may supply an `implementation` with a project-relative `source`,
its `sidecar`, the qualified `record` name and a `methods` map keyed by every
operation. Each entry identifies one ready sidecar `target_id`, the exact
Clang mangled `symbol` and the method type `signature` as spelled by Clang.
All three are reviewed inputs. Use this for definitions inside the record
or nested records in a self-contained header. Other forms remain unsupported.

The verifier parses the header under each profile's project flags and checks
the file, qualified declaration, location, type and symbol. The receipt retains
the ordered AST, dependency digest and source digest. Neither an AST match nor
a changed digest establishes a relation between pre-state and post-state.
Missing transition semantics continue to block release.

## Discover assertions in a test build

Use a test translation unit and its actual build database. This also works
on an older checkout without a manifest, sidecars or a contracts configuration.

```sh
contracts expectations discover --test-source tests/check.cpp \
  --compilation-database build/compile_commands.json > /tmp/assertions.json
contracts expectations discover --test-source tests/check.cpp \
  --compilation-database build/compile_commands.json --replay /tmp/assertions.json
```

Choose one compilation command per test file. Run each configuration
separately. Keep the report outside the checkout so the Git status stays
stable. For historical comparisons, check out each revision separately
and generate its own database. Compare the recorded invocations and
locations and retain disagreements for human review.

Discovery pairs a macro expansion in the selected file with its resolved
call in the Clang AST. It recognizes glibc `__assert_fail` and the Boost.Test
`report_assertion` and `check_frwd` functions from system headers. An assertion
disabled by the build, a different framework or a call in an included file
can leave the list empty. A wrapper can represent several calls at one site.

Each lead includes the source span, invocation, resolved function identities
and a revision digest. Replay checks a fresh extraction, including compiler
identity, arguments, dependency digest, database and Git provenance when
available. The leads describe test intent only. Review the setup, trigger
and observed outcome before proposing a property. Discovery confers no
reachability, approval, mutation detection or release credit.

## Review and acceptance

1. Run `contracts expectations inventory` to inspect each entry and its review digest. Discovery scans independently attributed, RFC and regression postconditions separately from the manifest. Matching source, sidecar and binding IDs identify review leads. Inferred clauses earn no discovery credit.
2. Run `contracts expectations validate` and `contracts expectations prove` to inspect witnesses, domain inclusion, contract implication and implementation proofs. A candidate can be checked before merge.
3. Submit the inventory and evidence in a target-repository PR. An authorized human other than the author must approve the reviewed head. Preserve the reviewed and merge Git objects in the CI clone.
4. Trusted integration supplies an absolute path outside the checkout in `CONTRACTS_EXPECTATION_BASELINE`. Protect both this environment variable and the file from changes by the candidate. The file is JSON with `repository`, `authorized_reviewers` (GitHub logins) and `accepted` (an object keyed by expectation ID). Each record contains numeric `pull_request` and `review_id`, the inventory review digest as `digest`, full `reviewed_commit` and `merge_commit` SHAs, `author`, `reviewer`, `reviewer_type` set to `User` and `state` set to `APPROVED`.
5. Run `contracts expectations approvals` with Git and an authenticated `gh` on PATH. The verifier checks the merged PR, effective review, merge ancestry, profile definitions, manifest entry and evidence bytes. Changes to semantics, scope, evidence or retirement need a new review and trusted baseline update. Implementation edits trigger fresh extraction.
6. Run `contracts expectations verify` for approval, proofs and mandatory controls together. CI must also run the complete coverage gate.

## Evidence and replay

For a scalar function the verifier seeks concrete witnesses for the triggered assumptions, contract consistency and a violation of the observation without the contract. It separately proves that the triggered domain implies the contract preconditions and that the postconditions imply the observation. The implication treats the result as an independent symbolic variable. The implementation must satisfy the contract on its own domain. Both AnTT kernels check the generated propositions with zero axioms and holes.

Run `contracts expectations mutate --all-profiles`. No edit files or
mutation lists are accepted. The verifier selects expressions from the live
Clang definition. For supported scalar code it proves the baseline, applies
each edit in a temporary filesystem overlay and rechecks the same property.
A replayable counterexample earns detection credit. Provably equivalent edits
are recorded separately. Survivors, invalid edits, inconclusive results,
unsupported sites and an empty inventory leave gaps. Transition methods
without a checked baseline report candidate edits as unsupported.
The mutate stage additionally compiles each distinct transition edit once
per profile and records the changed source digest and fresh AST digest or
compiler diagnostic. The release gate leaves unproved transitions blocked
without repeating those diagnostic compilations.

Use `--format table` to inspect the operators, offsets, outcomes and reasons.
Save the default JSON and supply it via `--replay` with the same arguments to
regenerate the inventory and all receipts from current inputs.

Completed assessments write JSON. Invalid input and replay mismatches produce diagnostics on standard error and exit with code 2. Replay repeats the same stage with live inputs and compares the complete result.

```sh
contracts expectations validate > validation.json
contracts expectations validate --replay validation.json
```

Exit code 0 means the requested stage passed. Exit code 1 indicates incomplete coverage or a failed obligation. Exit code 2 indicates malformed inputs, integrity errors or a replay mismatch. A successful replay of a blocked assessment preserves exit code 1.

### Checking fairness premises

For transition expectations, the prove, mutate and verify stages check finite protocol models supplied among the reviewed JSON evidence. They report reachable states and edges separately from the response checks. After a passing baseline, the verifier removes one service from one response at a time. The remaining services and the transition graph stay fixed. Inspect the recorded trace for each model counterexample. Redundant or inconclusive controls leave gaps. Model results cannot satisfy source mutation or implementation proof requirements.

### Boolean predicates in Rust

Use a `rust-boolean` binding with `source`, `qualified_name`, ordered
`parameters` and a `targets` map from every requested profile to its full
`rustc:` target ID from joint library verification. Approval covers the
inline contract and source file, the binding and the independent evidence.
The checker requires the actual source bytes at the compiler span. It accepts
a pure expression with a Boolean result and at most ten inputs. Up to four
inputs may be integers of one fixed-width Rust type (8, 16, 32 or 64 bits,
signed or unsigned). The remaining inputs must be Boolean. The body, contract,
assumptions, trigger and property may compare integer inputs directly with
one another or with zero. Calls, projections, arithmetic, comparisons with
nonzero constants, machine casts and remapped source are outside this fragment.

The checker pairs every Boolean assignment with every ordering of the integer
inputs, including ties. Each integer in a row is the rank of its value among
the distinct values in that row, starting at zero. The receipt names these
inputs in `integer_rank_parameters`. If any clause or the implementation
compares with zero, `zero_anchored` is true. The checker includes zero in
the ordered values and subtracts its rank from every input rank. Unsigned
inputs cannot precede zero. Every retained ordering occurs in the original
type, and replacing values by their ranks preserves every allowed comparison.
Boolean operators and branches preserve that equivalence. Two integers and
one Boolean therefore require six rows when the integers are compared only
with each other, even for 64-bit inputs.

Pass `--rust-coverage build/coverage.json` to `contracts expectations` for
validation, proofs and controls. Each run rebuilds the libraries and requires
the checked definition from the live dual-kernel run. At release use
`contracts gate --rust-coverage build/coverage.json --rust-library-proofs build/proofs`.
An imported profile report cannot supply this evidence.

The checker enumerates every input class under the assumptions and trigger. It
checks that the preconditions hold, the extracted body satisfies the
postconditions, and every result permitted by the postconditions satisfies
the required observation. Mutate and verify also flip the output on each
triggered truth-table row independently. A surviving change blocks release.
These controls cover the finite input and output relation. They do not
exercise source edits, side effects, progress or machine code.

### Transition control flow

Each selected C++ method carries its live Clang tree and a control-flow graph
under `methods.<operation>.flow`. The graph records the entry block, source
ranges, branch successors, assignments and terminal exits. The digest binds
the graph to the selected method, source bytes, effective flags, compiler,
sidecar and dependency closure. A successfully compiled transition edit gets
its own graph from the overlay.

The frontend resolves accesses through the declaration ID of a field on the
current receiver. It can lower directly initialized Boolean fields, pure
Boolean guards, writes and returns in argument-free nonthrowing methods.
An opaque edge records where extraction stopped understanding the operation.
Its continuation gives the lexical successor only. A missing return, throw,
unmodeled lifetime, call or other unsupported effect prevents complete
correspondence. A graph or a changed digest alone earns no proof credit.

### Checked receiver safety

A finite receiver proof starts with a default-constructed object and follows
serial calls to its reviewed methods within each method's contract domain.
This scope excludes arbitrary external field writes, concurrent access,
aggregate initialization with different values and external lifetime effects.
It supports at most six Boolean fields, eight methods and 512 conditions per
proof. All nonimplicit methods must be present. An omitted declaration,
unsupported path or exhausted budget blocks credit.

Each field `x` contributes Boolean variables `x` and `next_x`. The method
result is `returned`. The trigger, assumptions, preconditions and invariants
use only the pre-state. Require sidecar clauses for postconditions, an
explicit frame (`modifies nothing` or one field per clause), `throws false`
and a shared invariant. Conjoin the declared invariants across methods.
Fields outside the frame must remain unchanged. The verifier checks the
initial invariant, explores the reachable states to closure, and requires a
reachable trigger for each operation. It checks the implementation, domain,
contract implication and invariant preservation separately. An alternate
observation at a reachable pre-state must violate the property.

The profile receipt stores each predecessor, path, pre-state, post-state,
return value and the corresponding verification conditions. Both kernels
check the obligations. For each isolated edit the verifier rebinds shifted
sibling declarations and recomputes reachability from the changed graphs.
A detection includes the refuted original condition and the kernel proof
of its negation on the violating path. An edit that satisfies the property
can survive even when it changes behavior. The mutation and release stages
both retain that gap. Temporal claims and unmodeled ownership effects still
require separate proofs.

For conditional responses, a model control must challenge each declared
fairness premise on the same response, retaining exactly the others. The
baseline must pass and each omission must produce a model counterexample.
These controls do not establish source-level progress.

### Equivalent receiver edits

If a checked edit satisfies the property, compare both executions from the
common initial state. For every reachable state, run each enabled operation,
including calls outside the trigger. Keep the temporary writes and outputs
of the two paths separate. A difference in a returned value or any field
leaves a survivor with a trace to the first difference.

When the reachable set closes with no differences, both kernels must also
prove the paired paths give identical outputs and next states. Only then
does the edit count as equivalent. It stays visible in the inventory and
contributes to neither detections nor the required mutation count.

### Object effects

Each transition flow includes an `effects` program for the selected entry
and the definitions it calls in the same record or a nested record. The
extractor uses Clang declaration identities to resolve calls, fields,
initializers, parameters and local references. The receipt keeps qualified
field names, ABI symbols, source offsets and typed expression trees. It
records unresolved external calls separately. Neither these trees nor a
difference between their digests establishes a behavioral violation.

An implementation may reference a reviewed `resource_model` file listed in
the expectation's evidence. In this mode the verifier also appends a
declaration probe to an isolated Clang overlay. It recognizes standard
move and exchange calls only when their resolved template declarations
match the global standard library in that translation unit. The source
digest covers the actual file or isolated edit. The compilation identity
also binds the probe and included files. Missing semantic support for a
resource model leaves the expectation unproved.

### Conditional proofs for counted resources

A reviewed resource model can describe a serial client of one unsigned
64-bit counter, one optional completion object and handles that point to
that resource. The model is a supplementary component contract. Its
requires and ensures expressions are checked against the implementation
and the expectation separately. The model pins the entire adjacent
sidecar by SHA-256. This proof concerns the projected contract. It does
not discharge unrelated clauses or establish the behavior of external
library code.

Select the resource and owner by qualified type, the pointer, counter and
optional by qualified field, and setup operations by their full method
bindings. Declare initialization, direct acquisition, acquisition through
a handle constructor and sealing. The operation map uses the same method
bindings as the inventory. Its roles distinguish a Boolean attempt, a
throwing admission, direct and optional factories, a retaining copy, a
transfer, release, a matching decrement and a single seal. Roles specify
the valid caller state and argument types. The extracted program determines
what actually happens on each path.

The caller excludes overflow, unmatched decrements and repeated sealing.
A live handle owns one unit and implies a positive count. A transfer
uses a fresh destination. Declare all assumptions, including serial use,
the exception provider, observer-only bookkeeping and completion semantics.
The verifier resolves the standard move, exchange, optional construction,
null sentinel and rethrow declarations in the same translation unit.
Unsupported effects on executed paths block proof. Calls on the reviewed
observer fields and the completion object are explicit conditional
boundaries. No external library implementation earns credit from these
assumptions.

The input observations are `count`, `closed`, `live`, `attempting`, `closing`
and `matching`. The last three describe the current call. Outputs are
`next_count`, `next_closed`, `next_live`, `peer_live`, `ready` and `admitted`.
The verifier separates zero, one, two, the remaining interior counts and
the largest representable value. It keeps the count symbolic throughout
each interval and checks each zero test and intermediate update. It also
checks conservation of units, completion readiness, the component contract,
domain coverage and implication. Each operation needs a reachable trigger.
A witness starts with the actual constructor and executes the required
calls. The witness search uses up to two outstanding units. A missing
witness blocks the proof, even when the universal conditions hold.

Every condition retains its original inputs, goal and path. Within a
proof, identical quantified propositions share a theorem. The receipt
maps every condition to its theorem and binds the complete condition list
to the freshly compiled programs and kernel batches. For a refutation the
edited program must also reach the observation. An incomplete classification
cannot establish equivalence.

### Conditional completion

For a counted resource, the optional `response` entry names two distinct
Boolean fairness variables, an eventual completion observation, a protocol
file and a response claim. The trigger is `closed`. The only supported
extra assumption is the nonnegative count bound. The implementation must
include every operation in the reviewed projection. The protocol must
produce a counterexample for the named response when each service is
removed independently. These are model checks.

The source proof checks the seal step and every subsequent operation.
A closed resource stays closed. A zero count implies readiness. Only
retention can increase the count and each matching release strictly
decreases it. These are obligations on fresh program paths and on the
projected contracts. The receipt records each step goal.

The progress theorem quantifies over traces of arbitrary duration starting
at a closed observation. Finitely many additional copies give a time after
which the count cannot increase. Eventual return of every registration
supplies a future matching release whenever the count is positive.
Induction on the count at that time produces a time with a ready result.
The proof permits arbitrary finite waits and gives no deadline. Its kernel
receipt binds the checked step receipts and service mapping. A changed
step alone cannot establish a temporal counterexample.

### Mutation proof receipts

For one counted-resource expectation in one profile, `mutation_proof`
contains a table of named conditions and the kernel batches that check
them. Each edited result maps `kernel_conditions` into this table in path
order. The parallel `paths` list records the original VC identifier and
block path. The table stores one representative per identical named
proposition. The individual result binds its complete ordered conditions
and the campaign binds every observation, including the edited source
digest. Replay rebuilds the entire mapping from current compiler output.

A detected result includes the original refutation and the freshly
extracted edited programs. The certified conditions prove the concrete
prefix and the negated observation at its reached input. One such path
suffices for refutation. Equivalence requires the entire supported domain.
An unsupported path precludes equivalence even when other inputs agree.

For a response counterexample, a ranking failure alone is insufficient.
The verifier can certify a fair infinite wait after sealing an empty
resource or consuming the last unit. The edited source must reach a closed
state with a pending handle, count zero and no remaining owner. The caller
can then idle forever. Idle steps preserve the observed state, so the
suffix has no copies or outstanding release obligations and never becomes
ready. The receipt binds this separate temporal theorem to the edited
path and its terminal state. Other changed steps remain unsupported
unless they have a separate proof.
