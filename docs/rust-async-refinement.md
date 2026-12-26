# Rust async refinement obligations

A structural match identifies a call, branch or saved field in selected MIR.
A model proof establishes a property of the stated protocol under its
premises. Both can succeed even if Rust reaches a different terminal state
or loops forever inside a supposedly finite step.

A **conditional source guarantee** additionally needs a checked mapping
from every relevant execution of those Rust bodies to that same protocol.
It covers initialization, every reachable transition including cancellation
and cleanup, observable events, terminal outcomes and infinite executions.
Silent stretches must make well-founded progress or have an equivalent
checked argument. Concrete fairness must imply the abstract theorem's
fairness. The trigger must be reachable and every reachable state must
admit a fair continuation. An unsupported operation or missing proof leaves
the guarantee open.

## Claim policy for #136

Use a separate claim identity and external premise list for each goal.
The table defines the boundary for downstream bindings. Names of Rust
definitions, runtime contracts, state encodings and proof artifacts belong
in the consuming project. Select only premises actually used from these
categories. List concrete library contracts separately from environment
behavior, including separate delivery and scheduler premises.

| Claim | Trigger | Outcome | Allowed external premises |
| --- | --- | --- | --- |
| Capacity | A live caller waits for capacity | It acquires its permit or observes closure | Reservation and queue contracts, capacity service in queue order or closure, wake delivery, scheduling |
| Response | A live request has been submitted | Its own matching result or connection failure reaches the caller | Transport and synchronization contracts, matching arrival or failure detection, lock progress, wake delivery, scheduling |
| Repoll | A pending live waiter resolves | A racing poll sees Ready directly or an effective notification leads to a new poll of that task | Synchronization and waker contracts, lock progress, delivery, scheduling |
| Cancellation | A cancelled request owns a reservation | Safety preserves its generation until safe release or final teardown. Progress eventually retires it | Ownership and synchronization contracts, stale response exclusion. Progress also needs late delivery and lock progress or final teardown, plus required scheduling |
| Speculation | A live invocation starts with a finite budget | It returns a result or exhausts and drains the work | Timer and task-set contracts, clock advancement, attempt completion, delivery, scheduling |

Track shutdown visibility as a **supporting lemma**. A registration racing
shutdown must be visible to the scan or observe the published failure
itself. Depend on the modeled atomic and locking contracts. The driver must
prove publication, scans, failure propagation, notification and retirement
from code. A closed channel alone cannot establish retirement. A configured
caller timeout needs a distinct claim and premise list. Timer expiry can
end the caller's wait while a reservation remains owned.

## Version 1 input

`cpp_contracts.rust_frontend.refinement.make_obligations(**inputs)` returns
a JSON object with `kind = rust-async-refinement`, `schema_version = 1`,
the following inputs and a generated `obligations` table. See the
[compiled boxed-future fixture](../tests/test_rust_refinement.py) for a
complete example. Names are nonempty strings. Lists of names contain no
duplicates.

* `sources` maps names to `rust_source(bundle, unit, frame=None)`. Select
  a fresh extracted unit or inventory definition and optionally its specific
  coroutine. The record includes compiler and extractor identity, Cargo
  profile and configuration, revision and dirty flag when available, target
  ID, definition path and hash, and digests of source, dependencies, body
  and unit. The unit digest includes the contract identity.
* `operations` maps names to `{owner, binding}`. A `driver` step binds a
  source. A `library` or `environment` operation binds a premise with the
  same owner. Every selected operation must occur. At least one must be
  driver work. A driver operation cannot also name a premise.
* `premises` maps names to `{owner, statement}` for library contracts and
  environment behavior. `tools` maps trusted tool names to SHA-256 digests.
* `concrete` and `abstract` each contain a `states` list, one `initial`
  state, a `terminal` map from states to result labels, a `transitions`
  table and a `fairness` table. Encode the relevant Rust control location,
  saved values, ownership and pending observations in concrete state IDs.
  Each edge ID names `{from, to, event}` plus `operation` on concrete edges.
  A concrete null event is silent. Multiple outgoing edges permit
  nondeterminism. Only terminals have no outgoing edges. Extend terminal
  runs by fair absorbing steps when checking infinite paths.
* Each fairness name maps to a list of edge IDs. A fair infinite path
  visits an edge in every such set infinitely often. Concrete conditions
  name external premises. Abstract conditions require a projection proof.
* `abstraction` maps every concrete state to one abstract state.
* `claims` maps names to `{kind, trigger, outcome, allowed_premises}` and
  optionally `lemmas`. Trigger and outcome are nonempty lists of abstract
  state IDs. A `progress` claim requires eventual outcome after each trigger.
  A `safety` claim or supporting `lemma` requires outcome in the triggering
  state itself. Encode history-dependent predicates in the states. Split
  safety and progress even when they share a trigger. Every referenced
  lemma must be a separate claim of kind `lemma`. The premise list includes
  transitive dependencies. Split plans when different progress claims need
  different concrete fairness conditions.

The generated graph maps node IDs to `{owner, requires}`. Tool identities
and external premises are leaves. The driver owes source correspondence,
initialization, each edge simulation (even calls to a library), terminal
preservation and safety. Progress adds internal progress, fair continuation
and fairness projection. Each claim needs a reachable trigger, a model
proof and its named lemmas. The checker regenerates the graph and checks
its dependency order. Missing nodes, cycles, changed owners and undeclared
dependencies invalidate the plan.

## Version 1 result and trust boundary

Call `check_obligations(plan, sources=..., operations=..., claims=..., premises=...)`
against **independent** extraction and reviewed policy. Reusing the plan
as policy defeats substitution checks. A proof consumer's derivation
function must independently select the compiler inputs and operation
owners, rederive the concrete relation, and supply reviewed protocols,
claims, premise definitions, fairness predicates and tool identities.
Never reconstruct these from the submitted plan or from cached receipts.
A digest detects changes. It cannot establish that a premise is true or
that a selected event faithfully describes the Rust operation.

The JSON result has `kind = rust-async-obligations`, `schema_version = 1`
and `guarantee_level = obligations-only`. Status `unsupported` indicates bad
input or a selection mismatch. Status `unproved` indicates a rejected
dependency graph. Both give a reason. Status `complete` means only that
the graph is well formed. It lists open driver obligations and per-claim
goals, premises and unproved statuses. **Every plan has `passed = false`
and `source_correspondence = unproved`.** The plan fingerprint covers the
verifier bytes and full input including dependencies. Each claim's
fingerprint also binds its name. Changes anywhere in a shared plan
conservatively invalidate all its claims.

Trust the selected rustc frontend and MIR extraction, the explicitly
modeled library and memory rules, and the tools that generate and check
the correspondence and theorem evidence. Record Rattle correspondence
separately from both AnTT kernel checks. Keep execution tests separate
from proofs. This scope stops at selected source and compiler MIR. It
provides no executable preservation, whole-program coverage or wall-clock
bound.
