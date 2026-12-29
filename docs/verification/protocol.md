# Checking protocol contracts

Run these examples from the repository root.

```sh
contracts protocol examples/protocol/callback.json
contracts protocol examples/protocol/drain.json
contracts protocol examples/protocol/worklist.json
cargo contracts protocol examples/protocol/request.json
```

To include models in the ordinary project check, repeat `--protocol` for
each file. Explicit models run even with a changed-file filter. Without this
flag the command does no protocol work. Failures appear in the usual
diagnostics, including SARIF. The JSON report retains full model findings
under `protocols` and keeps the source proof status separate.

```sh
contracts check --protocol examples/protocol/callback.json --protocol examples/protocol/drain.json --format json
```

The Rust entry point is `contracts_verify::protocol::check_protocol`. The CLI reads
a regular JSON file relative to `--root` and writes JSON to stdout. Exit 0 means
all model checks passed. Exit 1 reports a violation or an unsupported check.
Exit 2 identifies malformed input, a dependency cycle or a tool error.

The report binds the normalized model by SHA-256. Each successful finding is
conditional on the supplied model. The report preserves external assumptions
and carries `scope: "model-only"`. To use a result for production code, an
adapter must establish the initial states, completeness of transitions and
correspondence with the implementation in each selected build. These checks
cannot grant source or executable coverage.

## Comparing implementations with the model

Use a build manifest to compare a pure state machine with the model. These
commands compile trusted project sources on the host with the standard
`contracts-exec` x86-64 Linux profiles. No application code is run by the
evaluator. Without either build option the checker reads only the model.

```sh
contracts protocol examples/protocol/drain-build.json --build
contracts check --protocol-build examples/protocol/drain-build.json --format json
```

[drain-build.json](../../examples/protocol/drain-build.json) checks the same
model against [C++](../../examples/protocol/drain.cpp) and
[Rust](../../examples/protocol/drain.rs). Paths are relative to `--root`.
Each entry names the source, language, profile and two externally defined
functions with the C calling convention.

* `initial() -> u32` returns the initial state index.
* `step(state: u32, input: u32) -> u32` returns the destination index.
  Returning `u32::MAX` disables that input. A wait that can happen and
  leave the state unchanged must return the state index.

The manifest's `events` array maps each numeric input to an event name.
Repeat a name to model different choices with the same visible label. The
checker evaluates every state and input, including terminals and unreachable
states. It compares the resulting set of labeled edges in both directions.
Any missing edge, unexpected destination or incorrect initial state fails.
For example, change the Rust `(1, 1)` arm to return `1`. The command reports
an unexpected self-loop in the Rust implementation.

The build report records the model digest, input mapping, compiler identity,
flags, symbols, source and emitted IR digests. `scope` is
`model-and-llvm-transitions`. The `claims` results still concern the model.
Each `builds` result concerns correspondence for one compilation. An overall
pass requires both. Checks always recompile and do not reuse these summaries
as proof receipts.

The evaluator handles acyclic paths with integer operations up to 64 bits,
branches, switches, phi nodes, selects and direct local 32-bit stack slots.
Calls, external memory, revisited blocks, unsupported instructions on the
chosen path and detected poison leave the comparison unsupported. The
checker trusts well-formed compiler output and its parser. The result assumes
defined source behavior, the declared input alphabet and faithful integration
of the selected functions. It does not establish scheduling, time costs,
linkage or final machine behavior. For a library such as Seastar, use the
same pure transition function in the production code and verify separately
that the caller supplies every relevant event, including cancellation, and
implements the effects. A standalone imitation only checks the imitation.

Each manifest permits up to 32 implementations and 100,000 state/input
pairs. Each source/profile combination compiles once per manifest. Each
implementation gets a budget of two million evaluated instructions and
switch/phi entries, shared across all inputs. These limits bound evaluation.
Compiler resource limits remain the responsibility of the build environment.

## States and services

Each entry in `states` names a state. Its zero-based index identifies it in
`initial`, `terminal`, transitions and claims. The report lists unreachable states.
All triggers, targets, fault sites and service events must be reachable.
Forbidden states may be unreachable. Every reachable nonterminal state
needs an outgoing edge. The checker adds an absorbing
step to each terminal. Include explicit wait loops wherever an operation can
stall. An omitted wait can make an invalid implementation appear live.

A service promises weak fairness for a set of events. If some event in that
set remains continuously enabled, one must eventually occur. Give distinct
events to distinct waiters when a guarantee concerns a particular waiter.
A guarantee about service to a queue alone allows starvation of one waiter.

* An `environment` provider states its assumption in the input. The report
  lists its name on every dependent finding.
* An `internal` provider lists the services it `requires`. The checker looks
  for a cycle where the provider stays enabled and never acts while all
  dependencies receive fair service. Dependencies are checked before callers.
  A failed provider leaves the dependent claim unsupported. Unknown providers
  and circular promises are errors.

In [drain.json](../../examples/protocol/drain.json), remove `executor` from
the owner's dependencies. Waiting forever then becomes possible. Removing
both wait loops allows the owner to discharge its promise without the executor.

## Claims

| Kind | Checked property |
| --- | --- |
| `response` | Every visit to a trigger eventually reaches a target under the listed services. A failing trace can end in a repeating cycle. |
| `dispatch` | Every outgoing call at each named site resolves to a checked response satisfying the caller’s exit and effect restrictions. |
| `invariant` | No reachable state is forbidden. Failure includes a shortest path. |
| `resource` | No duplicate acquisition, use without ownership, unmatched release or terminal leak for one handle. |
| `drain` | A closed finite collection of jobs eventually empties under the dispatch and replacement rules below. |
| `knowledge` | Whenever the observer reports a fact, every execution with the same visible event history satisfies it. |
| `fault` | The named fault is modeled at every declared interruption point and every possible destination is covered by the specified recovery response. |

### Progress, ranking and deadlines

A response requires nonempty, disjoint `trigger` and `target` sets. Optional
`forbidden` states must be absent from the pending interval. The first target
ends the interval. Supply `rank` as one equal-length tuple of natural numbers
per state. Every pending step must preserve or decrease this tuple in
lexicographic order. Exactly the final step reaches zero. Progress is checked
independently so an infinite constant-rank wait cannot pass.

For `deadline`, supply a nonnegative integer `cost` on every edge from a
pending state, including the final edge. Use one unit throughout. The model
charges that cost each time the edge runs. Positive-cost cycles permit
arbitrarily long delays even under weak fairness. For such a cycle the
first trace runs from the initial state through a trigger to the cycle,
then traverses the cycle once, starting with a positive-cost edge. Repeat
that final loop a finite number of times to exceed any proposed bound.
An infinite execution of the loop might violate fairness.
The checker collapses
zero-cost cycles and computes the longest remaining path. Missing costs are
unsupported. Overflow exceeds any representable deadline. To interpret
this bound as wall time, justify costs for all work, scheduling, clock error
and cleanup in the implementation.

### Indirect calls

[callback.json](../../examples/protocol/callback.json) maps each outgoing
event at the call site to a response in the same model. The selected
destination must be one of that response’s trigger states. All possible
returns and cancellations must be permitted exits. The callee must exclude
each forbidden state required by the caller. If the caller specifies a
deadline, the checker adds the dispatch cost to each callee's worst-case
bound. An unresolved target or absent proof leaves the call unsupported.
The adapter must include every possible target, including external extensions.

### Ownership through asynchronous completion

[finally.json](../../examples/protocol/finally.json) starts with an empty
handle. Each `acquire` event creates ownership and each `release` event
consumes it. The states in `held` require ownership. States in `empty` and
all terminals require absence. The checker explores at most two copies of
each reachable state and returns a trace on failure. An infinite wait with
ownership can satisfy safety. The separate response claims require callback
settlement and fair dispatch.

### Work created during shutdown

[worklist.json](../../examples/protocol/worklist.json) uses a response for each
job type. Dispatch starts a job in a trigger state of its response. Each
completion removes the job and inserts the specified children for its first
target. Cover every target exactly once. The checker derives a generation
number for each job type. Children must be in lower generations, so the
vector of job counts from highest generation to lowest strictly decreases.
This argument covers arbitrary finite initial counts without enumerating
queue sizes. A reproduction cycle needs a stronger argument, such as
separate states for remaining retry credits.

This result requires eventual dispatch while work remains, complete
replacement rules and no new external admissions. The Seastar gate uses this
model for the suffix after the final holder copy. Establishing that the suffix
exists and each registration actually leaves remains a caller obligation.

### Observation and failures

[request.json](../../examples/protocol/request.json) distinguishes local timeout,
remote commit and later reconciliation. Change the knowledge claim's
`report` to `[2]` to obtain two traces with identical visible timeouts and
different commit outcomes. Hidden events may occur independently on either
trace. The observer sees event names, with no clock or state access.
Include timing or other observable data in the event labels if needed.

A fault claim gives an event name, the exact set of states `at` which it
can happen and the name of a recovery response. Include edges for every
possible resulting state. The recovery deadline starts after interruption.
The example covers a crash after one particular timeout. Other interruptions
require additional transitions and corresponding claims.

## Validation cost

Reachability indexes outgoing edges once per traversal. The iterative
strongly connected component algorithm uses two graph passes. Fairness checks
scan components for each required service. Worklist analysis visits distinct
job dependencies independently of child counts. Knowledge checks build only
reachable pairs, with limits of 100,000 pairs and 1,000,000 units of edge
and matching work per claim. Exhaustion returns `unsupported`. None of these
checks injects runtime instrumentation into the program.
