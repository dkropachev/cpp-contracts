# Verification strategy protocol v1

`verify(..., strategy=ScalarStrategy())` selects an installed, reviewed generator
implementation. The default remains the scalar strategy. Annotation text, JSON
reports and CLI paths cannot register or load arbitrary strategies. The shared
verifier owns fresh source capture, canonical contract joins, all proof-tool
invocations, receipts, input freshness and outcome classification.

A strategy supplies these fields and methods:

```python
protocol_version = 1
semantics = "explicit.versioned.ir-dialect"
schema_version = 1
extension = None  # or the explicit opt-in descriptor from cpp_contracts.ir
external_assumptions = ()

identity() -> dict  # actual installed code/model/configuration hashes plus fingerprint

generate(ir_report, profile_id, function_id, contract, contracts_report,
         directory, rattle_root, antt_root) -> GeneratedProject
```

`source_inputs(..., extension=...)` forwards the descriptor only to IR extraction,
not to inventory. It compares the result with the exact public
`cpp_contracts.ir.current_implementation(extension=...)` identity, which includes
both core and extension implementations. The selected strategy's schema and
semantics must match that extracted report. The core additionally hashes the selected concrete Python strategy module.
A semantics label alone does not
permit an unknown validator, older encoding or changed implementation.

Generators receive the whole actual IR and typed contract set, including type
invariants and complete canonical call closures. Constructors, destructors,
helpers and pure getters remain actual extracted definitions. Unsupported or
incomplete dependencies propagate. An internal function cannot be replaced by
an axiom or by an intrinsic selected from its class/name. Strategies must
interpret the shared versioned IR algebra and independently emit Rattle from
those actual bodies. State extensions must cover relevant heap, lifetime,
cleanup and exceptional outcomes in the universal semantic relation; a
return-value-only theorem cannot establish those properties.

The immutable manifest has no proof-status field:

```python
GeneratedProject(
    protocol_version=1,
    semantics=semantics,
    input_fingerprint=verification_input_fingerprint(
        ir_report, profile_id, function_id, contract, contracts_report),
    files=(...),  # every generated input, canonical project-relative paths
    source_contracts=("obligations.source_contract", ...),
    backend=BackendConfig(),  # core finalizes the caller's selected config
)
```

The common layout is `src/main.rt`, `specs/**`, `proofs/**`, `antt/src/**`,
`antt/antt-project.json` and `specification/**`, with `BUILD.bazel` and
`MODULE.bazel`. Inputs must be regular files inside the fresh project. The full scope requires
all executable/specification/build inputs; the explicit source-contract
assessment requires the real AnTT project and all formal-model inputs. The exact
shared build rule is a proved `rattle_binary(name="checked")` with the pinned
standard library, no custom axioms or unproved modules. The manifest must retain
`obligations.source_contract`; extra named ownership/safety obligations are
allowed. The common checker elaborates the full standalone project and checks
each named statement with both kernels, explicitly requiring its exact name and
an `axioms: none` receipt. Rattle's actual whole-program `//:checked` build must
also produce its executable and theorem. A manifest or passing standalone
ownership/contract theorem cannot replace universal IR-to-MIR correspondence.

## Proved backend configuration

The concrete shared driver accepts an immutable, constrained configuration:

```python
from cpp_contracts.verification import BackendConfig, ProofTools

tools = ProofTools(rattle_root, antt, antt_core, bazel,
                   backend=BackendConfig(preset="o3", whole_program=True,
                                         fallback=False))
```

The default is `dev`, `whole_program=False`, `fallback=False`. Only `dev` and
`o3` are accepted, booleans are exact, and `whole_program=True` requires `o3`.
There are no arbitrary pass/flag, profile-label, foreign-library, axiom,
unproved-module or driver-subclass hooks. Presets select the pinned compiler's
pass policy, whose source revision/rule hashes and installed binary are bound
in provenance. They do not assert that any individual optimization succeeded.
`fallback=False` disables retrying the whole build with fewer optimizations;
individual function code generators may still decline to the baseline generator
under the pinned compiler's theorem. Whole-program O3 optimization is distinct
from the proved verdict's whole-program compilation.

Strategy signatures remain unchanged. Generators should emit the shared
`RATTLE_BUILD_FILE` (or `rattle_build_file`) and ordinary pinned module input.
The core validates the original manifest, finalizes exactly the selected safe
BUILD rule, records the config in `GeneratedProject.backend` and revalidates
before snapshots/checking. Only the previous exact default BUILD template is
accepted as a compatibility input; it is replaced before any build. The module
must select the concrete driver's clean pinned Rattle repository. Configuration
is included in tool identity, per-target binding, manifest and report. Changing
it invalidates evidence even when source contracts are identical.

A successful full build must retain nonempty `bazel-bin/checked`,
`checked.theorem` and `checked.verdict`; the published executable must equal the
verdict artifact. `checked.theorem` is the crate theorem, not an independently
inspected backend theorem instantiation. The driver retains the actual full
`deps(//:checked)` Bazel action graph in `rattle-actions.json`, stderr separately,
and validates that the selected `RattleVerdict` action used the requested
preset/whole-program/fallback options and output. The graph includes actual
argv, environment, declared inputs/outputs and dependency ordering for further
capture by executable-assurance owners. This association check is not itself a
proof of backend or linking semantics. Logs and graph hashes are receipts;
deeper MIR/build/ABI/process theorem composition remains separate work.

When the full Rattle tool is unavailable, source-contract assessment may bind a
selected backend and check real AnTT obligations, but it captures no verdict,
codegen execution or action graph and remains globally unproved. Development
configuration tests do not establish that the pending full build succeeded.

The reifier, semantic definitions, typed-contract translation and independent
emitter are part of the reviewed strategy trust boundary. A manifest binds their
inputs; it does not prove that an arbitrary adapter chose an adequate theorem.
Actual semantic statements, source/encoding links and negative body/encoding/
contract mutations remain required acceptance evidence.

Optional concrete counterevidence uses this strategy method:

```python
generate_counterexample(ir_report, profile_id, function_id, contract,
                        contracts_report, project, arguments, antt_root)
```

It returns a fresh `counterexample` AnTT project defining
`counterevidence.checked_counterexample`. The shared driver checks its machine
input range, entry precondition and false postcondition with both kernels. A
violation requires this checked evidence and checked IR-to-MIR correspondence.
No counterexample generator means unproved counterevidence, never an assumed
violation. All generated and original inputs must remain unchanged throughout.

`external_assumptions` lists the strategy's explicitly modeled external
boundaries. Their union with the actual IR assumptions is retained in every
target binding and the report, including strategy boundaries that the core IR
does not discover automatically. Unknown IR assumptions make a target
unsupported. A successful proof with any such external assumption is conditional
and names it; internal
unproved calls are never such a boundary. Safety, bounded execution and progress
obligations remain distinct.

## Development source-contract assessments

`assess_source_contracts` accepts the same source/tool/strategy arguments as
`verify`, uses the same fresh extraction, join, generation, real AnTT elaborator,
both-kernel checks and final freshness guard, and writes an inspectable report.
A strategy may optionally implement `generate_source_contracts` with the same
whole-context signature as `generate`. In that development scope its manifest
may contain only the real `antt` project and semantic inputs, with no executable
source or build files. This permits honest formal-model development before an
independent emitter exists. The full `generate` method remains mandatory and
must reject unsupported translation until it has an actual executable emitter;
default full verification never calls the component-only method. The scalar
strategy uses its normal generator as the fallback.

The assessment deliberately omits the Rattle invocation. Its report kind is
`source-contract-assessment`, its global status is always `unproved`, and a
checked source contract still has an unproved MIR obligation and unproved target
outcome. It cannot emit a proved or violated source-linked result. This is
component-development evidence, not acceptance of the full environment or
verification pipeline. `verify` defaults to the full proof scope.

Tests can retain their actual source, generated projects, statements and checker
logs by setting `CPP_CONTRACTS_TEST_ARTIFACTS` to a fresh artifact directory.
Without that setting their temporary test directories are cleaned normally.

An installed extension can retain complete native observations separately from
semantic IR through the explicit `source_evidence` argument to `verify` or
`assess_source_contracts`. The same collector must be `extension.evidence`, and
`extension.implementation_identity()["evidence"]` must bind its stable identity.
Its protocol version is 1, with `identity()`, `begin_stage(name)`, `snapshot()`,
and `validate(snapshot, ir, *, stage)` methods. The validator returns `None` or
raises; it cannot return a proof verdict. Identity binds installed collector and
validator code and configuration, excluding mutable capture output.

The shared assessor owns `initial` and `final` capture boundaries. It retains
both complete snapshots and validation receipts in `source-evidence/`, plus a
raw-retention manifest, including when extraction or validation fails. A failed
stage never publishes a successful global report. Final snapshots that include
previous stages must preserve the initial stage unchanged. Both semantic IR and
typed contracts still undergo the exact existing freshness comparison. Raw
observations do not enter the generated proof program or establish a theorem.

For a direct `source_inputs` capture, pass `source_evidence`, a new
`evidence_stage` name, and a fresh `evidence_directory`; its three-value return
is unchanged. Source evidence options are not forwarded to inventory or lint.
The installed extension validator owns complete descriptor/context/source/tool
joins and classification of retained diagnostic extras. Native lifecycle
receipts continue to require their genuine producer-specific sink and validator;
the generic transport does not synthesize lifecycle observations.
Native lifecycle selections use the explicit `native_lifecycle_owners` keyword
on `source_inputs`, `verify` and `assess_source_contracts`. The tuple is copied,
validated and forwarded identically into the initial/final extractor identity
and actual extraction; it is not passed to inventory or lint. Nonempty owner
selection requires the exact attached installed source collector with callable
`ingest_extractor_evidence(kind, observations)`. The only supported extractor
packet kind is currently `native-lifecycle`. Each extraction receives a distinct
plain list from the driver. A low-level `source_inputs` caller can supply an
explicit initially empty `native_lifecycle_receipts` list with its collector.

The driver writes the complete real producer output to a fresh regular stage
file before ingestion. It passes a detached JSON copy, requires return `None`,
and checks input/IR hashes and callback identity before and after ingestion.
The raw file's original hash/reference enters the stage receipt and final
history, so later mutation or symlink escape is rejected even if the snapshot
copy remains unchanged. The optional callback implementation is included in
evidence identity. Existing protocol-one collectors without native owners need
no ingestion callback. These packets grant no proof status or arbitrary
extraction hook.
