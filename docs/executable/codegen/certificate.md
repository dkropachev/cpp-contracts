# Concrete compilation certificate development

The owned implementation in `codegen/certificate.py` prepares a mandatory
`Compiles mir_bytes elf_bytes` proof obligation. Every byte is represented by
a natural-number literal; bounded lists and a balanced append tree limit source
nesting. Hashes identify the captured files but are not theorem premises.

An untrusted candidate expression must inhabit that exact type. A separate
generated gate uses it to derive `IsBuiltFrom` through the same mathematical
implication as pinned Rattle's `cli/verified/proofs/Guarantee.antt:is_built`.
The gate fixes x86-64 and introduces no assumed compilation theorem, free
artifact variable, runtime success premise, or axiom allowlist. The concrete
AnTT driver elaborates a fresh project and checks its cache with both kernels.
Every actual exit is retained; the result remains an incomplete assessment.

The checker snapshots its goals, candidate, model sources, tools, and original
and copied MIR/ELF before checking, parses the both-kernel transcript via
`kernel_observations` (retaining global `ac`/`lem` rejection or raw kernel
errors without promoting the outcome), and rejects mutations afterward.
`require_current_certificate` re-checks those snapshots, tool binaries,
artifacts, commands and kernel transcripts. Model mounts cannot replace
standard-library or artifact modules. Capturing a mathematical model does not
establish its provenance or correspondence to the compiler. A caller cannot
supply a saved verdict in place of a proof expression.

There is currently no artifact-specific `Compiles` witness. An actual isolated
model-only build in the accepted image now supplies the generated codegen,
encoding, object, link, Linux, and copied `Compiling` mathematical context.
All 379 requested outputs exist: 52 contract caches and four logic caches.
This establishes model availability. It does not instantiate compilation
preservation for an invocation. The standalone source-mount consumer gate has
not been elaborated against these host-generated mathematical libraries.

`codegen/proofs/Producer.antt` constructs decoded data with the exact reference
decoder equality. Its `certify` constructs `Compiles` only from an explicit
backend refinement proof and runtime configuration. Replaying the actual
contract action with this source in a fresh namespace elaborated successfully
in 4.155 seconds, using the accepted image, two CPUs and 4 GiB. Independent
BOTH-kernel inspection of this constructor has not run. Neither the full
literal MIR decode-success proof nor its concrete backend refinement exists.
The mathematical carrier namespace `Rattle.artifact_certificate` never stands
in for a theorem about the compiled verified CLI.

`codegen/elf.py` starts a restricted validator for the retained executable.
It emits complete literal bytes, candidate ELF mappings and checked goals
against the pinned x86 parser and instruction encoding. The Python reifier is
untrusted: its output must satisfy the actual model. It explicitly rejects
unsupported targets, overlapping or noncanonical segments, executable stacks,
interpreters and dynamic relocations. Its symbol inventory is candidate data;
it is not an `Object`, ABI, relocation or link theorem. The instruction goals
also require separate ABI, execution, loader and runtime composition before
any `IsBuiltFrom` conclusion. See `restricted-validator.md` for the exact scope.

The producer must export actual rewrites, generated pieces, linked objects and
their proofs, or a checked validator must construct the corresponding
`IsRewrite`, `IsPiece` and `IsLinkOf` predicates. Runtime return values alone
cannot supply those proof fields. This requires concrete decoding and layout,
instruction refinement, rewrite compatibility, linking, loader and runtime
evidence for the selected artifact.

After checking `Compiles`, the decoded limits, main and crate code must be
proved equal to the actual `Program.theorem` inputs. Its concrete current main
identifier is 11682713926800403167; its 14 quoted crates and universal source
function must remain unchanged. The decoded MIR must be the complete retained
9,381,708-byte artifact, and the ELF must be the complete retained 79,528-byte
artifact. Neither a selected byte range nor a handwritten replacement program
can stand in for them.

Full acceptance additionally requires both presets, original source-domain
preservation, issue 15's source/MIR join, issue 17's process treatment, actual
wrong-transformation and byte-mutation proof failures, final accepted
dependencies, freshness checks and the required reviews. None is discharged by
preparing this checker or by a successful native execution.
