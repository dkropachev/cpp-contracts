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
MIR/ELF before checking, and rejects mutations afterward. Model mounts cannot
replace standard-library or artifact modules. Capturing a mathematical model
does not establish its provenance or correspondence to the compiler. A caller
cannot supply a saved verdict in place of a proof expression.

There is currently no artifact-specific `Compiles` witness. The accepted
bootstrap image retains its stage-1 cache and bootstrap mounts, but these do
not contain the generated codegen/encoding/verified model environment needed
to elaborate this gate. The semantic gate has not been checked against that
missing environment. Its source and binding tests are development evidence.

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
