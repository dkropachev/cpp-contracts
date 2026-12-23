# Code-generation evidence development

`kernel_cache_closure(graph, target="//:checked")` derives every proof-cache
output from the transitive producer DAG of the selected actual verdict. It
retains library contract and theorem caches, checked logic and verdict caches;
paths remain relative to the original execution root. Identical producer
aliases reported by real Bazel graphs are retained, and conflicting producers
or cycles are rejected. The caller must preserve the raw graph and all cache
bytes and run the real checker. This helper neither checks proof terms nor
certifies that mathematical dependencies are complete.

The development [certificate checker](certificate.md) reifies literal MIR and
ELF bytes into a mandatory `Compiles` goal. Its derived `IsBuiltFrom` root
requires an actual proof of that goal. It does not extract erased compiler
postconditions into proof terms. The concrete backend witness, typed compiler
model environment, and equality to the quoted program remain missing.

## Runtime export selection

`cpp_contracts.executable.codegen.runtime.runtime_roots` takes the producer's
interface views and an independently reviewed module map. For each module,
`public` maps expected public names to their kernel binding kinds, including
`module.@generated`. The `fields` map lists short projection names in source
order for each record. Supply these expectations from reviewed declarations.
Deriving them from the export table under inspection defeats the comparison.

The reader checks the record owner, ordinal and fully qualified field binding.
For example, `ImageMatches.bytes` is a public projection attached to the
`ImageMatches` record. It has no separate top-level export. Two modules can
each declare `instructions_when_loaded`, so the reader returns qualified names
for the kernel's print requests. The list establishes neither successful
kernel checking nor an executable guarantee.

## Reading kernel output

Pass the original log bytes, the independently reviewed ordered cache paths,
the requested qualified names and the checker exit code to
`cpp_contracts.executable.codegen.transcript.kernel_observations`. The reader
checks the two phases, directory summaries, item count and each printed
statement with its immediately following axiom census. A directory containing
only duplicate modules can report zero newly checked modules.

The pinned checker can reject `Prim.Axiom.ac` and `Prim.Axiom.lem` globally
even when every requested statement has an empty axiom census. The reader
retains exit 1 and records that rejection. Other failure diagnostics require
separate investigation. The outcome remains `unproved` even with a zero exit.
Compare the verbatim statements with the expected types and verify the actual
command, inputs, process and output hashes separately before using the evidence.
