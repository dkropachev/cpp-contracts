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

### Offline allocator interface comparison

Use `mir.reify_mir_header` to inspect a bounded nongeneric MIR function with
primitive, named and implementation terms. The original scalar reader retains
its restrictions. The extended reader accepts only backward references to
supported terms. It records the offset, length and SHA256 of each matching
named declaration, reports missing IDs and refuses duplicate matches.
Declaration payloads and function bodies remain opaque.

`declarations.compare_mir_declaration` takes the MIR path, an independently
selected `function_id` and a function declaration from the decoded object.
It checks the interface checksum, framing, name, ID, retained term prefix,
parameter types and result type. Both headers must resolve their type
references independently. The result includes all additional MIR terms,
even for a zero-term object interface.

For the retained calls fixture, the four global allocator definitions and four
heap allocator imports have matching parameter and result types. Their object
headers omit one or two terms present in the corresponding MIR function. None
has an identical complete header payload. Host checks identify five distinct
term declaration spans across the eight functions. They leave the role of
the omitted terms, recipe availability, layout, ABI, provider selection,
kernel decoding and whole Program correspondence open. These results cannot
authorize a link, replace a scalar proof or supply default signatures.

### Complete MIR file framing

The backend capture records the limits, main ID, ordered crates, named function
and declaration spans, and each optimizer hint run in `verified_mir`.
`mir_envelope(path)` checks the Rattle file checksum, exact consumption,
the 64-bit hint length and a unique main function. It retains zero runs by
length. A change to any crate or hint affects the file identity.
`require_current_artifacts` reconstructs this index and checks the compiler
path, arguments, environment and preset against the retained Bazel graph.

The packed bodies remain opaque at this layer. Reference decoding and the
join with Program.theorem require kernel evidence. The source regression job
runs framing and mutation tests. The separate `test_codegen_native.py` suite
requires the pinned proof tools or an actual retained project.

### Verdict layer correspondence

The CLI positive regression uses the retained Bazel verdict action to emit
MIR for the existing identity fixture. The original executable stays untouched.
The regression keeps the MIR and diagnostics under `build/verdict-layers` in
the fixture and compares it with the ordered theorem inputs. The identity
fixture's empty main exercises serialization only. The nonempty observable
entry and both presets remain separate acceptance requirements.

`theorem_layers(path)` reads the stamped proof header, checks the encoded
header checksum and interface prefix, and decodes the lower and upper layers.
`match_theorem_layers(mir, theorem_paths, main_crate="checked")` expects the
full list of theorem files in verdict argument order. It computes the
transitive slice of library items and headers, stacks the first ready layer
at each step, and reverses the stack for the compiler. It compares every
retained function and declaration in order by ID and full named-span digest.
It also checks the main identity and the upper layers' depth requirements.
The capture and freshness APIs obtain these inputs from the Bazel action.

This is a structural comparison. It leaves packed grammar, logic compatibility,
the full proof interface, axiom checks and the kernel equality to
`Program.theorem` open. It cannot establish a compilation or executable verdict.

### Replaying the bounded entries

The positive CLI check keeps each theorem input in verdict argument order
beside the MIR. Library theorems can contain foreign or assembly declarations
outside the selected slice. The reader records their names, IDs and byte spans
and refuses a match if a boundary appears in the selected identifiers.
It cannot establish call closure inside opaque bodies.
