# Before the first formal release

Do not consider backward compatibility when designing, implementing, or
reviewing changes to the C++ contracts project or its Seastar integration
until the project has a formal release. Change APIs, data formats, and
implementations as needed. Update affected callers, tests, and documentation
together. Do not add compatibility shims or maintain legacy paths solely to
preserve pre-release behavior.

# Repository boundary: generic verifier only

Keep `dkropachev/cpp-contracts` strictly generic and repository-agnostic.
Target-repository-specific `.antt` proof models, selector tables, harnesses,
and fixtures belong in the target repository (such as `dkropachev/seastar` or
`dkropachev/scylla-rust-driver`), not in `cpp-contracts`. Do not add any
target-specific crates or proof assets to `cpp-contracts` (the remaining
`contracts-seastar` crate is a legacy artifact to be migrated out to its target
repository).

# Source-linked evidence only

Never substitute hardcoded or mock `.antt` template bindings, canonical domain
fixtures, name-only source anchor lookups, copied standalone pilot snippets, or
catch-all prefix classification for real source-extracted AST/MIR proofs. Every
verified target and coverage-gate pass must be backed by fresh extraction from
the target repository's actual source code.
