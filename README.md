# cpp-contracts

Reusable infrastructure for contracts and verification linked to actual C++ source, with Seastar as the pilot.

The planned pipeline is:

```text
Actual C++ AST
  → explicit verification IR
  → generated Rattle verification programs and AnTT obligations
  → checked reports
```

Contracts will live in adjacent `<source-filename>.contracts.hpp` sidecars containing declarations and typed comment annotations. Implementations stay in the original C++ source. Generated artifacts belong in the build directory.

The repository provides a [pinned development environment](environment/README.md), a [Clang source inventory](docs/inventory.md) and [adjacent typed contract sidecars](docs/contracts.md), including scaffolding, canonical source binding and comment linting. The [Seastar baseline](docs/baselines/seastar.md) records completed fork synchronization; Seastar-specific contracts and experiments live in the fork. Inventory and contract results describe the supplied translation units and declared profiles. Annotation typing is separate from verification: proof obligations remain unproved. Environment smoke results do not certify C++ functions, and no source-linked proof result is claimed.

## Repository boundaries

| Repository | Purpose |
| --- | --- |
| [dkropachev/cpp-contracts](https://github.com/dkropachev/cpp-contracts) | Reusable tooling, development environment, verification infrastructure and project planning. |
| [dkropachev/seastar](https://github.com/dkropachev/seastar) | Seastar contracts, experiments, proof-suite inputs and findings. |
| [scylladb/seastar](https://github.com/scylladb/seastar) | Read-only synchronization source. |

Before experiments, synchronize upstream into the fork, preserve fork-only work, record the resulting SHA and create `experiments/cpp-contracts` in `dkropachev/seastar`. Never force-reset existing branches. This project creates no upstream branches, PRs, issues, comments or workflow runs.

## Planning

| Epic | Scope |
| --- | --- |
| [C++ contract verification infrastructure (#1)](https://github.com/dkropachev/cpp-contracts/issues/1) | Complete agreed design and 11 child issues for baseline synchronization, reproducible environment, inventory, sidecars, coverage, IR extraction, Rattle/AnTT integration, ownership/exceptions, async/shards, the core Seastar proof suite, and CLI/reports/CI. |
| [Executable-level assurance (#2)](https://github.com/dkropachev/cpp-contracts/issues/2) | Five dependent child issues covering route assessment, compiler IR preservation, optimization/code generation, ABI/linking/runtime boundaries and a Seastar executable pilot. |

Each child issue defines its objective, deliverables, dependencies, acceptance criteria and repository destinations.

The [executable assurance route assessment](docs/executable/route.md) selects a
restricted generated-program pilot, compares alternatives, and defines the
preservation evidence still required before any executable guarantee.

Seastar work starts from the [recorded baseline](docs/baselines/seastar.md), established by [fork synchronization and baseline recording (#3)](https://github.com/dkropachev/cpp-contracts/issues/3). The [full issue backlog](https://github.com/dkropachev/cpp-contracts/issues) tracks subsequent work.

## Verification principles

- Inventory all in-scope first-party library functions. Bootstrap explicit pending contracts, reject missing entries, and require completed contracts for new or changed functions.
- Keep annotation completeness separate from proof success. Source-linked correspondence is required; a handwritten model alone cannot certify the original C++ function.
- State trusted components, external assumptions and examined build profiles. Unsupported constructs and incomplete dependencies propagate to callers.
- Distinguish proved, conditional, violated, unproved, unsupported and tool-error outcomes. A failed proof alone is unproved.
- Bind evidence and caches to source, contracts, dependencies, models, profiles and toolchains. Executable assurance also identifies build/link inputs and the binary artifact.
- Run bounded checks on PRs and full verification manually on local compute. Demonstrate ownership, exceptions, async and shard semantics in the core proof suite; treat eventual completion as separate progress obligations.

Initial target profiles are Linux x86-64, C++23/26 and dev/debug/release. Unexamined configurations must be reported explicitly.

## License

[Apache License 2.0](LICENSE).
