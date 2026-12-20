# Seastar experiment baseline

Recorded on 2026-12-20 at 08:29:45 UTC for
[issue #3](https://github.com/dkropachev/cpp-contracts/issues/3).
The machine-readable record is [seastar.json](seastar.json).

| Input or result | Repository and ref | Full commit SHA |
| --- | --- | --- |
| Upstream input | `scylladb/seastar`, `master` | `ae7e346cdbf94d3419bd960a61cb07619673160f` |
| Fork input | `dkropachev/seastar`, `master` | `f55dc7ebed59b725ee31a8186ef23a2bbcf4ef7d` |
| Synchronized fork | `dkropachev/seastar`, `master` | `ae7e346cdbf94d3419bd960a61cb07619673160f` |
| Experiment baseline | `dkropachev/seastar`, `experiments/cpp-contracts` | `ae7e346cdbf94d3419bd960a61cb07619673160f` |

## Synchronization and preservation

Fresh fetches showed that the fork input was an ancestor of the upstream
input: zero fork-only commits and 783 upstream-only commits on these two
master histories. A normal atomic push fast-forwarded fork `master` and
created `experiments/cpp-contracts` at the same upstream input. No merge
commit or conflict resolution was needed; no force push was used.

Other fork branches contain separate work. Their tips were recorded before
and after the push in `fork_heads_before` and `fork_heads_after` in the JSON
record. Every pre-existing branch except the fast-forwarded `master` retained
its exact tip. The previous `master` remains reachable through the baseline.
No topic branch was merged into the experiment baseline. This preserves
fork-only work without implying that those changes are part of the pilot.

The only remote write was to `dkropachev/seastar`. Upstream was fetched over
HTTPS with its push URL disabled locally. No upstream workflow was dispatched.
Reusable planning and tooling remain in `dkropachev/cpp-contracts`; subsequent
Seastar sidecars, experiments and findings belong in `dkropachev/seastar` on
`experiments/cpp-contracts`.

## Reproduce the comparison

The comparison used Git 2.56.0 on Linux x86-64, with full Git history rather
than a shallow clone. In a new directory:

```sh
git clone --no-checkout https://github.com/dkropachev/seastar.git seastar
cd seastar
git remote add upstream https://github.com/scylladb/seastar.git
git remote set-url --push upstream disabled://read-only
git fetch upstream master
git rev-list --left-right --count f55dc7ebed59b725ee31a8186ef23a2bbcf4ef7d...ae7e346cdbf94d3419bd960a61cb07619673160f
git merge-base --is-ancestor f55dc7ebed59b725ee31a8186ef23a2bbcf4ef7d ae7e346cdbf94d3419bd960a61cb07619673160f
git ls-remote --heads origin master experiments/cpp-contracts
```

The count is `0 783`; the ancestor check exits zero. At recording time both
remote refs resolved to the baseline SHA. These branches may advance during
later work; use the recorded SHA for reproducible source selection.

The synchronization command, run once against the freshly checked inputs,
was:

```sh
git push --atomic origin refs/remotes/upstream/master:refs/heads/master refs/remotes/upstream/master:refs/heads/experiments/cpp-contracts
```

This records the operation performed; re-check current branch tips before
any later synchronization. Do not replay it as an instruction to reset a
branch that has since advanced.

## Build context and evidence limits

No compilation, contract extraction or proof was run for this synchronization.
All six planned Linux x86-64 combinations of C++23/C++26 and
dev/debug/release are explicitly `unexamined` in the JSON record. This baseline
establishes source identity and history preservation, with no build or
verification guarantee.

For subsequent builds, check out the full baseline SHA in a dedicated working
tree. Follow the baseline's [BUILD.md](https://github.com/dkropachev/seastar/blob/ae7e346cdbf94d3419bd960a61cb07619673160f/BUILD.md)
and [HACKING.md](https://github.com/dkropachev/seastar/blob/ae7e346cdbf94d3419bd960a61cb07619673160f/HACKING.md).
The source tree records optional DPDK submodule commit
`6912c864c51828a8816ab2188771319b87718a8b`; no submodule was initialized for
this history comparison. Toolchain and dependency pinning, supported-profile
validation and exact build commands are deliverables of
[issue #4](https://github.com/dkropachev/cpp-contracts/issues/4).
