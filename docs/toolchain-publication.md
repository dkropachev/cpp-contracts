# Publish the accepted toolchain

This companion to [issue #13](https://github.com/dkropachev/cpp-contracts/issues/13)
transports the accepted issue #4 image without rebuilding its compiler or proofs.
It does not complete CLI/proof-suite integration or claim source-linked proofs.
The workflow and helper must be reviewed and merged before registration or dispatch.

The accepted local Docker image/config ID is
`sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d`.
The lock SHA256 is `3dc01e39609ed624352dac6c73b427b646636acd61dcd4ef2fc2196e701ea2e9`.
A registry manifest digest is a different identity. Only the actual returned and
verified manifest digest may enter `CPP_CONTRACTS_PROOF_IMAGE`.

## Authentication and isolation

The existing local GitHub credential has repository/workflow access, but its
actual package-list request returns 403 for missing package scope. No personal
token scope is changed. The dispatcher uses its repository-owner authorization
only for its own tag, workflow and runner lifecycle. The dispatched job receives
`contents:read` and `packages:write` through its repository `GITHUB_TOKEN`.
Registration credentials travel through process stdin and a masked runner input
environment variable; package credentials use a temporary mode 600 auth file.
Neither credential is printed or embedded in command arguments.

A fresh, unprivileged container (`environment/publication/Dockerfile`, zero
Python) runs the pinned official runner 2.338.2 supervised by the statically
built native Rust `/publication/xtask toolchain publish-worker` binary, with
`/publication/guard.sh` invoking `/publication/xtask toolchain publish-guard`.
Its base image, runner archive checksum and direct transport-package versions
are pinned; the prepared receipt also records its immutable image ID and
installed package list. This transport image is separate from the accepted
toolchain payload.
The container has no host home, credentials, Docker socket or privileged mode.
It mounts only the accepted Docker archive read-only and its private receipt
directory read-write, drops all capabilities, enables no-new-privileges, and
limits CPU, memory and processes. Exporting the 14 GB payload once buys this
separation from the host daemon.

Only a fresh nonce label is registered, with `--no-default-labels`, `--ephemeral`
and `--disableupdate`. The workflow has only `workflow_dispatch`, an owner/event/
commit/tag gate, and no checkout. Before registration, the dispatcher checks the
actual queued run and exclusive job label. The pre-job hook checks the exact
repository, actor, triggering actor, event, commit, tag, run ID and workflow ref
before any job steps. A mismatched assignment stops the dedicated listener
process group before the hook can return; a separate coordinator kills that
group and fails the container. The runner handles one job.

[GitHub documents ephemeral runners](https://docs.github.com/en/actions/reference/runners/self-hosted-runners)
and [the pre-job hook failure contract](https://docs.github.com/en/actions/how-tos/manage-runners/self-hosted-runners/run-scripts).
The hook reads its path from the runner process environment; the pinned official
`JobExtension.cs` uses `Environment.GetEnvironmentVariable`, before adding the
workflow's action/container setup steps. The validation subprocess has a
20-second bound. A failed hook alone does not suppress later `always()` steps in
runner 2.338.2; the shell therefore stops its entire listener process group,
including itself, on failure or timeout. Marker creation runs in a subshell
whose failure is handled explicitly, including under the runner's `sh -e` or
`bash -e -o pipefail` invocation. The coordinator runs outside that group
and polls the rejection marker every 0.2 seconds. If writing that marker fails,
the stopped group remains unable to run steps until the coordinator's 200-minute
listener deadline kills it. The outer dispatcher also removes its container.

## Prepare and execute

Use a clean checkout of the reviewed native Rust `xtask` CLI (`rust/xtask`).
Dry-run planning and unit verification are local: they register no runner,
dispatch no workflow, and publish nothing.

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain publish --dry-run \
  --output build/publication/plan.json
cargo test --manifest-path rust/Cargo.toml -p xtask --locked
```

Build the zero-Python publication transport container from the repository root
and run its self-test receipt check:

```sh
docker build -f environment/publication/Dockerfile -t cpp-contracts-publication .
docker run --rm --network none cpp-contracts-publication publish-selftest
```

After review and merge, execute publication with the full reviewed merge commit
(already on `main`) and `PACKAGE_TOKEN` exported in the environment:

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain publish --push \
  --revision FULL_REVIEWED_MERGE_SHA \
  --archive build/publication/accepted-toolchain.tar \
  --output build/publication/receipt.json
```

Inside the isolated publication container, `/publication/xtask toolchain publish-worker`
supervises the ephemeral Actions runner and `/publication/guard.sh` invokes
`/publication/xtask toolchain publish-guard` before any job step runs.

For an execution that must survive an agent turn, use a new local user unit.
Replace the absolute checkout path and reviewed SHA in this command:

```sh
systemd-run --user --unit cpp-contracts-publication-attempt-001 \
  --property=Type=exec --property=RemainAfterExit=yes \
  --property=RuntimeMaxSec=14400 --property=TimeoutStopSec=360 \
  --working-directory=/work/cpp-contracts \
  cargo run --manifest-path /work/cpp-contracts/rust/Cargo.toml -p xtask --locked -- \
  toolchain publish --push \
  --revision FULL_REVIEWED_MERGE_SHA \
  --archive /work/cpp-contracts/build/publication/accepted-toolchain.tar \
  --output /work/cpp-contracts/build/publication/receipt.json
```

Preserve the unit journal and attempt directory until the real terminal result is read.
Do not infer success from a started service, queued job or Docker client exit.

Dispatch and job discovery each have120-second polling bounds; assignment has
a 300-second bound. Runner registration is bounded 120 seconds and the job
210 minutes. The worker's listener limit is 200 minutes from listener startup,
including assignment time; the parent's post-assignment wait cannot extend it.
Each registry copy has a limit of 90 minutes. Both copies together therefore
have 180 minutes inside the 200-minute listener bound. The 210-minute workflow
and 240-minute controller bounds retain setup and finalization headroom.
Individual GitHub/Docker operations have local deadlines. API calls can consume
up to 60 seconds beyond a polling deadline. Normal exception/interrupt handling
removes only the owned container and runner; an external hard kill needs recovery.

## Receipt, cleanup and access

The publisher uses `skopeo` to upload the verified archive. It reads the immutable
remote manifest, verifies its digest and config ID, then downloads that exact
digest into a second archive. The downloaded config, every uncompressed layer,
and effective installed lock must match the accepted image. The receipt records
remote compressed-layer descriptors separately from uncompressed diff-IDs.
The job retains `publication.json` for 30 days; the local attempt keeps the same
receipt, private runner log and lifecycle journal.

The dispatcher requires the actual workflow to complete successfully and removes
its container by exact recorded CID plus owner label. If Docker created the
container before returning its CID, recovery discovers at most one container
with the exact unique attempt label, records its full CID and rechecks ownership
before deletion. Multiple matching containers leave cleanup failed. Runner deletion uses the
recorded numeric ID and verifies its exclusive nonce name/label first. A hard
stop before the runner receipt is written falls back only to that exact name
and exclusive nonce label. Failed cleanup remains explicit and cannot become a
verified reusable attempt. Verify the published manifest digest and installed toolchain lockfile with:

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain check \
  --image ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e \
  --strict-accepted --probe-container --check-workflows .github/workflows
```

Recovery also requests cancellation only for the matching publication dispatch
when the attempt was not verified. Repeated recovery tolerates absent resources.
It never prunes other containers, runners, images or tags. The accepted local
image and prepared archive are retained. Check the actual run's terminal state;
a cancellation request is not a successful publication.

GitHub defaults a newly created package to private; an existing package can
have different visibility. The helper changes no visibility or personal-token
scopes. Actual package access must be observed rather than inferred from that
default. The completed publication below is publicly readable, and the user
authorized that existing public image pinned by digest. Public pulls require no
package Actions-access grant. The separate read-token consumer demonstrates
functional use without establishing private-only enforcement. See
[GitHub package access controls](https://docs.github.com/en/packages/learn-github-packages/configuring-a-packages-access-control-and-visibility).

## First actual publication attempt

The reviewed helper merged as `e3b00fd4129319172a55b15d41e9ea38a1063e64`.
Actual run [50642640128](https://github.com/dkropachev/cpp-contracts/actions/runs/50642640128)
registered its exclusive runner, then failed before listener startup because the
official `.runner` identity JSON has a UTF-8 BOM. No job step or upload ran;
job `156266057627` and the run terminated cancelled. Fallback cleanup removed the
runner and container. A repeated cleanup check nevertheless recorded failure
because Docker29's lowercase `no such object` diagnostic differed from the
helper's expected text. The failed attempt and journal remain retained.

The follow-up reads only the official runner identity with `utf-8-sig`; its own
receipt format stays unchanged. When container inspection fails, cleanup now
requires a successful structured full-ID listing with no matching container.
Daemon/authentication errors, listing failure, an existing container or
ambiguous output remain unresolved.
This does not establish publication success: a fresh reviewed attempt still
needs the actual registry roundtrip and intended-consumer access checks.

## Transfer deadline correction

Actual run [50644069391](https://github.com/dkropachev/cpp-contracts/actions/runs/50644069391)
registered and started its reviewed publication job. Its outbound `skopeo copy`
hit the original 1,800-second limit at 16:00:51Z on 2026-12-20. No verified receipt
or identity artifact was produced. Container and runner cleanup completed; the
original failed unit/workflow logs and historical state are retained.

A bounded local gzip level 6 measurement read all 11 unchanged accepted layers:
14,071,047,680 layer-archive bytes became 4,093,985,061 gzip bytes in 722.05 seconds.
This is a transport sizing estimate, not a registry blob or manifest identity.
During the actual failed copy, the container had sent about 1.56GB after about
1,007 seconds. That rate suggests roughly 45 minutes for the measured payload,
before compression and other overhead. It does not guarantee future throughput
or completion. The revised limits above allow 90 minutes for each copy without
relying on cached uploads, with coherent listener, workflow and controller
bounds. The accepted config, all 11 layer contents and installed lock are unchanged.

The controller now checks the actual terminal workflow conclusion before reading
its receipt. A failed workflow produces an explicit workflow diagnostic; a
successful workflow without a matching receipt still fails. Controller exceptions
persist `status: failed` and a failure diagnostic before ownership-checked
cleanup. A listener exit 0 or historical `running` state cannot establish success.
No automatic retry is added: a new reviewed, prepared attempt is required.


## Actual verified publication and selected access policy

Attempt003 used reviewed merge6f23c3b and the unchanged accepted image.
[Run50651331799](https://github.com/dkropachev/cpp-contracts/actions/runs/50651331799)
completed successfully. Its immutable registry manifest is
`sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e`;
its referenced config remains accepted7702. The exact source archive, all11
uncompressed layer identities and installed lock matched the full remote
roundtrip. Controller exit0, owned runner/container cleanup and the retained
publication receipt all completed. Artifact17379228736 retains the matching
receipt until2027-01-19. Earlier attempts001/002 remain preserved failures.

The actual package is public; anonymous manifest and config-blob reads matched
the published identities. The user chose this existing public image pinned by
digest. No visibility mutation, personal-token scope broadening or new upload
was required for that choice. The separate [consumer](toolchain-consumer.md)
passed functional pull/runtime/cleanup checks. Publication and runtime identity
are supplementary evidence; original issue13 still requires source-linked CLI
proofs, bounded hosted regressions, full manual verification and downstream CI.
