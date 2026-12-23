# Check the proof-image consumer

This issue13 companion checks the proof consumer's own `packages:read` workflow
token. The publisher's `packages:write` download is a separate check. Merge and
review this workflow before dispatching it from `main`; the supplied full
revision must equal the actual workflow commit. Only the owner-triggered manual
run in `dkropachev/cpp-contracts` is accepted. No PR or push event triggers it.

After the publisher has an actual successful immutable roundtrip receipt, use
its registry **manifest digest**, not the accepted Docker config ID:

```sh
gh workflow run check-accepted-toolchain.yml --repo dkropachev/cpp-contracts \
  --ref main --field revision=FULL_REVIEWED_MERGED_MAIN_SHA \
  --field manifest_digest=sha256:ACTUAL_64_HEX_MANIFEST_DIGEST
```

The image repository is fixed to `ghcr.io/dkropachev/cpp-contracts-toolchain`.
The helper uses only the job's `packages:read` token and `contents:read` checkout
permission. Credentials go to `docker login --password-stdin` with a private
temporary Docker config; they are removed before starting the image. The token
is removed from the helper environment before subprocesses. The artifact is
only `consumer.json`, which contains no credentials or arbitrary command output.

The workflow records actual Docker storage before downloading. It requires the
accepted 13,937,321,001-byte image size plus 2GiB of headroom. GitHub's
[standard runner specification](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
lists 14GB storage; actual available capacity must pass the recorded preflight.
Compressed downloads and temporary extraction can exceed the2GiB margin;
passing this initial capacity check does not guarantee that the pull fits.
Insufficient capacity is a tool error before login or pull, not successful
consumer acceptance. A later storage failure also remains a tool error. The pull has a20-minute limit, container execution4minutes,
and individual setup/cleanup commands have local deadlines. The outer helper
limit is30minutes with90seconds for termination; the job limit is35minutes.
No toolchain build runs in this workflow.

After authenticated pull, the actual config must equal accepted
`sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d`
and the requested manifest must appear in its repository digests. A nonroot
container with no network, dropped capabilities and bounded CPU/memory/processes
checks the installed lock, pinned Rattle source revision and six accepted binary
hashes. It runs tool help/version commands and a small C++23 syntax check.
`antt-core --help` has expected exit2; its diagnostic must be the expected usage.
These are runtime and identity checks, without a source-linked proof verdict.
Only the reviewed scripts directory is mounted, read-only; no credential or
Docker socket enters the container.

Cleanup checks the exact planned container name, full ID, nonce label and image
before deletion. That planned name permits cleanup even if create succeeds but
its response is lost. Absence requires a successful structured query. Cleanup
failure prevents a verified result; temporary credentials are removed on normal
exceptions/interrupts. If the host is hard-killed, its ephemeral hosted VM is
removed by GitHub; a stale running receipt cannot establish success. The helper
does not prune images or unrelated resources.

Acceptance requires the actual run and all required steps to terminate
successfully, a retained `consumer.json` with `status: verified` and
`cleanup_status: completed`, the exact requested immutable image and config,
authenticated pull and successful runtime preflight. A queued run, local probe,
fixture test or artifact alone is insufficient. The artifact is retained30days.
No proof-image variable, package visibility or personal-token scope is changed.

This validates the same-repository consumer invocation. The actual published
package is public: anonymous manifest and small config-blob reads returned200,
with the exact accepted hashes. The user explicitly authorized using that
existing public image pinned by digest; no visibility or personal-token scope
change was made. Public consumption requires no package Actions-access grant.
This read-token run establishes functional pull/runtime behavior, not private-only
access enforcement. A downstream Seastar-fork CI invocation must still be run
and checked on its own inputs. Full issue13 stays in PR28: real proof regressions,
manual full verification, downstream suites and fork policy CI remain required.

Actual retained consumer run [50660354887](https://github.com/dkropachev/cpp-contracts/actions/runs/50660354887)
passed at reviewed6f23c3b. It pulled manifest
`sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e`,
checked config7702, installed lock, all six binary hashes, runtime commands and
C++23 syntax, and completed owned-container cleanup. Artifact17380365552
retains the exact result until2027-01-19; this remains environment evidence,
without a full source-linked verification claim.
