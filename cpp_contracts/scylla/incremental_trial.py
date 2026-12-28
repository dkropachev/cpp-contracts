"""Perform one invocation of the verifier's incremental proof engine."""

from pathlib import Path
import sys

from cpp_contracts.incremental import verify_incremental
from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.verification import ProofTools


def main(verifier, source, target, output, store, previous=None):
    tools = ProofTools(Path("/opt/rattle/rattle"), Path("/usr/local/bin/antt"),
                       Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"))

    def extract():
        return extract_rust_shared_input(
            source / "Cargo.toml", package="scylla", profile="dev", target_dir=target,
            driver_binary=verifier / "rust/driver/target/debug/cpp-contracts-rustc-driver",
        )

    verify_incremental(
        extract, verifier / "environment/toolchain.lock.json", output, tools,
        evidence_store=store, previous_index=previous, max_workers=1, proof_scope="full",
    )


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
