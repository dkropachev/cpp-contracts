"""Fresh-output CLI for checked source-linked Rattle/AnTT verification."""

import argparse
import json
from pathlib import Path
import sys
import subprocess

from .check import ProofTools, VerificationError, verify


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("source-root", "compilation-database", "profiles", "toolchain-lock", "output-directory",
                   "rattle-root", "antt", "antt-core", "bazel"):
        parser.add_argument("--" + option, required=True, type=Path)
    parser.add_argument("--profile", action="append", dest="selected_profiles")
    parser.add_argument("--include-prefix", action="append", default=[])
    parser.add_argument("--exclude-prefix", action="append", default=[])
    parser.add_argument("--libclang")
    parser.add_argument("--timeout", type=int, default=1800)
    parser.add_argument("--counterexamples", type=Path, help="JSON canonical function ID to unsigned argument list")
    options = parser.parse_args(argv)
    try:
        if options.timeout < 1:
            raise VerificationError("checker timeout must be positive")
        tools = ProofTools(options.rattle_root.resolve(), options.antt.resolve(), options.antt_core.resolve(),
                           options.bazel.resolve(), options.timeout)
        report = verify(options.source_root, options.compilation_database, options.profiles, options.toolchain_lock,
                        options.output_directory, tools, selected_profiles=options.selected_profiles,
                        include_prefixes=options.include_prefix or ["."], exclude_prefixes=options.exclude_prefix,
                        library=options.libclang,
                        counterexamples=json.loads(options.counterexamples.read_text()) if options.counterexamples else None)
    except (VerificationError, ValueError, OSError, subprocess.SubprocessError) as error:
        print("verification tool-error: " + str(error), file=sys.stderr)
        return 2
    return 0 if report["status"] == "proved" else 1


if __name__ == "__main__":
    raise SystemExit(main())
