"""Run an inventory without executing compilation-database shell commands."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from . import inventory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", required=True)
    parser.add_argument("--compilation-database", required=True)
    parser.add_argument("--profiles", required=True)
    parser.add_argument("--toolchain-lock", required=True)
    parser.add_argument("--profile", action="append", dest="selected_profiles")
    parser.add_argument("--include-prefix", action="append", dest="include_prefixes")
    parser.add_argument("--exclude-prefix", action="append", dest="exclude_prefixes", default=[])
    parser.add_argument("--parse-excluded-translation-units", action="store_true")
    parser.add_argument("--libclang", dest="library")
    parser.add_argument("--output", type=Path, required=True)
    arguments = vars(parser.parse_args())
    output = arguments.pop("output")
    if arguments["include_prefixes"] is None:
        arguments["include_prefixes"] = ["."]
    inputs = [Path(arguments[key]).resolve() for key in ("compilation_database", "profiles", "toolchain_lock")]
    if output.resolve() in inputs:
        parser.error("output must differ from inventory input files")
    temporary = None
    try:
        # Once arguments and paths are validated, inventory failures must not
        # leave yesterday's successful report at the requested output path.
        output.unlink(missing_ok=True)
        report = inventory(**arguments)
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=output.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
        os.replace(temporary, output)
    except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(f"inventory: {error}", file=sys.stderr)
        return 2
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    return 1 if any(profile["status"] in {"unsupported", "tool-error"} for profile in report["profiles"]) else 0


if __name__ == "__main__":
    raise SystemExit(main())
