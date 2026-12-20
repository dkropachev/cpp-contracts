"""Extract inspectable C++ IR; exit success describes extraction, never proof."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from cpp_contracts.inventory import InventoryError
from . import extract_ir, IRError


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
    if output.resolve() in {Path(arguments[key]).resolve() for key in ("compilation_database", "profiles", "toolchain_lock")}:
        parser.error("output must differ from extraction input files")
    temporary = None
    try:
        output.unlink(missing_ok=True)
        report = extract_ir(**arguments)
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=output.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
        os.replace(temporary, output)
    except (IRError, InventoryError, OSError, KeyError, TypeError, json.JSONDecodeError, subprocess.SubprocessError) as error:
        print(f"ir: {error}", file=sys.stderr)
        return 2
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    selected = set(arguments["selected_profiles"] or [profile["id"] for profile in report["profiles"]])
    return 1 if any(profile["id"] in selected and (profile["status"] != "extracted" or any(
        function["closure_status"] != "extracted" for function in profile["functions"])) for profile in report["profiles"]) else 0


if __name__ == "__main__":
    raise SystemExit(main())
