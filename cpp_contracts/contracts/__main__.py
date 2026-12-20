"""Generate adjacent sidecars or lint their comments against original C++ ASTs."""

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

from . import ContractError, lint, scaffold
from .source import SourceError


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("scaffold", "lint"))
    parser.add_argument("--inventory", required=True, type=Path)
    parser.add_argument("--libclang", dest="library")
    parser.add_argument("--output", required=True, type=Path)
    arguments = parser.parse_args()
    output = arguments.output.resolve()
    if output == arguments.inventory.resolve():
        parser.error("output must differ from input inventory")
    # Generated evidence must stay in build directories, distinct from source
    # annotations. Do not unlink an arbitrary user file before validating it.
    if "build" not in output.parts:
        parser.error("generated output must be under a build directory")
    temporary = None
    try:
        output.unlink(missing_ok=True)
        report = json.loads(arguments.inventory.read_text())
        if report.get("schema_version") != 1 or report.get("kind") != "source-inventory":
            raise ContractError("requires schema-1 source-inventory report")
        if any(p["status"] in {"unsupported", "tool-error"} for p in report["profiles"]):
            raise ContractError("cannot bind a failed source inventory")
        if arguments.command == "scaffold":
            result = {"schema_version": 1, "kind": "contract-scaffold", "created": scaffold(report, library=arguments.library)}
        else:
            result = lint(report, library=arguments.library)
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=output.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
        os.replace(temporary, output)
        return 1 if result.get("status") == "failed" else 0
    except (ContractError, SourceError, OSError, RuntimeError, KeyError, TypeError, ValueError) as exception:
        print(f"contracts: {exception}", file=sys.stderr)
        return 2
    finally:
        if temporary:
            temporary.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
