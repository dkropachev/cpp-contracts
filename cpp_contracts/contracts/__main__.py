"""Generate adjacent sidecars or lint their comments against original C++ ASTs."""

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

from . import ContractError, lint, scaffold
from .sidecars import entries_by_id
from .source import SourceError


def validate_output(output, source_root):
    build = Path(source_root).resolve() / "build"
    if not output.is_relative_to(build) or output == build or output.suffix != ".json":
        raise ContractError("generated output must be a JSON file under the source root's build directory")


def remove_previous_evidence(output):
    """Only known generated reports can be removed when input cannot be read."""
    try:
        previous = json.loads(output.read_text())
        if not isinstance(previous, dict) or previous.get("kind") not in {"contract-lint", "contract-scaffold"}:
            return
        validate_output(output, previous["source_root"])
        output.unlink()
    except (OSError, KeyError, TypeError, ValueError):
        return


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
    temporary = None
    try:
        report = json.loads(arguments.inventory.read_text())
        entries_by_id(report)
        validate_output(output, report["source_root"])
        output.unlink(missing_ok=True)
        if arguments.command == "scaffold":
            result = {"schema_version": 1, "kind": "contract-scaffold", "source_root": report["source_root"],
                      "created": scaffold(report, library=arguments.library)}
        else:
            result = lint(report, library=arguments.library)
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=output.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
        os.replace(temporary, output)
        if any(d["code"] == "tool-error" for d in result.get("diagnostics", [])):
            return 2
        return 1 if result.get("status") == "failed" else 0
    except (ContractError, SourceError, OSError, RuntimeError, KeyError, TypeError, ValueError, AttributeError) as exception:
        remove_previous_evidence(output)
        print(f"contracts: {exception}", file=sys.stderr)
        return 2
    finally:
        if temporary:
            temporary.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
