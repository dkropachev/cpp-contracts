"""Persist immutable backlog baselines and publish current policy reports."""

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

from cpp_contracts.contracts import ContractError
from . import CoverageError, bootstrap, check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("bootstrap", "check"))
    parser.add_argument("--inventory", required=True, type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--synchronization", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    output = args.baseline if args.command == "bootstrap" else args.output
    if output is None or args.command == "bootstrap" and args.synchronization is None:
        parser.error("bootstrap needs --synchronization; check needs --output")
    inputs = [args.inventory, args.synchronization] if args.command == "bootstrap" else [args.inventory, args.baseline]
    if output.resolve() in {p.resolve() for p in inputs if p is not None}:
        parser.error("output must differ from input files")
    try:
        if args.command == "bootstrap" and output.exists():
            raise CoverageError("baseline already exists; policy resets require explicit review")
        if args.command == "check":
            output.unlink(missing_ok=True)
        report = json.loads(args.inventory.read_text())
        if args.command == "bootstrap":
            result, created = bootstrap(report, json.loads(args.synchronization.read_text()))
        else:
            result = check(report, json.loads(args.baseline.read_text()))
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=output.parent, delete=False) as temporary:
            json.dump(result, temporary, indent=2, sort_keys=True)
            temporary.write("\n")
        try:
            if args.command == "bootstrap":
                # Atomic create without clobbering another bootstrap's baseline.
                os.link(temporary.name, output)
                Path(temporary.name).unlink()
            else:
                os.replace(temporary.name, output)
        finally:
            Path(temporary.name).unlink(missing_ok=True)
        return 1 if result.get("status") == "failed" else 0
    except (CoverageError, ContractError, ValueError, KeyError, TypeError, OSError, RuntimeError) as error:
        print(str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
