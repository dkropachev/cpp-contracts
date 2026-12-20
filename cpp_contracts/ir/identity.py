"""Identify the installed extractor and semantics independently of schema version."""

import hashlib
from pathlib import Path

import cpp_contracts.inventory as inventory_package
from cpp_contracts.inventory.extract import digest

from .schema import SEMANTICS


def implementation_identity():
    """Hash the immutable installed Python sources used by extraction/execution.

    A release/package must keep these files immutable while the process runs.
    Schema compatibility alone never authorizes reusing correspondence evidence.
    """
    modules = []
    for package, directory in (("cpp_contracts.ir", Path(__file__).parent),
                               ("cpp_contracts.inventory", Path(inventory_package.__file__).parent)):
        for path in sorted(directory.glob("*.py")):
            modules.append({"module": package + "." + path.stem,
                            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    specification = Path(__file__).resolve().parents[2] / "docs/ir/v1.md"
    specification_identity = ({"sha256": hashlib.sha256(specification.read_bytes()).hexdigest()}
                              if specification.is_file() else {"state": "not-packaged", "semantics": SEMANTICS})
    return {"extractor": "cpp_contracts.ir", "semantics": SEMANTICS,
            "fingerprint": digest({"modules": modules, "specification": specification_identity}),
            "modules": modules, "specification": specification_identity}
