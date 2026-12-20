"""Opt-in lifetime IR identity and validation; scalar consumers reject this dialect."""

import hashlib
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.identity import implementation_identity as core_identity
from cpp_contracts.ir.schema import NODE_FIELDS

SCHEMA_VERSION = 1
SEMANTICS = "cpp-contracts.record-lifetime-cpp23.v1"
FIELDS = {**NODE_FIELDS,
          "record-reference": {"variable"},
          "field": {"receiver", "name", "requires"},
          "construct": {"variable", "invocation", "cleanup", "partial_construction"},
          "destroy": {"receiver", "invocation", "requires"},
          "initialize-field": {"field", "value"}}


def implementation_identity():
    modules = [{"module": "cpp_contracts.lifetime." + path.stem,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
               for path in sorted(Path(__file__).parent.glob("*")) if path.suffix in {".py", ".antt"}]
    doc = Path(__file__).resolve().parents[2] / "docs/lifetime/README.md"
    specification = {"sha256": hashlib.sha256(doc.read_bytes()).hexdigest()} if doc.is_file() else {"state": "not-packaged"}
    core = core_identity()
    return {"extractor": "cpp_contracts.lifetime", "semantics": SEMANTICS, "core": core,
            "modules": modules, "specification": specification,
            "fingerprint": digest({"core": core, "modules": modules, "specification": specification, "semantics": SEMANTICS})}


def validate(report):
    from cpp_contracts.ir.schema import validate as core_validate
    return core_validate(report, semantics=SEMANTICS, schema_version=SCHEMA_VERSION, node_fields=FIELDS)
