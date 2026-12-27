"""Explicit versioned generator strategies; a manifest never carries a verdict.

Strategies are reviewed installed Python implementations, selected in process.
They are not imported from annotation text, JSON reports or arbitrary CLI paths.
Every successful strategy still requires the same actual source-contract and
universal IR-to-Rattle MIR proof checks in the shared verifier.
"""

from dataclasses import dataclass, replace
import hashlib
import inspect
from pathlib import Path, PurePosixPath
import re

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import SCHEMA_VERSION, SEMANTICS

from .generate import _SOURCE_SHA256 as _GENERATOR_SHA256, generate, generate_counterexample
from .backend import (BackendConfig, DEFAULT_BACKEND, LEGACY_BUILD_FILE, RATTLE_BUILD_FILE,
                      backend_identity, rattle_build_file)


_SOURCE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
PROTOCOL_VERSION = 1
THEOREM_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9-]*(?:\.[A-Za-z_][A-Za-z_0-9-]*)+")


@dataclass(frozen=True)
class GeneratedProject:
    protocol_version: int
    semantics: str
    input_fingerprint: str
    files: tuple[str, ...]
    source_contracts: tuple[str, ...] = ("obligations.source_contract",)
    backend: BackendConfig = DEFAULT_BACKEND


def verification_input_fingerprint(ir, profile_id, function_id, contract, contracts):
    """Bind a generated project to the full actual closure and typed contracts."""
    return digest({"ir": ir, "profile_id": profile_id, "target_id": function_id,
                   "contract": contract, "contracts": contracts})


def strategy_identity(strategy):
    if (type(getattr(strategy, "protocol_version", None)) is not int
            or strategy.protocol_version != PROTOCOL_VERSION
            or not isinstance(getattr(strategy, "semantics", None), str) or not strategy.semantics
            or type(getattr(strategy, "schema_version", None)) is not int
            or strategy.schema_version < 1
            or not callable(getattr(strategy, "identity", None))
            or not callable(getattr(strategy, "generate", None))):
        raise ValueError("invalid verification strategy protocol")
    identity = strategy.identity()
    module = inspect.getsourcefile(type(strategy))
    if not module or not Path(module).is_file():
        raise ValueError("strategy must have an inspectable installed Python implementation")
    implementation_source = {"module": type(strategy).__module__, "class": type(strategy).__qualname__,
                             "sha256": hashlib.sha256(Path(module).read_bytes()).hexdigest()}
    assumptions = getattr(strategy, "external_assumptions", ())
    if type(assumptions) is not tuple or any(not isinstance(item, str) or not item for item in assumptions):
        raise ValueError("strategy external assumptions must be explicit named boundaries")
    if (not isinstance(identity, dict) or not isinstance(identity.get("fingerprint"), str)
            or not re.fullmatch(r"[a-f0-9]{64}", identity["fingerprint"])):
        raise ValueError("strategy must identify its installed implementation and semantics")
    return {"protocol_version": PROTOCOL_VERSION, "semantics": strategy.semantics,
            "schema_version": strategy.schema_version, "external_assumptions": assumptions,
            "implementation_source": implementation_source, "implementation": identity}


def validate_manifest(manifest, *, semantics, input_fingerprint, project, proof_scope="full", _allow_legacy_build=False):
    if type(manifest) is not GeneratedProject:
        raise ValueError("generator must return a GeneratedProject, never a proof verdict")
    backend_identity(manifest.backend)
    if (type(manifest.protocol_version) is not int or manifest.protocol_version != PROTOCOL_VERSION or manifest.semantics != semantics
            or manifest.input_fingerprint != input_fingerprint):
        raise ValueError("generated project does not match its selected semantics and actual inputs")
    if (type(manifest.files) is not tuple or not manifest.files or any(not isinstance(name, str) for name in manifest.files)
            or len(set(manifest.files)) != len(manifest.files)
            or type(manifest.source_contracts) is not tuple or not manifest.source_contracts
            or any(not isinstance(name, str) for name in manifest.source_contracts)
            or len(set(manifest.source_contracts)) != len(manifest.source_contracts)
            or manifest.source_contracts[0] != "obligations.source_contract"):
        raise ValueError("manifest must retain every source contract and generated input")
    if any(not isinstance(name, str) or not THEOREM_NAME.fullmatch(name) for name in manifest.source_contracts):
        raise ValueError("invalid fully qualified AnTT obligation name")
    root = Path(project).resolve()
    for name in manifest.files:
        if (not isinstance(name, str) or not name or "\\" in name
                or PurePosixPath(name).is_absolute() or ".." in PurePosixPath(name).parts
                or str(PurePosixPath(name)) != name):
            raise ValueError("generated inputs must have canonical project-relative paths")
        path = root / name
        if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root):
            raise ValueError("generated input is missing or escapes its project")
    required = {"antt/antt-project.json", "antt/src/Lib.antt"}
    if proof_scope == "full":
        required |= {"BUILD.bazel", "MODULE.bazel", "src/main.rt", "specs/Lib.antt", "proofs/Lib.antt"}
    elif proof_scope != "source-contracts":
        raise ValueError("unknown generated proof scope")
    if not required <= set(manifest.files):
        raise ValueError("generated project lacks required inputs for its proof scope")
    if (root / "BUILD.bazel").exists():
        build = (root / "BUILD.bazel").read_text()
        if build != rattle_build_file(manifest.backend) and not (_allow_legacy_build and build == LEGACY_BUILD_FILE):
            raise ValueError("verification requires the exact selected proved whole-program build rule")
    return manifest


def select_backend(manifest, *, backend, **validation):
    """Core-owned finalization; adapters never choose arbitrary build flags."""
    backend_identity(backend)
    validate_manifest(manifest, _allow_legacy_build=True, **validation)
    path = Path(validation["project"]) / "BUILD.bazel"
    if path.exists():
        path.write_text(rattle_build_file(backend))
    configured = replace(manifest, backend=backend)
    return validate_manifest(configured, **validation)


def loaded_scalar_sources():
    """Load the shared modules before capture, retaining each module's own import-time hash."""
    from cpp_contracts.shared import cpp_adapter, scalar, schema
    return {"generate.py": _GENERATOR_SHA256, "strategy.py": _SOURCE_SHA256,
            "shared/schema.py": schema._SOURCE_SHA256, "shared/scalar.py": scalar._SOURCE_SHA256,
            "shared/cpp_adapter.py": cpp_adapter._SOURCE_SHA256}


class ScalarStrategy:
    protocol_version = PROTOCOL_VERSION
    semantics = SEMANTICS
    schema_version = SCHEMA_VERSION
    extension = None
    external_assumptions = ()

    @staticmethod
    def identity():
        directory = Path(__file__).parent
        shared = directory.parent / "shared"
        files = {name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
                 for name in ("generate.py", "Scalar.antt", "strategy.py")}
        for name in ("schema.py", "scalar.py", "cpp_adapter.py"):
            files["shared/" + name] = hashlib.sha256((shared / name).read_bytes()).hexdigest()
        value = {"generator": "cpp_contracts.verification.scalar", "semantics": SEMANTICS,
                 "schema_version": SCHEMA_VERSION, "files": files}
        return {**value, "fingerprint": digest(value)}

    @staticmethod
    def generate(ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root, *,
                 validate_scalar=None):
        profile = next(p for p in ir["profiles"] if p["id"] == profile_id)
        function = next(f for f in profile["functions"] if f["id"] == function_id)
        files = generate(function, contract, directory, rattle_root, antt_root, validate_scalar=validate_scalar)
        return GeneratedProject(PROTOCOL_VERSION, SEMANTICS,
                                verification_input_fingerprint(ir, profile_id, function_id, contract, contracts),
                                tuple(files))

    @staticmethod
    def generate_counterexample(ir, profile_id, function_id, contract, contracts, project, arguments, antt_root):
        profile = next(p for p in ir["profiles"] if p["id"] == profile_id)
        function = next(f for f in profile["functions"] if f["id"] == function_id)
        return generate_counterexample(function, contract, project, arguments, antt_root)
