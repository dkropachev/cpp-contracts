"""Installed component adapters; source data never selects Python implementations."""

import copy
from dataclasses import dataclass, field
import hashlib
import inspect
import json
from pathlib import Path, PurePosixPath
import re

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import current_implementation, IRError
from .algebra import Reify, Unsupported


BASE_OPERATIONS = tuple("Expr literal input cell add subtract multiply equal less less_equal both either negate nonzero convert select Code skip sequence write require assertion pointer_guard branch finish cleanup invoke recover nonthrowing run".split())
PROTOCOL_VERSION = 1


def _json(value):
    try:
        encoded = json.dumps(value, sort_keys=True, allow_nan=False)
        result = json.loads(encoded)
    except (TypeError, ValueError) as error:
        raise Unsupported("adapter configuration must be JSON data") from error
    if result != value:
        raise Unsupported("adapter configuration must retain exact JSON types")
    return result


def _source(value):
    try:
        path = inspect.getsourcefile(value)
    except TypeError as error:
        raise Unsupported("adapter callbacks require inspectable installed Python sources") from error
    if not path or not Path(path).is_file():
        raise Unsupported("adapter callbacks require inspectable installed Python sources")
    return {"module": value.__module__, "name": value.__qualname__,
            "sha256": hashlib.sha256(Path(path).read_bytes()).hexdigest()}


@dataclass(frozen=True)
class ComponentAdapter:
    """Explicit trusted implementation, with every emitted algebra module bound.

    The algebra must retain Code/run, natural-valued memory/input and the lifetime
    control/store conventions. No adapter supplies theorem verdicts or claims.
    """

    extension: object
    Reifier: type
    algebra_source: Path
    operations: tuple[str, ...] = BASE_OPERATIONS
    configuration: dict = field(default_factory=dict)
    algebra_dependencies: dict = field(default_factory=dict)
    protocol_version: int = PROTOCOL_VERSION

    def __post_init__(self):
        if type(self.protocol_version) is not int or self.protocol_version != PROTOCOL_VERSION:
            raise Unsupported("unknown component adapter protocol")
        if not isinstance(self.Reifier, type) or not issubclass(self.Reifier, Reify):
            raise Unsupported("adapter Reifier must extend the shared source reifier")
        if (type(self.operations) is not tuple
                or any(not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) for name in self.operations)
                or not set(BASE_OPERATIONS) <= set(self.operations) or len(set(self.operations)) != len(self.operations)):
            raise Unsupported("adapter must retain the common algebra operations")
        if type(self.configuration) is not dict or type(self.algebra_dependencies) is not dict:
            raise Unsupported("adapter configuration and algebra dependencies must be mappings")
        if any(not hasattr(self.extension, name) for name in ("Lowerer", "semantics", "schema_version", "validate", "implementation_identity")):
            raise Unsupported("adapter needs an installed source extraction extension")
        object.__setattr__(self, "configuration", copy.deepcopy(_json(self.configuration)))
        object.__setattr__(self, "algebra_dependencies", dict(self.algebra_dependencies))
        self.implementation_identity()

    @property
    def semantics(self):
        return self.extension.semantics

    @property
    def schema_version(self):
        return self.extension.schema_version

    def current_implementation(self, *, selected_definitions=(), native_lifecycle_owners=()):
        try:
            return current_implementation(extension=self.extension, selected_definitions=selected_definitions, native_lifecycle_owners=native_lifecycle_owners)
        except IRError as error:
            raise Unsupported("invalid adapter extraction extension") from error

    def validate(self, report):
        if report.get("semantics") != self.semantics or report.get("schema_version") != self.schema_version:
            raise Unsupported("adapter does not match the exact source IR dialect")
        self.extension.validate(report)
        if report["implementation"] != self.current_implementation(
                selected_definitions=tuple(report.get('selected_definitions', [])), native_lifecycle_owners=tuple(report.get('native_lifecycle_owners', []))):
            raise Unsupported("adapter source extractor implementation changed")

    def algebra_files(self):
        files = {"Lifetime.antt": Path(self.algebra_source)}
        for name, path in self.algebra_dependencies.items():
            if (not isinstance(name, str) or "\\" in name or PurePosixPath(name).is_absolute()
                    or ".." in PurePosixPath(name).parts or str(PurePosixPath(name)) != name
                    or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*\.antt", name) or name in {"Lib.antt", "Lifetime.antt"}):
                raise Unsupported("adapter algebra dependencies need distinct canonical relative .antt names")
            files[name] = Path(path)
        if any(not path.is_file() for path in files.values()):
            raise Unsupported("adapter algebra dependency is missing")
        contents = {name: path.read_bytes() for name, path in sorted(files.items())}
        try:
            for content in contents.values():
                content.decode("utf-8")
        except UnicodeDecodeError as error:
            raise Unsupported("adapter algebra must be UTF-8 AnTT source") from error
        return contents

    def implementation_identity(self):
        extractor = self.current_implementation()
        sources = [_source(value) for value in (ComponentAdapter, self.Reifier,
                   self.extension.Lowerer, self.extension.validate, self.extension.implementation_identity)]
        methods = [_source(method) for _,method in inspect.getmembers(self.Reifier,
                   predicate=lambda value: inspect.isfunction(value) or inspect.ismethod(value))]
        files = {name: hashlib.sha256(content).hexdigest() for name, content in self.algebra_files().items()}
        data = {"protocol_version": self.protocol_version, "semantics": self.semantics,
                "schema_version": self.schema_version, "extractor": extractor,
                "sources": sources, "reifier_methods": methods, "algebra_files": files, "operations": self.operations,
                "configuration": _json(self.configuration)}
        return {**data, "fingerprint": digest(data)}


def installed_adapter(adapter):
    if type(adapter) is not ComponentAdapter:
        raise Unsupported("component adapter must be an installed ComponentAdapter, never source-selected data")
    adapter.implementation_identity()
    return adapter
