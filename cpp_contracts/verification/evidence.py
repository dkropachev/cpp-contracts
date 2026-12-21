"""Retain installed extension observations without granting them proof authority."""

from contextlib import contextmanager
import hashlib
import inspect
import json
import marshal
from pathlib import Path
import re
import traceback

from cpp_contracts.inventory.extract import digest


class EvidenceError(ValueError):
    pass


def _copy(value):
    return json.loads(json.dumps(value, allow_nan=False, sort_keys=True))


def _write(path, value):
    path.write_text(json.dumps(value, indent=2, allow_nan=False) + "\n")


def _hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _failure(error):
    return {"type": type(error).__name__, "message": str(error),
            "traceback": "".join(traceback.format_exception(error))}


def evidence_identity(collector, extension):
    """Bind the selected installed validator/configuration, excluding its outputs."""
    if (type(getattr(collector, "protocol_version", None)) is not int
            or collector.protocol_version != 1
            or any(not callable(getattr(collector, name, None))
                   for name in ("identity", "begin_stage", "snapshot", "validate"))):
        raise EvidenceError("invalid installed source evidence protocol")
    if extension is None or getattr(extension, "evidence", None) is not collector:
        raise EvidenceError("source evidence must belong to the exact selected extension")
    identity = _copy(collector.identity())
    if (not isinstance(identity, dict) or not isinstance(identity.get("fingerprint"), str)
            or not re.fullmatch(r"[a-f0-9]{64}", identity["fingerprint"])):
        raise EvidenceError("source evidence must identify its installed validator and configuration")
    extension_identity = extension.implementation_identity()
    if extension_identity.get("evidence") != identity:
        raise EvidenceError("extension identity must bind its source evidence configuration")
    sources = {}
    implementations = [("class", type(collector)), *((name, getattr(collector, name))
                        for name in ("identity", "begin_stage", "snapshot", "validate"))]
    callback = getattr(collector, 'ingest_extractor_evidence', None)
    if callback is not None:
        if not callable(callback) or not hasattr(callback, '__code__'):
            raise EvidenceError('extractor evidence ingestion needs an installed Python implementation')
        implementations.append(('ingest_extractor_evidence', callback))
    for name, value in implementations:
        source = inspect.getsourcefile(value)
        if not source or not Path(source).is_file():
            raise EvidenceError("source evidence requires inspectable installed implementations")
        sources[name] = {"sha256": _hash(Path(source))}
        if name == 'ingest_extractor_evidence':
            sources[name].update(module=value.__module__, name=value.__qualname__,
                                 code_sha256=hashlib.sha256(marshal.dumps(value.__code__)).hexdigest())
    value = {"protocol_version": 1, "module": type(collector).__module__,
             "class": type(collector).__qualname__, "implementation": identity, "sources": sources}
    return {**value, "fingerprint": digest(value)}


class EvidenceStage:
    def __init__(self, collector, extension, name, directory):
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise EvidenceError("source evidence stage needs a canonical nonempty name")
        if directory is None:
            raise EvidenceError("source evidence requires a fresh retention directory")
        self.directory = Path(directory).resolve()
        if self.directory.exists():
            raise EvidenceError("source evidence retention directory must be fresh")
        self.directory.mkdir(parents=True)
        self.collector, self.extension, self.name = collector, extension, name
        self.identity = None
        self.ir = None
        self.receipt = {"protocol_version": 1, "stage": name, "status": "incomplete",
                        "proof_status": "unproved", "raw_snapshot": None}

    def begin(self):
        self.identity = evidence_identity(self.collector, self.extension)
        self.receipt["identity"] = self.identity
        self.collector.begin_stage(self.name)

    def retain_extractor_evidence(self, kind, observations):
        """Retain genuine extractor output before any installed callback sees it."""
        if kind != 'native-lifecycle':
            raise EvidenceError('unknown extractor evidence transport')
        value = _copy(observations)
        path = self.directory / 'extractor-native-lifecycle.json'
        with path.open('x') as stream:
            json.dump(value, stream, indent=2, allow_nan=False)
            stream.write('\n')
        reference = {'file': path.name, 'sha256': _retained_hash(path)}
        self.receipt.setdefault('extractor_evidence', {})[kind] = reference
        return value

    def ingest_extractor_evidence(self, kind, observations):
        value = self.retain_extractor_evidence(kind, observations)
        callback = getattr(self.collector, 'ingest_extractor_evidence', None)
        if not callable(callback):
            raise EvidenceError('selected collector lacks extractor evidence ingestion')
        if self.ir is None or evidence_identity(self.collector, self.extension) != self.identity:
            raise EvidenceError('extractor evidence requires unchanged implementation and actual IR')
        before, raw_before = digest(self.ir), digest(value)
        if callback(kind, value) is not None:
            raise EvidenceError('extractor evidence ingestion must return None, never a verdict')
        if digest(self.ir) != before or digest(value) != raw_before:
            raise EvidenceError('extractor evidence ingestion modified its input or IR')
        if evidence_identity(self.collector, self.extension) != self.identity:
            raise EvidenceError('extractor evidence callback or configuration changed')
        self.check_extractor_evidence()

    def check_extractor_evidence(self):
        for kind, reference in self.receipt.get('extractor_evidence', {}).items():
            if (kind != 'native-lifecycle' or reference['file'] != 'extractor-native-lifecycle.json'
                    or _retained_hash(self.directory / reference['file']) != reference['sha256']):
                raise EvidenceError('retained extractor evidence changed')

    def finish(self, original=None):
        """Write raw data before validation, retaining both primary and secondary errors."""
        if original is not None:
            self.receipt["source_error"] = _failure(original)
        failure = None
        try:
            value = _copy(self.collector.snapshot())
            _write(self.directory / "snapshot.json", value)
            self.receipt["raw_snapshot"] = {"file": "snapshot.json", "sha256": _hash(self.directory / "snapshot.json")}
            if self.identity is None or evidence_identity(self.collector, self.extension) != self.identity:
                raise EvidenceError("source evidence implementation or configuration changed")
            if self.ir is None:
                raise EvidenceError("source extraction did not return an IR for evidence validation")
            before = digest(self.ir)
            raw_before = digest(value)
            if self.collector.validate(value, self.ir, stage=self.name) is not None:
                raise EvidenceError("source evidence validator must return None, never a verdict")
            if digest(self.ir) != before or digest(value) != raw_before:
                raise EvidenceError("source evidence validator modified its input")
            if evidence_identity(self.collector, self.extension) != self.identity:
                raise EvidenceError("source evidence implementation changed during validation")
            self.check_extractor_evidence()
            self.receipt["ir_fingerprint"] = before
            self.receipt["status"] = "validated" if original is None else "source-error"
        except BaseException as error:
            failure = error
            self.receipt["validation_error"] = _failure(error)
            self.receipt["status"] = "failed"
        _write(self.directory / "receipt.json", self.receipt)
        if failure is not None and original is None:
            raise failure


@contextmanager
def capture_evidence(collector, extension, name, directory):
    if collector is None:
        if getattr(extension, "evidence", None) is not None:
            raise EvidenceError("selected extension requires explicit source_evidence retention")
        if directory is not None or name != "capture":
            raise EvidenceError("source evidence options require an explicitly selected collector")
        yield None
        return
    stage = EvidenceStage(collector, extension, name, directory)
    try:
        stage.begin()
        yield stage
    except BaseException as original:
        try:
            stage.finish(original)
        except BaseException as secondary:
            original.add_note("source evidence retention also failed: " + repr(secondary))
        raise
    else:
        stage.finish()


def _retained_hash(path):
    path = Path(path).absolute()
    if path.is_symlink() or not path.is_file() or path.resolve() != path:
        raise EvidenceError("retained source evidence must be a regular local file")
    return _hash(path)


def stage_reference(directory):
    directory = Path(directory)
    receipt_hash = _retained_hash(directory / "receipt.json")
    receipt = json.loads((directory / "receipt.json").read_text())
    raw = receipt["raw_snapshot"]
    if (receipt["status"] != "validated" or raw is None or raw.get("file") != "snapshot.json"
            or _retained_hash(directory / raw["file"]) != raw["sha256"]):
        raise EvidenceError("source evidence stage is missing, failed or changed")
    extractor = {}
    for kind, reference in receipt.get('extractor_evidence', {}).items():
        if (kind != 'native-lifecycle' or reference.get('file') != 'extractor-native-lifecycle.json'
                or _retained_hash(directory / reference['file']) != reference['sha256']):
            raise EvidenceError('retained extractor evidence changed')
        extractor[kind] = {'file': str(directory / reference['file']), 'sha256': reference['sha256']}
    return {"stage": receipt["stage"], "identity": receipt["identity"],
            "ir_fingerprint": receipt["ir_fingerprint"],
            "receipt": {"file": str(directory / "receipt.json"), "sha256": receipt_hash},
            "snapshot": {"file": str(directory / raw["file"]), "sha256": raw["sha256"]},
            **({'extractor_evidence': extractor} if extractor else {})}


def validate_history(initial, final):
    """Final all-stages snapshots cannot rewrite or omit the original stage."""
    for reference in (initial, final):
        for name in ("receipt", "snapshot"):
            if _retained_hash(Path(reference[name]["file"])) != reference[name]["sha256"]:
                raise EvidenceError("retained source evidence changed during checking")
        for item in reference.get('extractor_evidence', {}).values():
            if _retained_hash(Path(item['file'])) != item['sha256']:
                raise EvidenceError('retained extractor evidence changed during checking')
    if initial["identity"] != final["identity"]:
        raise EvidenceError("source evidence identity changed between stages")
    before = json.loads(Path(initial["snapshot"]["file"]).read_text())
    after = json.loads(Path(final["snapshot"]["file"]).read_text())
    def stages(value):
        rows = value.get("stages")
        if not isinstance(rows, list) or any(not isinstance(row, dict) or not isinstance(row.get("name"), str) for row in rows):
            raise EvidenceError("source evidence snapshot needs explicit named stages")
        result = {row["name"]: row for row in rows}
        if len(result) != len(rows):
            raise EvidenceError("source evidence snapshot has duplicate stages")
        return result
    old, new = stages(before), stages(after)
    if "initial" not in old or "final" not in new or any(new.get(name) != row for name, row in old.items()):
        raise EvidenceError("final source evidence rewrote or omitted an earlier stage")


def retain_run_index(directory, *, error=None):
    """A raw retention manifest on success or failure; never a proof receipt."""
    directory = Path(directory)
    if not directory.is_dir():
        return
    stages = {}
    for name in ("initial", "final"):
        stage = directory / name
        if stage.is_dir():
            stages[name] = {path.name: _retained_hash(path) for path in sorted(stage.iterdir()) if path.is_file() or path.is_symlink()}
    value = {"protocol_version": 1, "proof_status": "unproved", "stages": stages,
             "scope": "raw observation retention only; proof and semantic freshness checked separately"}
    if error is not None:
        value["run_error"] = _failure(error)
    _write(directory / "manifest.json", value)
