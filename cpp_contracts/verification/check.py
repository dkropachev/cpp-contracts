"""Invoke real proof tools and bind their verdicts to fresh source extraction."""

from dataclasses import asdict, dataclass
from contextlib import ExitStack, contextmanager
from contextvars import ContextVar
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
from tempfile import TemporaryDirectory

import cpp_contracts.contracts as contracts_package
from cpp_contracts.contracts import lint
from cpp_contracts.inventory import inventory
from cpp_contracts.inventory.extract import digest, _InventoryChanged
from cpp_contracts.ir import current_implementation, extract_ir
from cpp_contracts.ir.extract import _can_reparse_inventory, _extract_ir

from .evidence import capture_evidence, stage_reference, validate_history, retain_run_index
from .generate import Unsupported
from .backend import (BackendConfig, DEFAULT_BACKEND, LEGACY_BUILD_FILE, RATTLE_BUILD_FILE,
                      backend_identity, rattle_build_file, rattle_module_file, validate_verdict_action_graph)
from .strategy import (ScalarStrategy, loaded_scalar_sources, select_backend, strategy_identity,
                       verification_input_fingerprint)
from .resources import (BuildResources, DEFAULT_BUILD_RESOURCES, build_resource_arguments,
                        build_resource_settings)


class VerificationError(ValueError):
    pass


_dependency_cache = ContextVar("dependency_cache", default=None)


@contextmanager
def _fresh_dependency_cache(directory, *, by_preset=False, suite=False):
    """Share Bazel dependencies only between projects in this verification."""
    root = Path(directory).resolve()
    with TemporaryDirectory(prefix="bazel-deps-", dir=root.parent) as cache:
        token = _dependency_cache.set((root, cache, by_preset, suite))
        try:
            yield
        finally:
            _dependency_cache.reset(token)


def _dependency_arguments(project, backend):
    scope = _dependency_cache.get()
    if scope is None:
        return []
    root, cache, by_preset, suite = scope
    if project.parent != (root / backend.preset if by_preset else root):
        return []
    # The separate kernel check reads intermediate proof directories that
    # Bazel's default top-level download policy can leave unmaterialized.
    args = ["--disk_cache=" + cache, "--remote_download_outputs=all"]
    if suite:
        return ["--repository_cache=" + str(Path(cache) / "downloads")]
    return args


def _bazel_project(project, inputs):
    """Keep each case in a distinct package of a fresh, private suite workspace."""
    scope = _dependency_cache.get()
    if scope is None or not scope[3] or project.parent != scope[0]:
        return project, project / "bazel-output", ""
    if not re.fullmatch(r"[a-f0-9]{64}", project.name):
        raise VerificationError("suite package must use the proof binding fingerprint")
    scratch = Path(scope[1])
    workspace = scratch / "workspace"
    workspace.mkdir(exist_ok=True)
    module = workspace / "MODULE.bazel"
    if not module.exists():
        shutil.copyfile(project / module.name, module)
    destination = workspace / project.name
    destination.mkdir()
    for relative in inputs:
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(project / relative, target)
    _check_bazel_inputs(workspace, project.name, inputs)
    return workspace, scratch / "output", project.name


def _check_bazel_inputs(workspace, package, inputs):
    if package and (file_hash(workspace / "MODULE.bazel") != inputs["MODULE.bazel"]
                    or snapshot(workspace / package) != inputs):
        raise VerificationError("Bazel suite inputs differ from the generated proof project")


def file_hash(path):
    with Path(path).open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def implementation_identity():
    directory = Path(__file__).parent
    shared = directory.parent / "shared"
    files = {}
    for package, package_directory in (
        ("verification", directory),
        ("contracts", Path(contracts_package.__file__).parent),
        ("shared", shared),
    ):
        files.update({package + "/" + p.name: file_hash(p) for p in sorted(package_directory.iterdir()) if p.suffix in {".py", ".antt"}})
    documentation = directory.parents[1] / "docs/verification"
    paths = [directory.parents[1] / "docs/contracts.md", directory.parents[1] / "docs/shared-interface.md", *sorted(documentation.glob("*.md"))]
    for path in paths:
        name = str(path.relative_to(directory.parents[1]))
        files[name] = file_hash(path) if path.is_file() else "not-packaged"
    return {"component": "cpp_contracts.verification", "files": files, "fingerprint": digest(files)}


def snapshot(directory, *, proof_scope="full"):
    """Only inputs; Bazel links/outputs and private checker caches are excluded."""
    directory = Path(directory)
    prefixes = [directory / name for name in ("src", "specs", "proofs", "antt/src", "specification")]
    paths = [directory / "antt/antt-project.json"]
    for name in ("BUILD.bazel", "MODULE.bazel"):
        if proof_scope == "full" or (directory / name).exists():
            paths.append(directory / name)
    for prefix in prefixes:
        paths.extend(p for p in prefix.rglob("*") if p.is_file())
    return {str(p.relative_to(directory)): file_hash(p) for p in sorted(set(paths))}


def invoke(arguments, cwd, log, *, timeout, environment=None, stderr_log=None):
    """No shell, no inherited proof cache, and no orphan after a time limit."""
    env = {**os.environ, **(environment or {})}
    with ExitStack() as stack:
        output = stack.enter_context(Path(log).open("wb"))
        error = stack.enter_context(Path(stderr_log).open("wb")) if stderr_log else subprocess.STDOUT
        try:
            process = subprocess.Popen(list(map(str, arguments)), cwd=cwd, env=env, stdout=output,
                                       stderr=error, start_new_session=True)
        except OSError as failure:
            output.write((str(failure) + "\n").encode())
            output.flush()
            return {"status": "tool-error", "reason": "checker could not start", "errno": failure.errno,
                    "exit_code": None, "log": str(log), "log_sha256": file_hash(log),
                    "command": list(map(str, arguments)), "cwd": str(cwd)}
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            return {"status": "unproved", "reason": "checker time limit", "exit_code": None,
                    "log": str(log), "log_sha256": file_hash(log), "command": list(map(str, arguments)), "cwd": str(cwd)}
        except BaseException:
            # The checker has its own session, so terminal interruption of the
            # caller does not terminate it or its descendants.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise
    return {"status": "checked" if code == 0 else "unproved" if code in {1, 3} else "tool-error",
            "exit_code": code, "log": str(log), "log_sha256": file_hash(log), "command": list(map(str, arguments)), "cwd": str(cwd)}


@dataclass(frozen=True)
class ProofTools:
    rattle_root: Path
    antt: Path
    antt_core: Path
    bazel: Path
    timeout: int = 1800
    backend: BackendConfig = DEFAULT_BACKEND
    build_resources: BuildResources = DEFAULT_BUILD_RESOURCES

    @property
    def antt_root(self):
        return self.rattle_root.parent / "antt"

    def identity(self, lock, *, proof_scope="full"):
        config = backend_identity(self.backend)
        resources = build_resource_settings(self.build_resources)
        repository = self.rattle_root.parent
        git = ["git", "-c", "safe.directory=" + str(repository.resolve()), "-C", str(repository)]
        revision = subprocess.run([*git, "rev-parse", "HEAD"],
                                  text=True, capture_output=True, check=True).stdout.strip()
        dirty = subprocess.run([*git, "status", "--porcelain", "--untracked-files=no"],
                               text=True, capture_output=True, check=True).stdout
        if revision != lock["rattle"]["revision"] or revision != lock["antt"]["revision"] or dirty:
            raise VerificationError("proof repository must be clean and match the pinned Rattle/AnTT revision")
        binaries = {"antt": self.antt, "antt-core": self.antt_core}
        if proof_scope == "full":
            binaries.update(rattle=self.rattle_root / "build/rattle", bazel=self.bazel)
        identities = {name: {"file": str(path.resolve()), "sha256": file_hash(path)} for name, path in binaries.items()}
        if proof_scope == "full" and identities["bazel"]["sha256"] != lock["bazel"]["sha256"]:
            raise VerificationError("Bazel binary does not match the pinned toolchain lock")
        library = {str(path.relative_to(self.antt_root)): file_hash(path)
                   for path in sorted((self.antt_root / "lib").rglob("*"))
                   if path.is_file() and path.suffix in {".antt", ".json"}}
        return {"repository_revision": revision, "repository_dirty": False, "proof_scope": proof_scope,
                "backend": config,
                **({"build_resources": resources} if self.build_resources != DEFAULT_BUILD_RESOURCES else {}),
                "backend_rules": {name: file_hash(self.rattle_root / name) for name in
                                  ("bazel/rules.bzl", "bazel/proofs.bzl", "compiler/backend/build/src/lib.rt")},
                "antt_library": library,
                "binaries": identities, "rust_toolchain": lock["rust_toolchain"],
                "trust": "pinned repository, installed checker binaries, Rust build and Bazel driver"}

    def check_counterexample(self, project):
        project = Path(project).resolve()
        paths = (project / "src/Lib.antt", project / "antt-project.json")
        before = {str(path): file_hash(path) for path in paths}
        cache = project / "proof-cache"
        cache.mkdir()
        checks = {"elaboration": invoke([self.antt, "check", "src"], project, project / "antt.log",
                  timeout=self.timeout, environment={"ANTT_CACHE_DIR": str(cache)})}
        if checks["elaboration"]["status"] == "checked":
            checks["kernels"] = invoke([self.antt_core, "--kernel", "both", "--allow-native-ext", "nat",
                "--show", "counterevidence.checked_counterexample", cache], project, project / "antt-core.log", timeout=self.timeout)
            if checks["kernels"]["status"] == "checked":
                text = (project / "antt-core.log").read_text()
                if '"counterevidence.checked_counterexample"' not in text or "axioms: none" not in text:
                    checks["kernels"].update(status="tool-error", reason="missing exact counterexample or no-axioms receipt")
        if before != {str(path): file_hash(path) for path in paths}:
            raise VerificationError("counterexample inputs changed during checking")
        statuses = {check["status"] for check in checks.values()}
        status = "tool-error" if "tool-error" in statuses else "unproved" if "unproved" in statuses else "checked"
        return {"status": status, "checks": checks,
                "generated_inputs": before}

    def check(self, project, *, manifest=None, proof_scope="full"):
        project = Path(project).resolve()
        config = backend_identity(self.backend)
        resources = build_resource_settings(self.build_resources)
        if manifest is not None and manifest.backend != self.backend:
            raise VerificationError("generated manifest and concrete proof driver select different backends")
        build = project / "BUILD.bazel"
        if build.exists():
            text = build.read_text()
            if manifest is None and text in {RATTLE_BUILD_FILE, LEGACY_BUILD_FILE}:
                # Preserve the low-level development API using only known safe templates.
                build.write_text(rattle_build_file(self.backend))
            elif text != rattle_build_file(self.backend):
                raise VerificationError("build does not select the exact concrete proved backend")
        elif proof_scope == "full":
            raise VerificationError("full verification requires a proved executable build")
        module = project / "MODULE.bazel"
        if (module.exists() or proof_scope == "full") and (not module.is_file() or module.read_text() != rattle_module_file(self.rattle_root)):
            raise VerificationError("generated module must use the concrete pinned Rattle repository")
        before = snapshot(project, proof_scope=proof_scope)
        cache = project / "proof-cache"
        cache.mkdir()  # fresh, private: never use a previous accepted theorem
        antt = invoke([self.antt, "check", "src"], project / "antt", project / "antt.log",
                      timeout=self.timeout, environment={"ANTT_CACHE_DIR": str(cache)})
        checks = {"source_contract": antt}
        obligations = manifest.source_contracts if manifest else ("obligations.source_contract",)
        if antt["status"] == "checked":
            for index, obligation in enumerate(obligations):
                name = "source_contract_kernel" if index == 0 else "kernel:" + obligation
                log = project / ("antt-core.log" if index == 0 else "antt-core-" + str(index) + ".log")
                checks[name] = invoke(
                    [self.antt_core, "--kernel", "both", "--allow-native-ext", "nat", "--show", obligation, cache],
                    project, log, timeout=self.timeout)
                if checks[name]["status"] == "checked":
                    text = log.read_text()
                    if '"' + obligation + '"' not in text or "axioms: none" not in text:
                        checks[name].update(status="tool-error", reason="missing exact theorem or no-axioms receipt")
        # The Rattle function's contract is the IR interpreter equality. A
        # successful standalone source contract cannot replace this MIR proof.
        if proof_scope == "full":
            cache_args = _dependency_arguments(project, self.backend)
            workspace, output_root, package = _bazel_project(project, before)
            label = f"//{package}:checked"
            bazel = [self.bazel, "--batch", "--ignore_all_rc_files", "--output_user_root=" + str(output_root)]
            checks["ir_to_rattle_mir"] = invoke(
                [*bazel,
                 "build", "--repo_contents_cache=", "--define=checked=off",
                 *cache_args, *build_resource_arguments(self.build_resources), label],
                workspace, project / "rattle.log", timeout=self.timeout)
        else:
            checks["ir_to_rattle_mir"] = {"status": "unproved", "reason": "source-contract assessment only; MIR was not checked"}
        if before != snapshot(project, proof_scope=proof_scope):
            raise VerificationError("generated inputs changed during proof checking")
        if checks["ir_to_rattle_mir"]["status"] == "checked":
            _check_bazel_inputs(workspace, package, before)
            binaries = workspace / "bazel-bin" / package
            output = binaries / "checked"
            theorem = binaries / "checked.theorem"
            verdict = binaries / "checked.verdict"
            if any(not p.is_file() or not p.stat().st_size for p in (output, theorem, verdict)):
                raise VerificationError("successful Rattle invocation produced no executable/theorem/verdict")
            if file_hash(output) != file_hash(verdict):
                raise VerificationError("published executable differs from the checked verdict artifact")
            graph = project / "rattle-actions.json"
            stderr = project / "rattle-actions.stderr.log"
            capture = invoke(
                [*bazel,
                 "aquery", "--repo_contents_cache=", "--define=checked=off", "--output=jsonproto", "--include_artifacts=true",
                 "--include_commandline=true", "--include_param_files=true", f"deps({label})"],
                workspace, graph, timeout=self.timeout, stderr_log=stderr)
            capture.update(stderr_log=str(stderr), stderr_log_sha256=file_hash(stderr))
            checks["backend_action_graph"] = capture
            if capture["status"] == "checked":
                try:
                    capture["selected_verdict"] = validate_verdict_action_graph(
                        graph, self.backend, package=package, require_no_cache=bool(cache_args))
                except ValueError as error:
                    capture.update(status="tool-error", reason=str(error))
            _check_bazel_inputs(workspace, package, before)
            if before != snapshot(project, proof_scope=proof_scope):
                raise VerificationError("generated inputs changed during backend capture")
            checks["ir_to_rattle_mir"]["artifacts"] = {str(p.relative_to(workspace)): file_hash(p) for p in (output, theorem, verdict)}
            # Bazel convenience links contain absolute container paths. Retain
            # regular files so a later host-side audit can inspect the actual
            # artifacts after the proof container has gone away.
            retained = project / "checked-artifacts"
            retained.mkdir()
            receipts = {}
            for path in (output, theorem, verdict):
                destination = retained / path.name
                shutil.copyfile(path, destination)
                expected = checks["ir_to_rattle_mir"]["artifacts"][str(path.relative_to(workspace))]
                if file_hash(destination) != expected or file_hash(path) != expected:
                    raise VerificationError("checked artifact changed during retention")
                receipts[str(destination.relative_to(project))] = expected
            checks["ir_to_rattle_mir"]["retained_artifacts"] = receipts
        statuses = {c["status"] for c in checks.values()}
        outcome = "tool-error" if "tool-error" in statuses else "unproved" if "unproved" in statuses else "proved"
        return {"outcome": outcome, "checks": checks, "generated_inputs": before, "backend": config,
                **({"build_resources": resources} if self.build_resources != DEFAULT_BUILD_RESOURCES else {})}


def _copy_scalar_identity(identity):
    """Copy the mutable maps in the built-in strategy identity, sharing immutable leaves."""
    implementation = identity["implementation"]
    return {**identity, "implementation_source": identity["implementation_source"].copy(),
            "implementation": {**implementation, "files": implementation["files"].copy()}}


def provenance(ir, profile, function, contract, contracts, tools, *, strategy=None, source_evidence=None,
               checked_targets=None, backend_snapshot=None, strategy_snapshot=None):
    """Bind one target. Callers supplying verifier or scalar snapshots must recheck them."""
    backend = (implementation_identity() if backend_snapshot is None
               else {**backend_snapshot, "files": backend_snapshot["files"].copy()})
    data = {"source_revision": ir["source_revision"], "source_dirty": ir["source_dirty"],
            "target_id": function["id"], "source_fingerprint": function["source_fingerprint"],
            "dependency_fingerprint": function["dependency_fingerprint"], "ir_fingerprint": function["ir_fingerprint"],
            "contract_fingerprint": contract["contract_fingerprint"], "contract": contract,
            "type_contracts": contracts["types"], "profile_id": profile["id"],
            "profile_input_fingerprint": profile["input_fingerprint"], "profile_definitions": ir["profile_definitions"],
            "toolchain": ir["toolchain"], "tools": tools, "extractor": ir["implementation"],
            "backend": backend, "external_assumptions": function["assumptions"]}
    if strategy is not None:
        data["strategy"] = (strategy_identity(strategy) if strategy_snapshot is None
                            else _copy_scalar_identity(strategy_snapshot))
        data["external_assumptions"] = sorted(set(data["external_assumptions"]) | set(data["strategy"]["external_assumptions"]))
    if source_evidence is not None:
        data["source_evidence"] = source_evidence
    if checked_targets is not None:
        data["checked_targets"] = [list(pair) for pair in checked_targets]
    return {**data, "fingerprint": digest(data)}


def source_inputs(source_root, compilation_database, profiles, toolchain_lock, *, extension=None,
                  selected_definitions=None, source_evidence=None, evidence_stage="capture",
                  evidence_directory=None, native_lifecycle_owners=None,
                  native_lifecycle_receipts=None, **options):
    owners = () if native_lifecycle_owners is None else copy.deepcopy(native_lifecycle_owners)
    selection = {} if selected_definitions is None else {"selected_definitions": copy.deepcopy(selected_definitions)}
    if owners:
        selection['native_lifecycle_owners'] = owners
        if source_evidence is None or not callable(getattr(source_evidence, 'ingest_extractor_evidence', None)):
            raise VerificationError('native lifecycle extraction requires installed source evidence ingestion')
    # Validate the immutable selection even when it is empty/malformed.
    current_implementation(extension=extension, native_lifecycle_owners=owners,
                           selected_definitions=selection.get('selected_definitions', ()))
    if native_lifecycle_receipts is not None and (type(native_lifecycle_receipts) is not list or native_lifecycle_receipts):
        raise VerificationError('native lifecycle receipts require a fresh empty plain list')
    if native_lifecycle_receipts is not None and not owners:
        raise VerificationError('native lifecycle receipt sink requires selected owners')
    receipts = [] if native_lifecycle_receipts is None else native_lifecycle_receipts
    with capture_evidence(source_evidence, extension, evidence_stage, evidence_directory) as stage:
        expected_implementation = current_implementation(extension=extension, **selection)
        original = inventory(source_root, compilation_database, profiles, toolchain_lock, **options)
        contracts = lint(original, library=options.get("library"))
        if contracts["status"] != "passed":
            raise VerificationError("contract lint failed: " + json.dumps(contracts["diagnostics"]))
        try:
            if extension is None and not owners and _can_reparse_inventory(original, options):
                # Keep contracts independent of the inventory locations exposed in IR.
                contracts = copy.deepcopy(contracts)
                ir = _extract_ir(original, source_root, compilation_database, profiles, toolchain_lock,
                                 **selection, **options)
            else:
                ir = extract_ir(source_root, compilation_database, profiles, toolchain_lock,
                                extension=extension, **selection,
                                **({'native_lifecycle_receipts': receipts} if owners else {}), **options)
        except _InventoryChanged as error:
            raise VerificationError(str(error)) from error
        except BaseException as error:
            if owners and stage is not None:
                try:
                    stage.retain_extractor_evidence('native-lifecycle', receipts)
                except BaseException as retention_error:
                    error.add_note('native lifecycle raw retention also failed: ' + repr(retention_error))
            raise
        if stage is not None:
            stage.ir = ir
            if owners:
                stage.ingest_extractor_evidence('native-lifecycle', receipts)
        if ir["implementation"] != expected_implementation:
            raise VerificationError("extractor implementation changed")
        joined = {(entry["profile_id"], entry["target_id"]): entry for entry in contracts["contracts"]}
        for profile in ir["profiles"]:
            for function in profile["functions"]:
                entry = joined.get((profile["id"], function["id"]))
                if entry is None or any(entry[key] != function[key] for key in ("source_fingerprint", "dependency_fingerprint")):
                    raise VerificationError("stale or missing canonical contract/IR join")
        return ir, contracts, joined


def _checked_target_selection(value):
    """Copy dispatch configuration; never change extraction or annotation scope."""
    if value is None:
        return None
    if type(value) not in {list, tuple}:
        raise VerificationError("checked targets must be a plain list or tuple")
    rows = tuple(value)
    if any(type(pair) not in {list, tuple} for pair in rows):
        raise VerificationError("checked targets must contain plain pair lists or tuples")
    copied = tuple(tuple(pair) for pair in rows)
    if (not copied or any(len(pair) != 2 or type(pair[0]) is not str or not pair[0]
                   or type(pair[1]) is not str or not re.fullmatch(r"clang:[0-9a-f]{64}", pair[1])
                   for pair in copied)):
        raise VerificationError("checked targets must be nonempty exact (profile ID, canonical target ID) pairs")
    if len(set(copied)) != len(copied):
        raise VerificationError("checked targets must be distinct")
    return copied


def _validate_checked_targets(selection, ir, contracts, joined):
    """Validate the entire selection before any generator or proof tool runs."""
    if selection is None:
        return
    profiles = {profile["id"]: profile for profile in ir["profiles"]}
    inventoried = {profile["id"]: profile for profile in contracts["profiles"]}
    functions = {(profile["id"], item["id"]): item
                 for profile in ir["profiles"] for item in profile["functions"]}
    for profile_id, target_id in selection:
        profile, original = profiles.get(profile_id), inventoried.get(profile_id)
        if profile is None or original is None:
            raise VerificationError("checked target has an unknown profile: " + profile_id)
        if profile["status"] != "extracted" or original["status"] != "inventoried":
            raise VerificationError("checked target profile is unexamined or unavailable: " + profile_id)
        function = functions.get((profile_id, target_id))
        contract = joined.get((profile_id, target_id))
        if function is None or contract is None:
            raise VerificationError("checked target is not an inventoried function with a canonical contract: " + target_id)
        if (contract["status"] != "ready" or function["extraction_status"] != "extracted"
                or function["closure_status"] != "extracted"):
            raise VerificationError("checked target contract or complete IR closure is not ready: " + target_id)


def _verification_status(report, ir, checked_target_set, proof_scope):
    scope_selected = checked_target_set is None or checked_target_set == {
        (profile["id"], function["id"]) for profile in ir["profiles"] for function in profile["functions"]}
    complete = scope_selected and any(p["functions"] for p in report["profiles"]) and all(
        p["status"] in {"checked", "unexamined"} and all(f["outcome"] in {"proved", "conditional"} for f in p["functions"])
        for p in report["profiles"])
    status = ("conditional" if report["external_assumptions"] else "proved") if complete else "incomplete"
    return status if proof_scope == "full" else "unproved"


def _verify(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
           selected_profiles=None, include_prefixes=(".",), exclude_prefixes=(), library=None, counterexamples=None,
           parse_excluded_translation_units=False, strategy=None, proof_scope="full", selected_definitions=None,
           source_evidence=None, native_lifecycle_owners=None, checked_targets=None):
    """Extract actual current C++ and check generated obligations with real tools.

    No API accepts a handwritten Rattle program as evidence for original source.
    Failure returns no previous successful evidence. Each target is checked afresh.
    """
    if proof_scope not in {"full", "source-contracts"}:
        raise VerificationError("unknown verification proof scope")
    if type(tools) is not ProofTools or tools.timeout < 1:
        raise VerificationError("verification requires the concrete proof tool driver and a positive timeout")
    if counterexamples is not None and (not isinstance(counterexamples, dict) or any(not isinstance(key, str) or not isinstance(value, list) for key, value in counterexamples.items())):
        raise VerificationError("counterexamples must map canonical IDs to argument lists")
    checked_targets = _checked_target_selection(checked_targets)
    checked_target_set = None if checked_targets is None else frozenset(checked_targets)
    default_scalar = strategy is None
    loaded = loaded_scalar_sources() if default_scalar else {}
    strategy = ScalarStrategy() if default_scalar else strategy
    backend_before = implementation_identity()
    strategy_before = strategy_identity(strategy)
    for name, source_hash in loaded.items():
        path = name if name.startswith("shared/") else "verification/" + name
        if (backend_before["files"].get(path) != source_hash
                or strategy_before["implementation"]["files"].get(name) != source_hash
                or (name == "strategy.py" and strategy_before["implementation_source"]["sha256"] != source_hash)):
            raise VerificationError(f"loaded {path} does not match the captured identities")
    # Injected strategies can have mutable configuration and need per-target validation.
    snapshots = {"backend_snapshot": backend_before, "strategy_snapshot": strategy_before} if default_scalar else {}

    def validate_scalar(source):
        # Check the actual bytes read by the generator before AnTT's required LF normalization.
        nonlocal expected_scalar
        installed = hashlib.sha256(source).hexdigest()
        if (backend_before["files"].get("verification/Scalar.antt") != installed
                or strategy_before["implementation"]["files"]["Scalar.antt"] != installed):
            raise VerificationError("installed Scalar.antt does not match the captured identities")
        expected_scalar = installed
        if b"\r" in source:
            normalized = source.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
            expected_scalar = hashlib.sha256(normalized).hexdigest()

    generator_options = {"validate_scalar": validate_scalar} if default_scalar else {}
    native_lifecycle_owners = () if native_lifecycle_owners is None else copy.deepcopy(native_lifecycle_owners)
    selected_definitions = None if selected_definitions is None else copy.deepcopy(selected_definitions)
    current_implementation(extension=getattr(strategy, 'extension', None),
                           selected_definitions=() if selected_definitions is None else selected_definitions,
                           native_lifecycle_owners=native_lifecycle_owners)
    if native_lifecycle_owners and (source_evidence is None or not callable(getattr(source_evidence, 'ingest_extractor_evidence', None))):
        raise VerificationError('native lifecycle verification requires installed source evidence ingestion')
    directory = Path(output_directory).resolve()
    if directory.exists():
        raise VerificationError("output directory must be fresh")
    directory.mkdir(parents=True)
    options = {"selected_profiles": selected_profiles, "include_prefixes": include_prefixes,
               "exclude_prefixes": exclude_prefixes, "library": library,
               "parse_excluded_translation_units": parse_excluded_translation_units,
               "extension": getattr(strategy, "extension", None), "selected_definitions": selected_definitions,
               "native_lifecycle_owners": native_lifecycle_owners}
    evidence_options = ({"source_evidence": source_evidence, "evidence_stage": "initial",
                         "evidence_directory": directory / "source-evidence/initial"}
                        if source_evidence is not None else {})
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles, toolchain_lock,
                                         **options, **evidence_options)
    initial_evidence = stage_reference(evidence_options["evidence_directory"]) if evidence_options else None
    if ir["semantics"] != strategy.semantics or ir["schema_version"] != strategy.schema_version:
        raise VerificationError("verification strategy does not match the extracted IR dialect")
    _validate_checked_targets(checked_targets, ir, contracts, joined)
    lock = json.loads(Path(toolchain_lock).read_text())
    identity = tools.identity(lock, proof_scope=proof_scope)
    inputs_fingerprint = digest({"ir": ir, "contracts": contracts})
    (directory / "input-ir.json").write_text(json.dumps(ir, indent=2) + "\n")
    (directory / "input-contracts.json").write_text(json.dumps(contracts, indent=2) + "\n")
    report = {"schema_version": 1, "kind": "checked-verification" if proof_scope == "full" else "source-contract-assessment",
        "proof_scope": proof_scope, "trusted_components": [
        *ir["trusted_components"], "selected strategy IR reification and declared semantics",
        "Rattle source-to-MIR frontend", "AnTT elaborator and both kernels", "installed proof binaries and build drivers"],
        "external_assumptions": sorted(set(strategy_before["external_assumptions"]) | {
            assumption for profile in ir["profiles"] for function in profile["functions"] for assumption in function["assumptions"]}),
        "progress": "no bounded-safety, termination or eventual-completion claims are inferred",
        "inputs_fingerprint": inputs_fingerprint, "strategy": strategy_before, "backend": identity["backend"], "profiles": []}
    if "selected_definitions" in ir:
        report["selected_definitions"] = ir["selected_definitions"]
    if "native_lifecycle_owners" in ir:
        report["native_lifecycle_owners"] = ir["native_lifecycle_owners"]
    if checked_targets is not None:
        report["checked_targets"] = [list(pair) for pair in checked_targets]
    for profile in ir["profiles"]:
        result = {"id": profile["id"], "status": "checked" if profile["status"] == "extracted" else profile["status"], "reason": profile["reason"], "functions": []}
        report["profiles"].append(result)
        for function in profile["functions"]:
            contract = joined[profile["id"], function["id"]]
            binding = provenance(ir, profile, function, contract, contracts, identity, strategy=strategy,
                                 source_evidence=initial_evidence, checked_targets=checked_targets, **snapshots)
            item = {"target_id": function["id"], "qualified_name": function["qualified_name"],
                    "source": function["owner"], "annotation_status": contract["status"],
                    "binding": binding, "outcome": "unproved", "checks": {}}
            result["functions"].append(item)
            if checked_target_set is not None and (profile["id"], function["id"]) not in checked_target_set:
                item["reason"] = "not selected for proof checking"
                continue
            if contract["status"] != "ready":
                item["reason"] = "contract is pending"
                continue
            if function["closure_status"] != "extracted":
                item.update(outcome="unsupported", reason="IR dependency closure is " + function["closure_status"])
                continue
            if any(dependency["used_as_axiom"] for dependency in function["dependencies"]):
                raise VerificationError("an internal dependency cannot become an unchecked axiom")
            unknown_assumptions = set(function["assumptions"]) - set(strategy_before["external_assumptions"])
            if unknown_assumptions:
                item.update(outcome="unsupported", reason="no validated boundary for external assumptions: " + ", ".join(sorted(unknown_assumptions)))
                continue
            project = directory / binding["fingerprint"]
            try:
                generator = strategy.generate
                if proof_scope == "source-contracts":
                    generator = getattr(strategy, "generate_source_contracts", generator)
                if not callable(generator):
                    raise VerificationError("selected strategy has no generator for this proof scope")
                expected_scalar = None
                manifest = generator(ir, profile["id"], function["id"], contract, contracts,
                                     project, tools.rattle_root, tools.antt_root, **generator_options)
                manifest = select_backend(manifest, backend=tools.backend, semantics=ir["semantics"], project=project,
                                  proof_scope=proof_scope,
                                  input_fingerprint=verification_input_fingerprint(
                                      ir, profile["id"], function["id"], contract, contracts))
                generated_inputs = snapshot(project, proof_scope=proof_scope)
                if set(manifest.files) != set(generated_inputs):
                    raise VerificationError("manifest does not enumerate the generated proof inputs")
                if default_scalar and (
                    expected_scalar is None
                    or generated_inputs.get("specs/Scalar.antt") != expected_scalar
                    or generated_inputs.get("specification/src/Scalar.antt") != expected_scalar
                ):
                    raise VerificationError("generated Scalar.antt does not match the captured identities")
                if digest({"ir": ir, "contracts": contracts}) != inputs_fingerprint:
                    raise VerificationError("generator modified its actual source inputs")
            except Unsupported as error:
                item.update(outcome="unsupported", reason=str(error))
                continue
            (project / "binding.json").write_text(json.dumps(binding, indent=2) + "\n")
            (project / "manifest.json").write_text(json.dumps(asdict(manifest), indent=2) + "\n")
            item["manifest"] = asdict(manifest)
            item.update(tools.check(project, manifest=manifest, proof_scope=proof_scope))
            if default_scalar and item["generated_inputs"] != generated_inputs:
                raise VerificationError("generated inputs changed before proof checking")
            if item["outcome"] == "proved" and binding["external_assumptions"]:
                item["outcome"] = "conditional"
            witness = (counterexamples or {}).get(function["id"])
            if witness is not None and item["outcome"] == "unproved" and item["checks"]["ir_to_rattle_mir"]["status"] == "checked":
                counterexample_generator = getattr(strategy, "generate_counterexample", None)
                if not callable(counterexample_generator):
                    item["counterevidence"] = {"status": "unproved", "reason": "strategy has no counterexample generator"}
                else:
                    evidence_project = counterexample_generator(ir, profile["id"], function["id"], contract, contracts,
                                                                project, witness, tools.antt_root)
                    evidence = tools.check_counterexample(evidence_project)
                    if item["generated_inputs"] != snapshot(project):
                        raise VerificationError("generated IR/program changed during counterexample checking")
                    item["counterevidence"] = {"arguments": witness, **evidence}
                    if evidence["status"] == "checked":
                        item["outcome"] = "violated"
            item["obligations"] = {"source_contract": str(project / "antt/src/Lib.antt"),
                                   "ir_to_rattle_mir": str(project / "src/main.rt") if (project / "src/main.rt").is_file() else None}
            (project / "result.json").write_text(json.dumps(item, indent=2) + "\n")
    final_options = ({"source_evidence": source_evidence, "evidence_stage": "final",
                      "evidence_directory": directory / "source-evidence/final"}
                     if source_evidence is not None else {})
    current_ir, current_contracts, _ = source_inputs(source_root, compilation_database, profiles, toolchain_lock,
                                                   **options, **final_options)
    if initial_evidence is not None:
        final_evidence = stage_reference(final_options["evidence_directory"])
        validate_history(initial_evidence, final_evidence)
        report["source_evidence"] = {"initial": initial_evidence, "final": final_evidence,
                                     "manifest": str(directory / "source-evidence/manifest.json"),
                                     "proof_status": "unproved"}
    if (digest({"ir": current_ir, "contracts": current_contracts}) != inputs_fingerprint
            or identity != tools.identity(lock, proof_scope=proof_scope) or implementation_identity() != backend_before
            or strategy_identity(strategy) != strategy_before):
        raise VerificationError("source, contract, dependency or proof tool changed during verification")
    report["status"] = _verification_status(report, ir, checked_target_set, proof_scope)
    if source_evidence is None:
        (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def verify(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
           selected_profiles=None, include_prefixes=(".",), exclude_prefixes=(), library=None, counterexamples=None,
           parse_excluded_translation_units=False, strategy=None, proof_scope="full", selected_definitions=None,
           source_evidence=None, native_lifecycle_owners=None, checked_targets=None):
    """Check fresh source, preserving both raw extension capture stages if selected."""
    directory = Path(output_directory).resolve()
    # Never append an evidence manifest to an earlier run, including a failed run.
    if directory.exists():
        raise VerificationError("output directory must be fresh")
    try:
        report = _verify(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
                         selected_profiles=selected_profiles, include_prefixes=include_prefixes,
                         exclude_prefixes=exclude_prefixes, library=library, counterexamples=counterexamples,
                         parse_excluded_translation_units=parse_excluded_translation_units, strategy=strategy,
                         proof_scope=proof_scope, selected_definitions=selected_definitions,
                         source_evidence=source_evidence, native_lifecycle_owners=native_lifecycle_owners,
                         checked_targets=checked_targets)
    except BaseException as error:
        if source_evidence is not None:
            try:
                retain_run_index(directory / "source-evidence", error=error)
            except BaseException as retention_error:
                error.add_note("source evidence index retention failed: " + repr(retention_error))
        raise
    if source_evidence is not None:
        retain_run_index(directory / "source-evidence")
        (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def assess_source_contracts(*arguments, **options):
    """Real fresh-source/kernel component checks, always without a MIR verdict.

    This is development evidence, never accepted full-environment verification
    or a source-linked proved/violated result. Use verify's default full scope
    for the actual source-contract plus IR-to-Rattle correspondence gate.
    """
    if "proof_scope" in options:
        raise VerificationError("source-contract assessment has a fixed incomplete proof scope")
    return verify(*arguments, proof_scope="source-contracts", **options)
