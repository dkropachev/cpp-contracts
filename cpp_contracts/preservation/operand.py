"""Check original scalar AST against an existing, literal source operand.

Imported operands are interpreted by the real checker. Their input digests bind
provenance; they never establish the semantic equality. Results are components,
not a compiler, ABI, backend or process verdict.
"""

import json
from pathlib import Path
import re

from cpp_contracts.verification.check import VerificationError, file_hash

from .check import AnTTTools, assess, implementation_identity, require_current_inputs
from .generate import AstModel, generate


SEMANTICS = "cpp-contracts.ast-scalar-operand.v1"


def _files(directory):
    raw = Path(directory)
    if raw.is_symlink() or not raw.is_dir():
        raise VerificationError("imported operand package is missing or indirect")
    root = raw.resolve()
    files = {}
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise VerificationError("imported operand package must not redirect through symlinks")
        if path.is_file():
            if not path.resolve().is_relative_to(root):
                raise VerificationError("imported operand file escapes its package")
            files[str(path.relative_to(root))] = file_hash(path)
    return files


def _configuration(operand_directory, operand_namespace, original_ir, original_binding, profile_id, target_id):
    if not isinstance(operand_namespace, str) or not re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", operand_namespace):
        raise VerificationError("operand namespace must be an explicit qualified module name")
    if not isinstance(profile_id, str) or not isinstance(target_id, str):
        raise VerificationError("operand join needs an explicit canonical target and profile")
    return {"operand_directory": str(Path(operand_directory).resolve()), "operand_namespace": operand_namespace,
            "original_ir": str(Path(original_ir).resolve()), "original_binding": str(Path(original_binding).resolve()),
            "profile_id": profile_id, "target_id": target_id}


def _literal_inputs(configuration):
    operand = Path(configuration["operand_directory"])
    if operand.is_symlink() or not operand.is_dir():
        raise VerificationError("literal operand directory is missing or indirect")
    paths = [operand / "Lib.antt", operand / "Scalar.antt",
             Path(configuration["original_ir"]), Path(configuration["original_binding"])]
    for path in paths:
        if path.is_symlink() or not path.is_file():
            raise VerificationError("literal operand input is missing or indirect")
    return {str(path): file_hash(path) for path in paths}


def _join(source_ir, source_contracts, configuration):
    """Validate an actual fresh extraction, never a caller-authored AST."""
    original = json.loads(Path(configuration["original_ir"]).read_text())
    binding = json.loads(Path(configuration["original_binding"]).read_text())
    pid, fid = configuration["profile_id"], configuration["target_id"]
    try:
        profile = next(p for p in source_ir["profiles"] if p["id"] == pid)
        old_profile = next(p for p in original["profiles"] if p["id"] == pid)
        function = next(f for f in profile["functions"] if f["id"] == fid)
        old_function = next(f for f in old_profile["functions"] if f["id"] == fid)
        contract = next(c for c in source_contracts["contracts"] if c["profile_id"] == pid and c["target_id"] == fid)
    except StopIteration as error:
        raise VerificationError("operand target/profile is missing from the actual source context") from error
    if (profile.get("status") != "extracted" or old_profile.get("status") != "extracted"
            or function.get("closure_status") != "extracted"
            or binding["target_id"] != fid or binding["profile_id"] != pid or function != old_function
            or contract != binding["contract"]
            or contract["contract_fingerprint"] != binding.get("contract_fingerprint")
            or source_contracts["types"] != binding.get("type_contracts")
            or source_ir["source_revision"] != binding["source_revision"]
            or source_ir["source_dirty"] != binding["source_dirty"]
            or source_ir["toolchain"] != binding["toolchain"]
            or source_ir["profile_definitions"] != binding.get("profile_definitions")
            or source_ir["implementation"] != binding.get("extractor")
            or profile["input_fingerprint"] != binding["profile_input_fingerprint"]
            or profile["input_fingerprint"] != old_profile["input_fingerprint"]
            or any(function[k] != binding[k] for k in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint"))):
        raise VerificationError("operand source IR, typed contract or observing context differs from the fresh source")
    return function, contract, binding


def _project(observation, function, contract, directory, tools, configuration, literal_inputs):
    generate(observation, function, contract, directory, tools.antt_root)
    directory = Path(directory)
    names = configuration["operand_namespace"].split(".")
    package = directory / "imported" / names[0]
    module = package / "src"
    module.mkdir(parents=True)
    for name in names[1:]:
        (module / "Lib.antt").write_text("pub mod " + name + "\n")
        module = module / name
        module.mkdir()
    operand = Path(configuration["operand_directory"])
    for name in ("Lib.antt", "Scalar.antt"):
        (module / name).write_bytes((operand / name).read_bytes())
        if file_hash(module / name) != literal_inputs[str(operand / name)]:
            raise VerificationError("literal operand changed while its modules were captured")
    if (module / "Scalar.antt").read_bytes() != Path(__file__).parents[1].joinpath("verification/Scalar.antt").read_bytes():
        raise VerificationError("operand scalar interpretation differs from the installed public semantics")
    (package / "antt-project.json").write_text(json.dumps({"name": names[0], "mounts": {
        "std": str(tools.antt_root / "lib"), "native": str(tools.antt_root / "lib/native")},
        "native-extensions": ["nat"]}, indent=2))
    config = json.loads((directory / "antt-project.json").read_text())
    if names[0] in {*config["mounts"], "preservation"}:
        raise VerificationError("operand namespace collides with the relation's existing modules")
    config["mounts"][names[0]] = str(package)
    (directory / "antt-project.json").write_text(json.dumps(config, indent=2))
    model = AstModel(observation)
    params = ["p" + str(i) for i in range(len(model.parameters))]
    environment = "0"
    for i, param in reversed(list(enumerate(params))):
        environment = f"cond (eqb index {i}) {param} ({environment})"
    binders = " ".join(f"({p} : ℕ) →" for p in params)
    bounds = " ".join(f"{p} < {2 ** (8 * node['type']['bytes'])} →" for p, node in zip(params, model.parameters))
    env = "(λ index. " + environment + ")"
    application = "actual_operand_source" + (" " + " ".join(params) if params else "")
    arguments = " ".join(params + ["h" + str(i) for i in range(len(params))])
    lib = directory / "src/Lib.antt"
    text = "from " + configuration["operand_namespace"] + " use source as actual_operand_source\n" + lib.read_text()
    for name, expression in (("ast_to_operand", "execute source_ast"), ("ir_to_operand", "run verification_ir")):
        text += f"\n{name} : {binders} {bounds} {expression} {env} ≡ {application}\n"
        text += f"{name} {arguments} = refl\n"
    lib.write_text(text)
    metadata_path = directory / "inputs.json"
    metadata = json.loads(metadata_path.read_text())
    metadata.update(required_theorems=["preservation.ast_to_ir", "preservation.ast_to_operand", "preservation.ir_to_operand"],
                    literal_operand=configuration, imported_inputs=_files(package))
    metadata_path.write_text(json.dumps(metadata, indent=2))
    before = _files(package)
    result = tools.check(directory)
    if _files(package) != before:
        raise VerificationError("imported operand modules changed during checking")
    result["imported_inputs"] = before
    result["imported_package"] = str(package)
    (directory / "receipt.json").write_text(json.dumps(result, indent=2))
    return result


def assess_scalar_operand(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
                          operand_directory, operand_namespace, original_ir, original_binding, profile_id, target_id,
                          **source_options):
    """Fresh source to literal operand component, with every observing context.

    ``operand_directory`` contains the actual Lib.antt and Scalar.antt inputs.
    The original IR/binding files are compared with fresh extraction, while
    semantic equality is checked against imported module bytes. The full source
    assessment retains all targets. Successful joins still return global unproved.
    """
    if type(tools) is not AnTTTools or tools.timeout < 1:
        raise VerificationError("scalar operand checking requires concrete AnTTTools")
    configuration = _configuration(operand_directory, operand_namespace, original_ir, original_binding, profile_id, target_id)
    literal_before = _literal_inputs(configuration)
    implementation = implementation_identity(semantics=SEMANTICS)
    directory = Path(output_directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    request = (source_root, compilation_database, profiles, toolchain_lock)
    source = assess(*request, directory / "source-assessment", tools, **source_options)
    ir = json.loads((directory / "source-assessment/input-ir.json").read_text())
    contracts = json.loads((directory / "source-assessment/input-contracts.json").read_text())
    ast = json.loads((directory / "source-assessment/input-ast.json").read_text())
    function, contract, binding = _join(ir, contracts, configuration)
    observations = [o for p in ast["profiles"] if p["id"] == profile_id for o in p["observations"] if o["target_id"] == target_id]
    if not observations or sorted(o["context"] for o in observations) != sorted(function["observing_contexts"]):
        raise VerificationError("operand join is missing actual source observing contexts")
    relations = [_project(o, function, contract, directory / ("context-" + str(i)), tools, configuration, literal_before)
                 for i, o in enumerate(observations)]
    outcome = "tool-error" if (source["outcome"] == "tool-error"
        or any(relation["status"] == "tool-error" for relation in relations)) else "unproved"
    report = {"schema_version": 1, "semantics": SEMANTICS, "outcome": outcome,
        "scope": "original scalar AST model to literal scalar source operand only",
        "implementation": implementation, "configuration": configuration,
        "source_request": list(map(lambda p: str(Path(p).resolve()), request)), "source_options": source_options,
        "literal_inputs": literal_before, "source_binding": binding,
        "source_assessment": source, "relations": relations,
        "trusted_bridges": source["trusted_bridges"],
        "pending": ["source model adequacy beyond declared restricted AST rules", "actual compiler MIR composition",
                    "machine ABI, backend and process instantiation", "full original issue15 representative acceptance"]}
    require_current_scalar_operand_inputs(report, *request, tools, **source_options)
    (directory / "report.json").write_text(json.dumps(report, indent=2))
    return report


def require_current_scalar_operand_inputs(report, source_root, compilation_database, profiles, toolchain_lock, tools,
                                          **source_options):
    """Freshness check, not a semantic proof or receipt certificate."""
    request = list(map(lambda p: str(Path(p).resolve()), (source_root, compilation_database, profiles, toolchain_lock)))
    if (report.get("outcome") not in {"unproved", "tool-error"}
            or report.get("semantics") != SEMANTICS or request != report.get("source_request")
            or source_options != report.get("source_options")
            or implementation_identity(semantics=SEMANTICS) != report.get("implementation")
            or _literal_inputs(report["configuration"]) != report.get("literal_inputs")
            or json.loads(Path(report["configuration"]["original_binding"]).read_text()) != report.get("source_binding")):
        raise VerificationError("scalar operand inputs, request or implementation are stale")
    require_current_inputs(report["source_assessment"], source_root, compilation_database, profiles, toolchain_lock,
                           tools, **source_options)
    config = report["configuration"]
    try:
        target = next(f for p in report["source_assessment"]["profiles"] if p["id"] == config["profile_id"]
                      for f in p["functions"] if f["target_id"] == config["target_id"])
    except StopIteration as error:
        raise VerificationError("scalar operand target is missing from its source assessment") from error
    expected_contexts = sorted(r["context"] for r in target["relations"])
    if not expected_contexts or not isinstance(report.get("relations"), list) or not report["relations"]:
        raise VerificationError("scalar operand report omits observing context relations")
    from .check import snapshot
    actual_contexts = []
    for relation in report["relations"]:
        if (_files(Path(relation["imported_package"])) != relation["imported_inputs"]
                or snapshot(relation["project"]) != relation["generated_inputs"]
                or any(Path(c["log"]).is_symlink() or not Path(c["log"]).is_file() or file_hash(c["log"]) != c["log_sha256"]
                       for c in relation["checks"].values())):
            raise VerificationError("scalar operand model, theorem or checker logs are stale")
        metadata = json.loads((Path(relation["project"]) / "inputs.json").read_text())
        actual_contexts.append(metadata["ast_observation"]["context"])
    if sorted(actual_contexts) != expected_contexts:
        raise VerificationError("scalar operand relations do not cover every observing context")
    return True
