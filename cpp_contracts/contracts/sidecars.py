"""Adjacent declaration scaffolds and source-linked annotation linting."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from .expressions import BOOL, RESOURCE, ExpressionError, parse_expression
from cpp_contracts.inventory import SourceContext

from .source import SourceError, parameter_names, source_types


class ContractError(ValueError):
    def __init__(self, message, source=None):
        super().__init__(message)
        self.source = source


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def selector(entry):
    parameters = ", ".join(p["canonical_type"] for p in entry["parameters"])
    signature = entry["canonical_signature"]
    # Use the exact suffix from the canonical function type, including noexcept.
    suffix = signature[signature.rfind(")") + 1:]
    return entry["qualified_name"] + "(" + parameters + ")" + suffix


def binding(entry):
    return {key: entry[key] for key in ("id", "canonical_signature", "qualifiers", "template_context", "template_parameters", "owner", "ownership")}


def type_alias(cpp):
    return "type_" + hashlib.sha256(cpp.encode()).hexdigest()[:16]


def stub(entry):
    aliases = {}
    def spelling(cpp):
        if cpp in {"void", "bool", "int", "unsigned int", "long", "unsigned long", "long long", "unsigned long long", "short", "unsigned short", "char", "signed char", "unsigned char", "float", "double"}:
            return cpp
        alias = type_alias(cpp)
        aliases[alias] = cpp
        return alias
    parameters = []
    if any(c["kind"] in {"ClassDecl", "StructDecl", "UnionDecl", "ClassTemplate", "ClassTemplatePartialSpecialization"} for c in entry["contexts"]) and not entry["qualifiers"]["static"]:
        owner = "::".join(c["display_name"] for c in entry["contexts"])
        parameters.append(("const " if entry["qualifiers"]["const"] else "") + spelling(owner) + "& self")
    for name, parameter in zip(parameter_names(entry["parameters"]), entry["parameters"]):
        parameters.append(spelling(parameter["type"]) + " " + name)
    result = "void" if entry["kind"] in {"CXXConstructor", "CXXDestructor"} or not entry["result_type"] else spelling(entry["result_type"])
    name = "contract_" + entry["id"].split(":")[-1][:20]
    exception = " noexcept" if entry["qualifiers"]["exception_specification"] in {1, 4, 9} else ""
    return f"{result} {name}({', '.join(parameters)}){exception};", aliases


def entries_by_id(report):
    if not isinstance(report, dict) or report.get("schema_version") != 1 or report.get("kind") != "source-inventory":
        raise ContractError("requires schema-1 source-inventory report")
    if not isinstance(report.get("profiles"), list) or any(not isinstance(p, dict) for p in report["profiles"]):
        raise ContractError("inventory profiles must be an array of objects")
    if not isinstance(report.get("source_root"), str) or not isinstance(report.get("scope"), dict) or not isinstance(report.get("toolchain"), dict):
        raise ContractError("inventory requires source_root, scope and toolchain metadata")
    if any(p["status"] in {"unsupported", "tool-error"} for p in report["profiles"]):
        raise ContractError("cannot bind a failed source inventory")
    entries = {}
    for profile in report["profiles"]:
        if profile["status"] != "inventoried":
            continue
        for entry in profile["functions"]:
            previous = entries.setdefault(entry["id"], {"entry": entry, "profiles": {}})
            if binding(previous["entry"]) != binding(entry) or stub(previous["entry"])[0] != stub(entry)[0]:
                raise ContractError("profile-dependent declaration requires separate source configurations: " + entry["qualified_name"])
            previous["profiles"][profile["id"]] = {key: entry[key] for key in ("source_fingerprint", "dependency_fingerprint")}
            previous["profiles"][profile["id"]]["input_fingerprint"] = profile["input_fingerprint"]
    if not entries:
        raise ContractError("no inventoried functions to bind")
    return entries


def scaffold(report, *, library=None):
    """Create only absent adjacent sidecars. Existing hand edits are preserved."""
    entries = entries_by_id(report)
    metadata = source_types(report, library)
    root = Path(report["source_root"]).resolve()
    files = {}
    for item in entries.values():
        entry = item["entry"]
        filename = entry["owner"]["file"] + ".contracts.hpp"
        declaration, aliases = stub(entry)
        payload = {**binding(entry), "profiles": item["profiles"], "toolchain": report["toolchain"]["lock_fingerprint"]}
        group = files.setdefault(filename, {"aliases": {}, "blocks": []})
        group["aliases"].update(aliases)
        group["blocks"].append("\n".join(["//@ target " + selector(entry), "//@ bind " + json.dumps(payload, sort_keys=True),
                                            "//@ status pending", declaration]))
    records = {}
    source = SourceContext(root, report["scope"]["include_prefixes"], exclude_prefixes=report["scope"].get("exclude_prefixes", ()))
    for profile in metadata.values():
        records.update(profile["records"])
    for record in records.values():
        location = record["location"]
        if not location["file"] or source.exclusion(location["file"]):
            continue
        filename = location["file"] + ".contracts.hpp"
        files.setdefault(filename, {"aliases": {}, "blocks": []})
        name = "record_" + record["id"][:20]
        payload = {"id": record["id"], "cpp": record["cpp"], "location": location}
        files[filename]["blocks"].insert(0, "//@ type " + json.dumps(payload, sort_keys=True) + "\nstruct " + name + ";")
    created = []
    for filename, group in sorted(files.items()):
        path = root / filename
        if path.exists():
            continue
        text = "// Adjacent source contract declarations. Implementations remain in the original source.\n#pragma once\nnamespace cpp_contract_sidecars {\n"
        for alias, cpp in sorted(group["aliases"].items()):
            text += "// symbolic C++ type: " + cpp.replace("\n", " ") + "\nstruct " + alias + ";\n"
        text += "\n" + "\n\n".join(group["blocks"]) + "\n}\n"
        with path.open("x") as stream:
            stream.write(text)
        created.append(filename)
    return created


def blocks(path):
    """Annotation groups attach to the very next declaration, never search ahead."""
    result, annotations = [], []
    lines = path.read_text().splitlines()
    index = 0
    while index < len(lines):
        line = lines[index]
        match = re.fullmatch(r"\s*//@(.*)", line)
        if match:
            text = match[1]
            if text.startswith("    ") and annotations:
                annotations[-1]["text"] += " " + text.strip()
            else:
                annotations.append({"text": text.strip(), "line": index + 1})
            index += 1
            continue
        if annotations and line.strip():
            declaration = line.strip()
            start = index + 1
            while ";" not in declaration and index + 1 < len(lines) and not any(c in declaration for c in "{}"):
                index += 1
                declaration += " " + lines[index].strip()
            result.append({"annotations": annotations, "declaration": declaration, "line": start})
            annotations = []
        index += 1
    if annotations:
        result.append({"annotations": annotations, "declaration": "", "line": annotations[0]["line"]})
    return result


def lint(report, *, library=None):
    entries = entries_by_id(report)
    root = Path(report["source_root"]).resolve()
    diagnostics, contracts, type_contracts, parsed, seen = [], [], [], [], set()
    common = {"schema_version": 1, "kind": "contract-lint", "source_root": str(root),
              "toolchain_fingerprint": report["toolchain"]["lock_fingerprint"],
              "profiles": [{"id": p["id"], "status": p["status"], "input_fingerprint": p.get("input_fingerprint")} for p in report["profiles"]]}

    def error(code, message, file, line=1, target=None):
        diagnostics.append({"code": code, "message": message, "source": {"file": file, "line": line, "column": 1}, "target_id": target})

    try:
        metadata = source_types(report, library)
    except (SourceError, OSError, RuntimeError) as exception:
        error("stale-inventory" if isinstance(exception, SourceError) else "tool-error", str(exception), "<inventory>")
        return {**common, "status": "failed", "diagnostics": diagnostics, "contracts": [], "types": []}
    scope = SourceContext(root, report["scope"]["include_prefixes"], exclude_prefixes=report["scope"].get("exclude_prefixes", ()))
    files = {path for path in root.rglob("*.contracts.hpp") if not scope.exclusion(str(path)[:-len(".contracts.hpp")])}
    selectors = None
    selector_counts = None
    for path in sorted(files):
        relative = path.relative_to(root).as_posix()
        for block in blocks(path):
            annotations = {}
            for annotation in block["annotations"]:
                key, _, value = annotation["text"].partition(" ")
                annotations.setdefault(key, []).append((value, annotation["line"]))
            location = {"file": relative, "line": block["line"], "column": 1}
            if "type" in annotations:
                parsed.append(("type", annotations, block, location))
                continue
            if "target" not in annotations or len(annotations["target"]) != 1:
                error("detached", "annotation group requires exactly one target followed by its declaration", relative, block["line"])
                continue
            target = annotations["target"][0][0]
            # Keep malformed inventory errors outside the binding diagnostic handler.
            if selectors is None:
                selectors = {identifier: selector(item["entry"]) for identifier, item in entries.items()}
            if "bind" not in annotations:
                if selector_counts is None:
                    selector_counts = Counter(selectors.values())
                matches = selector_counts[target]
                if matches != 1:
                    error("ambiguous" if matches > 1 else "stale", "target does not identify exactly one full signature/template context", relative, block["line"])
                    continue
            try:
                if len(annotations.get("bind", [])) != 1:
                    raise ContractError("one generated canonical binding is required")
                payload = json.loads(annotations["bind"][0][0])
                item = entries[payload["id"]]
                entry = item["entry"]
                if selectors[entry["id"]] != target or any(payload.get(k) != v for k, v in binding(entry).items()):
                    raise ContractError("full signature, template context, qualifiers or canonical owner changed")
                if payload.get("profiles") != item["profiles"] or payload.get("toolchain") != report["toolchain"]["lock_fingerprint"]:
                    raise ContractError("source, dependencies, profiles or toolchain changed; review and refresh the binding")
                if relative != entry["owner"]["file"] + ".contracts.hpp":
                    raise ContractError("contract must be adjacent to its canonical definition/declaration owner")
                if block["declaration"] != stub(entry)[0]:
                    raise ContractError("annotation is detached from its generated declaration-only stub")
                if entry["id"] in seen:
                    error("duplicate", "canonical function has more than one contract", relative, block["line"], entry["id"])
                    continue
                seen.add(entry["id"])
                parsed.append((entry["id"], annotations, block, location))
            except (KeyError, TypeError, ValueError) as exception:
                error("stale", str(exception), relative, block["line"])
    for identifier, item in entries.items():
        if identifier not in seen:
            owner = item["entry"]["owner"]
            target = selectors[identifier] if selectors is not None else selector(item["entry"])
            error("missing", "missing adjacent canonical contract: " + target, owner["file"], owner["line"], identifier)

    # Source methods become callable specifications only through an explicit
    # pure marker. This is a typing permission, never a proof/trust assertion.
    pure = {identifier for identifier, annotations, _, _ in parsed if identifier != "type" and "pure" in annotations}
    for profile in metadata.values():
        for record in profile["records"].values():
            for methods in record["methods"].values():
                for method in methods:
                    method["pure"] = method["target_id"] in pure
    seen_types = set()
    for identifier, annotations, block, location in parsed:
        if identifier != "type":
            continue
        try:
            checked = check_type(annotations, block, location, metadata)
            for item in checked:
                key = (item["profile_id"], item["type_id"])
                if key in seen_types:
                    raise ContractError("duplicate canonical type contract")
                seen_types.add(key)
                type_contracts.append(item)
        except (ContractError, ExpressionError, KeyError, TypeError, ValueError, OSError) as exception:
            position = getattr(exception, "source", None) or location
            error("invalid-predicate", str(exception), position["file"], position["line"])
    for identifier, annotations, block, location in parsed:
        try:
            if identifier != "type":
                item = entries[identifier]
                for profile_id in item["profiles"]:
                    type_models = {}
                    self_ = metadata[profile_id]["functions"][identifier]["self"]
                    if self_:
                        type_models = next((t["models"] for t in type_contracts if t["profile_id"] == profile_id and t["type_id"] == self_.get("id")), {})
                    contracts.append(check_function(identifier, annotations, location, item, metadata[profile_id], profile_id, type_models))
        except (ContractError, ExpressionError, KeyError, TypeError, ValueError, OSError) as exception:
            position = getattr(exception, "source", None) or location
            error("invalid-predicate", str(exception), position["file"], position["line"], identifier)
    return {**common, "status": "failed" if diagnostics else "passed",
            "diagnostics": diagnostics, "contracts": contracts, "types": type_contracts,
            "limits": ["annotation typing is not proof", "source model calls require unproved correspondence", "only inventoried profiles and translation units examined"]}


def single(annotations, name, default=None):
    values = annotations.get(name, [])
    if len(values) > 1:
        raise ContractError("duplicate @" + name)
    return values[0][0] if values else default


def models_for(annotations, symbols, records, location, existing=None, *, readonly_types=()):
    models = dict(existing or {})
    declarations = sorted((line, kind, text) for kind in ("model", "antt") for text, line in annotations.get(kind, []))
    for line, kind, text in declarations:
        match = re.fullmatch(r"([A-Za-z_]\w*)\(([^()]*)\)\s*->\s*(bool|integer)(?:\s*=\s*(.*))?", text)
        if not match:
            raise ContractError("model syntax: name(symbol, ...) -> bool|integer = expression; AnTT declarations omit the body")
        name, params, result, body = match.groups()
        names = [p.strip() for p in params.split(",")] if params.strip() else []
        if name in models or any(n not in symbols for n in names):
            raise ContractError("duplicate model or unknown model parameter")
        type_ = BOOL if result == "bool" else {"kind": "mathematical-integer"}
        if kind == "model" and body is None or kind == "antt" and body is not None:
            raise ContractError("pure models require typed definitions; named AnTT predicates declare an external proof obligation")
        model = {"parameters": [symbols[n] for n in names], "result": type_, "antt": kind == "antt", "source": {**location, "line": line}}
        if body is not None:
            expression = parse_expression(body, {n: symbols[n] for n in names}, records, models, phase="model", location=model["source"], readonly_types=readonly_types)
            if expression["type"]["kind"] != type_["kind"]:
                raise ContractError("model body has wrong result type")
            model["definition"] = expression
        models[name] = model
    return models


def check_function(identifier, annotations, location, item, metadata, profile_id, type_models):
    allowed = {"target", "bind", "status", "requires", "ensures", "throws", "modifies", "loop-invariant", "ghost", "model", "antt", "pure", "proof"}
    if annotations.keys() - allowed:
        raise ContractError("unknown annotation: " + ", ".join(sorted(annotations.keys() - allowed)))
    status = single(annotations, "status")
    if status not in {"pending", "ready"}:
        raise ContractError("status must be pending or ready")
    for marker in ("pure",):
        if single(annotations, marker, ""):
            raise ContractError("@pure takes no argument")
    if status == "ready" and any(key not in annotations for key in ("requires", "ensures", "throws", "modifies")):
        raise ContractError("ready contracts must state requires, ensures, throws and modifies explicitly")
    function = metadata["functions"][identifier]
    symbols, records = function["symbols"], metadata["records"]
    models = models_for(annotations, symbols, records, location, type_models, readonly_types=metadata["readonly_types"])
    predicates = {key: [] for key in ("requires", "ensures", "throws", "modifies", "loop-invariant", "ghost")}
    for kind in predicates:
        for text, line in annotations.get(kind, []):
            expression_location = {**location, "line": line}
            exception_type = None
            expression_symbols = symbols
            exceptional = re.fullmatch(r"\s*([A-Za-z_]\w*(?:::[A-Za-z_]\w*)*(?:\s+[A-Za-z_]\w*)*)\s*:(?!:)\s*(.*)", text) if kind == "throws" else None
            if exceptional:
                exception_name, text = exceptional.groups()
                exception_name = " ".join(exception_name.split())
                candidates = [r for r in records.values() if r["cpp"] == exception_name]
                scalar = metadata["scalar_types"].get(exception_name)
                if len(candidates) == 1 and scalar is None:
                    exception_type = {"kind": "record", "id": candidates[0]["id"], "cpp": candidates[0]["cpp"]}
                elif not candidates and scalar is not None:
                    exception_type = scalar
                else:
                    raise ContractError("exception outcome needs one original AST record or observed canonical integer/bool type", expression_location)
                expression_symbols = {**symbols, "exception": exception_type}
            if kind == "modifies" and text == "nothing":
                predicates[kind].append({"op": "empty-footprint", "source": expression_location})
                continue
            loop = None
            if kind == "loop-invariant":
                anchor, separator, text = text.partition(" : ")
                if not separator or not anchor.isdecimal() or int(anchor) >= len(function["loops"]):
                    raise ContractError("loop-invariant needs original AST loop ordinal: N : predicate", expression_location)
                loop = function["loops"][int(anchor)]
            expression = parse_expression(text, expression_symbols, records, models, phase=kind, location=expression_location,
                                          readonly_types=metadata["readonly_types"], result_category=function["result_category"])
            if kind in {"requires", "ensures", "throws", "loop-invariant"} and expression["type"]["kind"] != "bool":
                raise ContractError(kind + " must have boolean type", expression_location)
            if kind == "modifies" and (not expression.get("lvalue") or expression.get("readonly") or expression["op"] not in {"field", "index", "symbol"}):
                raise ContractError("modifies requires an original parameter, field or indexed footprint", expression_location)
            if kind == "ghost" and expression["type"] != RESOURCE:
                raise ContractError("ghost requires owns(object) or borrowed(object)", expression_location)
            if loop:
                expression["loop_source"] = loop
            if exception_type:
                expression["exception_type"] = exception_type
            predicates[kind].append(expression)
    return {"target_id": identifier, "profile_id": profile_id, "status": status, "source": item["entry"]["owner"],
            **item["profiles"][profile_id], "annotation_source": location, "predicates": predicates, "models": models,
            "pure": "pure" in annotations, "proof": proof_path(single(annotations, "proof"), location, metadata["source_root"]),
            "contract_fingerprint": digest(annotations), "proof_status": "unproved"}


def proof_path(path, location, root):
    if path is None:
        return None
    if Path(path).name != path or not path.endswith(".antt"):
        raise ContractError("handwritten proof must be an adjacent .antt filename")
    relative = Path(location["file"]).parent / path
    root = Path(root).resolve()
    adjacent = (root / relative).parent.resolve()
    resolved = (root / relative).resolve(strict=True)
    if not adjacent.is_relative_to(root) or resolved.parent != adjacent:
        raise ContractError("handwritten proof must resolve beside its source sidecar")
    content = resolved.read_bytes()
    return {"file": str(relative), "sha256": hashlib.sha256(content).hexdigest(), "status": "unproved"}


def check_type(annotations, block, location, metadata):
    if annotations.keys() - {"type", "invariant", "ghost", "model", "antt", "proof"}:
        raise ContractError("invalid type annotation")
    payload = json.loads(single(annotations, "type"))
    results = []
    for profile_id, profile in metadata.items():
        record = profile["records"].get(payload["id"])
        if record is None:
            continue
        if payload != {k: record[k] for k in ("id", "cpp", "location")} or location["file"] != record["location"]["file"] + ".contracts.hpp":
            raise ContractError("stale or misplaced defining-type annotation")
        if block["declaration"] != "struct record_" + record["id"][:20] + ";":
            raise ContractError("type annotations must immediately precede their generated symbolic declaration")
        symbols = {"self": {"kind": "record", "id": record["id"], "cpp": record["cpp"]}}
        models = models_for(annotations, symbols, profile["records"], location, readonly_types=profile["readonly_types"])
        predicates = {}
        for kind in ("invariant", "ghost"):
            predicates[kind] = []
            for text, line in annotations.get(kind, []):
                expression = parse_expression(text, symbols, profile["records"], models, phase=kind, location={**location, "line": line}, readonly_types=profile["readonly_types"])
                if expression["type"]["kind"] != ("bool" if kind == "invariant" else "ownership-resource"):
                    raise ContractError("incorrect type invariant/ghost predicate type")
                predicates[kind].append(expression)
        results.append({"type_id": record["id"], "usr": record["usr"], "profile_id": profile_id, "source": record["location"],
                        "predicates": predicates, "models": models, "proof": proof_path(single(annotations, "proof"), location, profile["source_root"]),
                        "contract_fingerprint": digest(annotations), "proof_status": "unproved"})
    if not results:
        raise ContractError("type annotation no longer binds an original AST record")
    return results
